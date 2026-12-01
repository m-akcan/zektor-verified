using FsCheck;
using FsCheck.Fluent;
using FsCheck.Xunit;
using RedisBaaS.Entities;
using RedisBaaS.Services;
using RedisBaaS.Services.Provisioning;
using Zektor.Verified;
using Xunit;

namespace Zektor.Verified.Tests;

/// <summary>
/// The backend's storage rules against the proven Lean definitions: whole GB, the charge above the
/// plan, what a plan change keeps, and the pool a node needs. Any disagreement is a bug in one of
/// them, and the Lean side is proven.
/// </summary>
public class StorageDifferentialTests
{
    private const int Runs = 20_000;

    /// <summary>
    /// Sizes in MB: whole GB and a MB either side, where rounding up to GB turns; sizes whose fifth
    /// on top is a whole GB (multiples of 2560 MB) or a whole step of 10 GB (multiples of 25,600 MB),
    /// and a MB either side, where the pool's double arithmetic turns; and anything up to 2·10⁹ MB.
    /// </summary>
    private static readonly Gen<int> Mb =
        Gen.Frequency(
            (3, Gen.Choose(0, 2000).SelectMany(g => Gen.Choose(-1, 1), (g, d) => Math.Max(0, g * 1024 + d))),
            (2, Gen.Choose(0, 400_000).SelectMany(k => Gen.Choose(-1, 1), (k, d) => Math.Max(0, k * 2560 + d))),
            (2, Gen.Choose(0, 40_000).SelectMany(k => Gen.Choose(-1, 1), (k, d) => Math.Max(0, k * 25_600 + d))),
            (3, Gen.Choose(0, 2_000_000_000)));

    private static readonly Gen<int?> MaybeMb = Gen.Frequency((1, Gen.Constant<int?>(null)), (4, Mb.Select(m => (int?)m)));

    private static ContainerConfig Config(int storageMb) =>
        new() { Username = "u", Password = "p", Version = "17", StorageMb = storageMb, MemoryMb = 1024, CpuLimit = 0.5m };

    private static PostgresPricingTier Tier(int? storageMb) =>
        new() { Name = "AKPG", MemoryMb = 2048, VCpuAllocation = 1m, StorageMb = storageMb };

    [Property(MaxTest = Runs)]
    public Property PlanGb_AgreesWithBackend() => Prop.ForAll(Arb.From(Mb), mb =>
        (ulong)StorageGrowthService.PlanGb(Tier(mb)) == VerifiedStorage.Gb((ulong)mb));

    /// <summary>Half the time the size is within 20 GB of the plan, so both sides of it come up.</summary>
    [Property(MaxTest = Runs)]
    public Property AbovePlan_AgreesWithBackend() => Prop.ForAll(Arb.From(
        from planGb in Gen.Choose(0, 2000)
        from sizeGb in Gen.OneOf(Gen.Choose(0, 2000), Gen.Choose(Math.Max(0, planGb - 20), planGb + 20))
        select (sizeGb, planGb)), c =>
        StorageGrowthService.AbovePlanMonthlyEur(c.sizeGb, c.planGb) * 100m
            == VerifiedStorage.AbovePlanCents((ulong)c.sizeGb, (ulong)c.planGb));

    /// <summary>The storage now: what was confirmed, else what the cluster was asked for, else the plan's.</summary>
    [Property(MaxTest = Runs)]
    public Property CurrentGb_AgreesWithBackend() => Prop.ForAll(Arb.From(
        from limit in MaybeMb
        from asked in MaybeMb
        from plan in MaybeMb
        select (limit, asked, plan)), c =>
    {
        var pg = new PostgresInstance { Status = "active", DBStorageLimitMb = c.limit, PricingTier = Tier(c.plan) };
        if (c.asked is { } a)
            pg.ContainerConfig = Config(a);
        return (ulong)StorageGrowthService.CurrentGb(pg) == VerifiedStorage.Gb((ulong)(c.limit ?? c.asked ?? c.plan ?? 0));
    });

    /// <summary>What billing measures: the confirmed size (a branch clone: what it wrote) in GB, and its GB above the plan.</summary>
    [Property(MaxTest = Runs)]
    public Property BilledNow_AgreesWithBackend() => Prop.ForAll(Arb.From(
        from limit in MaybeMb
        from used in MaybeMb
        from plan in MaybeMb
        from onPool in Gen.Frequency((4, Gen.Constant(true)), (1, Gen.Constant(false)))
        from clone in Gen.Elements(true, false)
        from branch in Gen.Elements(true, false)
        select (limit, used, plan, onPool, clone, branch)), c =>
    {
        var pg = new PostgresInstance
        {
            Status = "active", OnZfsPool = c.onPool, IsBranch = c.branch, BranchFromSnapshot = c.clone ? "snap" : null,
            DBStorageLimitMb = c.limit, DBStorageUsedMb = c.used, PricingTier = Tier(c.plan),
        };
        var (billedGb, aboveGb, _) = StorageGrowthService.BilledNow(pg);

        if (!c.onPool || c.plan is not { } planMb)
            return billedGb == 0 && aboveGb == 0;
        var measuredMb = c.clone && c.branch ? c.used ?? 0 : c.limit ?? planMb;
        var lean = VerifiedStorage.Gb((ulong)measuredMb);
        return (ulong)billedGb == lean
               && (ulong)aboveGb * 15 == VerifiedStorage.AbovePlanCents(lean, VerifiedStorage.Gb((ulong)planMb));
    });

    /// <summary>A plan change keeps grown storage: the larger of the storage now and the new plan's.</summary>
    [Property(MaxTest = Runs)]
    public Property PlanChange_AgreesWithBackend() => Prop.ForAll(Arb.From(
        from asked in Mb
        from plan in Gen.OneOf(Mb, Gen.Choose(-2048, 2048).Select(d => Math.Max(0, asked + d)))
        select (asked, plan)), c =>
        (ulong)ProvisioningHelpers.BuildScaledConfig(Config(c.asked), Tier(c.plan), 20_042).StorageMb
            == VerifiedStorage.KeptMb((ulong)c.asked, (ulong)c.plan));

    [Property(MaxTest = Runs)]
    public Property PoolSize_AgreesWithBackend() => Prop.ForAll(Arb.From(Mb), mb =>
        (ulong)StoragePoolService.RequiredSizeGb(mb) == VerifiedStorage.PoolGb((ulong)mb));

    [Theory]
    [InlineData(0, 10)]
    [InlineData(8533, 10)]
    [InlineData(8534, 20)]
    [InlineData(25_600, 30)]
    [InlineData(25_601, 40)]
    public void PoolSize_Examples(int soldMb, ulong expectedGb)
    {
        Assert.Equal(expectedGb, VerifiedStorage.PoolGb((ulong)soldMb));
        Assert.Equal(expectedGb, (ulong)StoragePoolService.RequiredSizeGb(soldMb));
    }
}
