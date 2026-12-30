using System.Globalization;
using FsCheck;
using FsCheck.Fluent;
using FsCheck.Xunit;
using RedisBaaS.Entities;
using RedisBaaS.Services;
using RedisBaaS.Services.Billing;
using Zektor.Verified;
using Xunit;

namespace Zektor.Verified.Tests;

/// <summary>
/// The backend's BillingArithmetic against the proven Lean definitions, on random amounts. The
/// backend computes in decimal euros, Lean in whole cents; every input below is a decimal the
/// backend can be given exactly, so any disagreement is a bug in one of them.
/// </summary>
public class BillingDifferentialTests
{
    private const int Runs = 20_000;

    /// <summary>Hours cross to Lean in units of 10⁻¹⁵ hours.</summary>
    private const decimal HourUnits = 1_000_000_000_000_000m;

    // ---- generators ----

    private static Gen<long> Between(long lo, long hi) =>
        Gen.Choose(0, 999_999).SelectMany(a => Gen.Choose(0, 999_999), (a, b) => lo + (long)((ulong)(a * 1_000_000L + b) % (ulong)(hi - lo + 1)));

    /// <summary>
    /// Mostly 19 % and 0 %, the rates billed; rates at which amounts land on exact half cents, so
    /// that the rounding mode shows (19 % never does in VatFromGross); and any rate up to 100 %.
    /// </summary>
    private static readonly Gen<ulong> Rate =
        Gen.Frequency(
            (4, Gen.Constant(1900UL)),
            (2, Gen.Constant(0UL)),
            (2, Gen.Elements(500UL, 1000UL, 2000UL, 2500UL, 10_000UL)),
            (2, Gen.Choose(0, 10_000).Select(r => (ulong)r)));

    /// <summary>A billing period as BillingPeriodBefore makes it: a calendar month, less a second.</summary>
    private static readonly Gen<decimal> PeriodHours =
        Gen.Elements(28, 29, 30, 31).Select(days => (decimal)TimeSpan.FromSeconds(days * 86_400 - 1).TotalHours);

    /// <summary>A stretch of the period as PlanSegment.Hours makes it, to 15 decimals; a fifth of them the whole period.</summary>
    private static Gen<decimal> StretchHours(decimal period) =>
        Gen.Frequency(
            (1, Gen.Constant(period)),
            (4, Between(0, (long)(period * 3600)).Select(s => Math.Round((decimal)TimeSpan.FromSeconds(s).TotalHours, 15))));

    /// <summary>
    /// The backend's lines are Lean's, except where lines that lost exactly as much tie across the
    /// cut: which of those gets the leftover cent is up to the order (proven for every order), and
    /// the backend's decimal precision picks. There each line must be its floor or one cent more,
    /// and the lines must still add up.
    /// </summary>
    private static bool SameUpToTies(IReadOnlyList<ulong> backend, IReadOnlyList<ulong> lean, IReadOnlyList<(ulong Floor, bool Tied)> ties) =>
        backend.Count == lean.Count &&
        backend.Aggregate(0UL, (a, b) => a + b) == lean.Aggregate(0UL, (a, b) => a + b) &&
        Enumerable.Range(0, backend.Count).All(i => ties[i].Tied
            ? backend[i] == ties[i].Floor || backend[i] == ties[i].Floor + 1
            : backend[i] == lean[i]);

    private static string RateString(ulong rate) => (rate / 100m).ToString("0.00", CultureInfo.InvariantCulture);
    private static ulong Cents(decimal euros) => checked((ulong)(euros * 100m));
    private static ulong Units(decimal hours) => checked((ulong)(hours * HourUnits));

    // ---- 1. proration ----

    private record Stretch(ulong PriceCents, ulong Copies, decimal Hours, decimal Period, ulong Rate);

    private static readonly Gen<Stretch> Stretches =
        from period in PeriodHours
        from hours in StretchHours(period)
        from price in Between(0, 200_000)
        from copies in Gen.Choose(1, 5)
        from rate in Rate
        select new Stretch((ulong)price, (ulong)copies, hours, period, rate);

    [Property(MaxTest = Runs)]
    public Property Stretch_AgreesWithBackend() => Prop.ForAll(Arb.From(Stretches), s =>
    {
        var backend = BillingArithmetic.ApplyVat(
            BillingArithmetic.Prorate(s.PriceCents / 100m, (int)s.Copies, s.Hours, s.Period), RateString(s.Rate)).Gross;
        return Cents(backend) == VerifiedBilling.StretchGross(s.PriceCents, s.Copies, Units(s.Hours), Units(s.Period), s.Rate);
    });

    // ---- 2. apportioning ----

    private record Group(ulong Copies, decimal Period, ulong Rate, (ulong PriceCents, decimal Hours)[] Parts);

    private static readonly Gen<Group> Groups =
        from period in PeriodHours
        from copies in Gen.Choose(1, 3)
        from rate in Rate
        from n in Gen.Choose(1, 4)
        from parts in Gen.ArrayOf(
            from price in Gen.Frequency((1, Gen.Constant(0L)), (9, Between(1, 100_000)))
            from hours in StretchHours(period)
            select ((ulong)price, hours), n)
        select new Group((ulong)copies, period, rate, parts);

    /// <summary>An instance's plan stretches as DraftInvoiceAsync bills them: rounded once, split by AllocateRounded.</summary>
    [Property(MaxTest = Runs)]
    public Property GroupLines_AgreeWithBackend() => Prop.ForAll(Arb.From(Groups), g =>
    {
        var nets = g.Parts.Select(p => BillingArithmetic.Prorate(p.PriceCents / 100m, (int)g.Copies, p.Hours, g.Period)).ToList();
        var gross = BillingArithmetic.ApplyVat(nets.Sum(), RateString(g.Rate)).Gross;
        var lines = BillingArithmetic.AllocateRounded(nets, gross).Select(Cents).ToList();

        var stretches = g.Parts.Select(p => (p.PriceCents, Units(p.Hours))).ToList();
        var lean = VerifiedBilling.Group(g.Rate, Units(g.Period), g.Copies, stretches);
        return Cents(gross) == lean.Gross &&
               SameUpToTies(lines, lean.Lines, VerifiedBilling.GroupTies(g.Rate, Units(g.Period), g.Copies, stretches));
    });

    private static readonly Gen<(ulong Total, ulong[] Shares)> Splits =
        from total in Between(0, 10_000_000)
        from n in Gen.Choose(1, 4)
        from shares in Gen.ArrayOf(Gen.Frequency((1, Gen.Constant(0L)), (3, Between(1, 12)), (6, Between(1, 1_000_000))), n)
        select ((ulong)total, shares.Select(s => (ulong)s).ToArray());

    /// <summary>Any whole-cent total over any shares, small ones included so that remainders tie.</summary>
    [Property(MaxTest = Runs)]
    public Property Allocate_AgreesWithBackend() => Prop.ForAll(Arb.From(Splits), x =>
    {
        var backend = BillingArithmetic.AllocateRounded(x.Shares.Select(s => (decimal)s).ToList(), x.Total / 100m).Select(Cents).ToList();
        return SameUpToTies(backend, VerifiedBilling.Allocate(x.Total, x.Shares), VerifiedBilling.AllocateTies(x.Total, x.Shares));
    });

    // ---- 3. credit ----

    private static readonly Gen<(long Credit, ulong Total)> Credits =
        from credit in Gen.Frequency((1, Between(-1_000_000, 0)), (1, Gen.Constant(0L)), (6, Between(1, 1_000_000_000)))
        from total in Gen.Frequency((1, Gen.Constant(0L)), (1, Gen.Constant(credit < 0 ? 0 : credit)), (6, Between(0, 1_000_000_000)))
        select (credit, (ulong)total);

    [Property(MaxTest = Runs)]
    public Property Credit_AgreesWithBackend() => Prop.ForAll(Arb.From(Credits), x =>
    {
        var (applied, charged, remaining) = BillingArithmetic.ApplyCredit(x.Credit / 100m, x.Total / 100m);
        var lean = VerifiedBilling.ApplyCredit(x.Credit, x.Total);
        return Cents(applied) == lean.Applied && Cents(charged) == lean.Charged && remaining * 100m == lean.Remaining;
    });

    // ---- annual prepay ----

    /// <summary>A balance with its VAT, and a month: small ones, any, and one the balance just covers or just doesn't.</summary>
    private static readonly Gen<(ulong Balance, ulong Vat, ulong Owed)> Prepays =
        from owed in Gen.Frequency((1, Gen.Constant(0L)), (4, Between(1, 1_000)), (6, Between(1, 100_000_000)))
        from balance in Gen.Frequency(
            (1, Gen.Constant(0L)),
            (3, Between(1, 1_000)),
            (3, Between(-2, 2).Select(d => Math.Max(0, owed * 10 / 12 + d))),
            (6, Between(1, 1_000_000_000)))
        from vat in Gen.Frequency(
            (3, Rate.Select(r => (long)VerifiedBilling.VatFromGross((ulong)balance, r))),
            (1, Between(0, balance)))
        select ((ulong)balance, (ulong)vat, (ulong)owed);

    [Property(MaxTest = Runs)]
    public Property Prepay_AgreesWithBackend() => Prop.ForAll(Arb.From(Prepays), x =>
    {
        var draw = BillingArithmetic.ApplyPrepay(x.Balance / 100m, x.Vat / 100m, x.Owed / 100m);
        return (Cents(draw.Applied), Cents(draw.AppliedVat), Cents(draw.Bonus), Cents(draw.Due)) ==
               VerifiedBilling.ApplyPrepay(x.Balance, x.Vat, x.Owed);
    });

    // ---- 4. VAT ----

    private static readonly Gen<(ulong NetMillionths, ulong Rate)> Nets =
        from net in Gen.Frequency(
            (2, Between(0, 100_000).Select(c => c * 10_000)),   // whole cents
            (8, Between(0, 10_000_000_000_000)))               // any net to a millionth of a euro
        from rate in Rate
        select ((ulong)net, rate);

    [Property(MaxTest = Runs)]
    public Property ApplyVat_AgreesWithBackend() => Prop.ForAll(Arb.From(Nets), x =>
    {
        var (gross, vat) = BillingArithmetic.ApplyVat(x.NetMillionths / 1_000_000m, RateString(x.Rate));
        var lean = VerifiedBilling.ApplyVat(x.NetMillionths, x.Rate);
        return Cents(gross) == lean.Gross && Cents(vat) == lean.Vat;
    });

    private static readonly Gen<(ulong Gross, ulong Rate)> Grosses =
        from gross in Gen.Frequency((3, Between(0, 1_000)), (7, Between(0, 10_000_000_000)))
        from rate in Rate
        select ((ulong)gross, rate);

    [Property(MaxTest = Runs)]
    public Property VatFromGross_AgreesWithBackend() => Prop.ForAll(Arb.From(Grosses), x =>
        Cents(BillingArithmetic.VatFromGross(x.Gross / 100m, RateString(x.Rate))) == VerifiedBilling.VatFromGross(x.Gross, x.Rate));

    // ---- 5. storage above the plan ----

    private static readonly DateTime PeriodStart = new(2026, 11, 1, 0, 0, 0, DateTimeKind.Utc);

    /// <summary>
    /// GB above the plan as StorageAbovePlanAsync gives them: mostly a few, sometimes none, up to
    /// what the largest pools hold.
    /// </summary>
    private static readonly Gen<int> AboveGb =
        Gen.Frequency((1, Gen.Constant(0)), (6, Gen.Choose(1, 50)), (3, Gen.Choose(1, 20_000)));

    /// <summary>One stretch of a period, whole seconds from its start, as StorageStretch keeps it; a fifth the whole period.</summary>
    private record StorageCase(int AboveGb, int Copies, DateTime Start, DateTime End, decimal Period, ulong Rate);

    private static readonly Gen<StorageCase> StorageCases =
        from days in Gen.Elements(28, 29, 30, 31)
        let seconds = days * 86_400 - 1
        from whole in Gen.Frequency((1, Gen.Constant(true)), (4, Gen.Constant(false)))
        from a in Gen.Choose(0, seconds)
        from b in Gen.Choose(0, seconds)
        from above in AboveGb
        from copies in Gen.Choose(1, 3)
        from rate in Rate
        let lo = whole ? 0 : Math.Min(a, b)
        let hi = whole ? seconds : Math.Max(a, b)
        select new StorageCase(above, copies, PeriodStart.AddSeconds(lo), PeriodStart.AddSeconds(hi),
            (decimal)TimeSpan.FromSeconds(seconds).TotalHours, rate);

    private static PostgresInstance Database(int copies) => new() { Status = "active", Name = "db", Copies = copies };

    /// <summary>
    /// A stretch of storage above the plan, as StorageLines prices it (StorageCostExact, per copy)
    /// and InvoicePlanner's AppendLines rounds it, against Lean's <c>storageStretchGross</c>: the
    /// plan's proration at €0.15 a GB.
    /// </summary>
    [Property(MaxTest = Runs)]
    public Property StorageStretch_AgreesWithBackend() => Prop.ForAll(Arb.From(StorageCases), s =>
    {
        var stretch = new BillingPricing.StorageStretch(s.Start, s.End, s.AboveGb, false, true);
        var lines = BillingPricing.StorageLines(Database(s.Copies), [stretch], s.Period);
        var backend = lines.Count == 0 ? 0UL : Cents(BillingArithmetic.ApplyVat(lines.Sum(l => l.ExactNet), RateString(s.Rate)).Gross);
        var lean = VerifiedBilling.StretchGross(15 * (ulong)s.AboveGb, (ulong)s.Copies, Units(stretch.Hours), Units(s.Period), s.Rate);
        return backend == lean && (lines.Count == 0) == (s.AboveGb == 0);
    });

    /// <summary>A month of storage above the plan, as several stretches of different sizes.</summary>
    private record StorageMonth(int Copies, decimal Period, ulong Rate, BillingPricing.StorageStretch[] Stretches);

    private static readonly Gen<StorageMonth> StorageMonths =
        from days in Gen.Elements(28, 29, 30, 31)
        let seconds = days * 86_400 - 1
        from n in Gen.Choose(1, 4)
        from cuts in Gen.ArrayOf(Gen.Choose(0, seconds), n - 1)
        from sizes in Gen.ArrayOf(Gen.Choose(1, 2_000), n)
        from copies in Gen.Choose(1, 3)
        from rate in Rate
        let bounds = cuts.Order().Prepend(0).Append(seconds).ToArray()
        select new StorageMonth(copies, (decimal)TimeSpan.FromSeconds(seconds).TotalHours, rate,
            Enumerable.Range(0, n).Select(i => new BillingPricing.StorageStretch(
                PeriodStart.AddSeconds(bounds[i]), PeriodStart.AddSeconds(bounds[i + 1]), sizes[i], false, i == n - 1)).ToArray());

    /// <summary>
    /// A database's storage lines, one per stretch of the same size, rounded as one group and split
    /// as AppendLines does (it is a local function there, so its two calls are made here), against
    /// Lean's group arithmetic with €0.15 a GB as each stretch's price.
    /// </summary>
    [Property(MaxTest = Runs)]
    public Property StorageLines_AgreeWithBackend() => Prop.ForAll(Arb.From(StorageMonths), m =>
    {
        var nets = BillingPricing.StorageLines(Database(m.Copies), m.Stretches, m.Period).Select(l => l.ExactNet).ToList();
        var gross = BillingArithmetic.ApplyVat(nets.Sum(), RateString(m.Rate)).Gross;
        var lines = BillingArithmetic.AllocateRounded(nets, gross).Select(Cents).ToList();

        var stretches = m.Stretches.Select(s => (15 * (ulong)s.AboveGb, Units(s.Hours))).ToList();
        var lean = VerifiedBilling.Group(m.Rate, Units(m.Period), (ulong)m.Copies, stretches);
        return Cents(gross) == lean.Gross &&
               SameUpToTies(lines, lean.Lines, VerifiedBilling.GroupTies(m.Rate, Units(m.Period), (ulong)m.Copies, stretches));
    });

    /// <summary>
    /// A branch's written data: a run of stretches billed on what it wrote, sizes from none up, made
    /// one line by StorageLines; the group's gross against Lean's, the stretches summed.
    /// </summary>
    [Property(MaxTest = Runs)]
    public Property WrittenDataRun_AgreesWithBackend() => Prop.ForAll(Arb.From(StorageMonths), m =>
    {
        var run = m.Stretches.Select((s, i) => s with { AboveGb = s.AboveGb % 3 == 0 ? 0 : s.AboveGb, OnWrittenData = true }).ToArray();
        var nets = BillingPricing.StorageLines(Database(m.Copies), run, m.Period).Select(l => l.ExactNet).ToList();
        var gross = nets.Count == 0 ? 0m : BillingArithmetic.ApplyVat(nets.Sum(), RateString(m.Rate)).Gross;

        var stretches = run.Select(s => (15 * (ulong)s.AboveGb, Units(s.Hours))).ToList();
        return nets.Count <= 1 && Cents(gross) == VerifiedBilling.Group(m.Rate, Units(m.Period), (ulong)m.Copies, stretches).Gross;
    });

    // ---- examples ----

    [Theory]
    [InlineData(500, 1, 1900, 595)]     // €5 a month at 19 %
    [InlineData(150, 1, 1900, 178)]     // 178.5 cents, to the even cent
    [InlineData(500, 3, 0, 1500)]       // three copies, no VAT
    public void WholeMonth(ulong price, ulong copies, ulong rate, ulong expected)
    {
        const decimal period = 719.999722222222m;
        Assert.Equal(expected, VerifiedBilling.StretchGross(price, copies, Units(period), Units(period), rate));
        Assert.Equal(expected, Cents(BillingArithmetic.ApplyVat(
            BillingArithmetic.Prorate(price / 100m, (int)copies, period, period), RateString(rate)).Gross));
    }

    /// <summary>
    /// Every split of totals around €15.80 over up to three small shares: equal remainders are
    /// common here, and on either side of the point where decimal keeps one digit less.
    /// </summary>
    [Fact]
    public void SmallShares_AllAgreeUpToTies()
    {
        var ties = 0;
        for (ulong total = 1_570; total <= 1_610; total++)
        for (ulong a = 1; a <= 12; a++)
        for (ulong b = 1; b <= 12; b++)
        for (ulong c = 0; c <= 12; c++)
        {
            ulong[] shares = c == 0 ? [a, b] : [a, b, c];
            var backend = BillingArithmetic.AllocateRounded(shares.Select(s => (decimal)s).ToList(), total / 100m).Select(Cents).ToList();
            var lean = VerifiedBilling.Allocate(total, shares);
            var t = VerifiedBilling.AllocateTies(total, shares);
            Assert.True(SameUpToTies(backend, lean, t), $"{total} over [{string.Join(", ", shares)}]");
            if (!backend.SequenceEqual(lean)) ties++;
        }
        // The backend breaks some of those ties differently from line order; the proofs cover both.
        Assert.True(ties > 0);
    }

    /// <summary>Remainders of 2/3 cent each: line order gives the cents to the first two lines,
    /// decimal precision to the largest line. Both are a valid largest-remainder split.</summary>
    [Fact]
    public void EqualRemainders_EitherLineMayGetTheCent()
    {
        Assert.Equal([264UL, 264, 1054], VerifiedBilling.Allocate(1_582, [1, 1, 4]));
        Assert.Equal([2.64m, 2.63m, 10.55m], BillingArithmetic.AllocateRounded([1m, 1m, 4m], 15.82m));
        Assert.All(VerifiedBilling.AllocateTies(1_582, [1, 1, 4]), t => Assert.True(t.Tied));
    }

    [Fact]
    public void TwoCentsOverThreeEqualLines()
    {
        Assert.Equal([1UL, 1, 0], VerifiedBilling.Allocate(2, [1, 1, 1]));
        Assert.Equal([0.01m, 0.01m, 0m], BillingArithmetic.AllocateRounded([1m, 1m, 1m], 0.02m));
    }

    [Fact]
    public void Group_FromManyThreads()
    {
        var results = new System.Collections.Concurrent.ConcurrentBag<ulong>();
        Parallel.For(0, 10_000, new ParallelOptions { MaxDegreeOfParallelism = 16 },
            _ => results.Add(VerifiedBilling.StretchGross(500, 2, Units(400m), Units(719.999722222222m), 1900)));
        Assert.All(results, r => Assert.Equal(661UL, r));
    }
}
