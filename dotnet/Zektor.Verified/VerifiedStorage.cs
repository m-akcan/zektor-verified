using System.Runtime.InteropServices;

namespace Zektor.Verified;

/// <summary>
/// Storage rules, computed by the Lean definitions proven in ZektorVerified/Storage.lean: storage
/// never shrinks, the charge above the plan is zero at or below it and never falls on the same
/// plan, and a node's pool backs everything sold on it with a fifth on top.
///
/// Storage is in MB (1024 to the GB), sizes in GB, money in cents.
/// </summary>
public static partial class VerifiedStorage
{
    private const string Library = Native.Library;

    static VerifiedStorage() => Native.Load();

    /// <summary><paramref name="mb"/> in whole GB, rounded up.</summary>
    public static ulong Gb(ulong mb) { Native.EnsureThread(); return zv_storage_gb(mb); }

    /// <summary>What storage of <paramref name="sizeGb"/> on a plan including <paramref name="planGb"/> costs a month above the plan.</summary>
    public static ulong AbovePlanCents(ulong sizeGb, ulong planGb) { Native.EnsureThread(); return zv_storage_above_plan_cents(sizeGb, planGb); }

    /// <summary>What a plan change asks for: the larger of the storage now and the plan's.</summary>
    public static ulong KeptMb(ulong askedMb, ulong planMb) { Native.EnsureThread(); return zv_storage_kept_mb(askedMb, planMb); }

    /// <summary>The pool, in GB, that backs <paramref name="soldMb"/> sold on a node.</summary>
    public static ulong PoolGb(ulong soldMb) { Native.EnsureThread(); return zv_storage_pool_gb(soldMb); }

    [LibraryImport(Library)] private static partial ulong zv_storage_gb(ulong mb);
    [LibraryImport(Library)] private static partial ulong zv_storage_above_plan_cents(ulong sizeGb, ulong planGb);
    [LibraryImport(Library)] private static partial ulong zv_storage_kept_mb(ulong askedMb, ulong planMb);
    [LibraryImport(Library)] private static partial ulong zv_storage_pool_gb(ulong mb);
}
