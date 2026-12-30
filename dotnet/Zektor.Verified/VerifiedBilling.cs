using System.Runtime.InteropServices;

namespace Zektor.Verified;

/// <summary>
/// Invoice arithmetic, computed by the Lean definitions proven in ZektorVerified/Billing.lean: a
/// stretch never costs more than the month, the lines add up to the total, credit is neither made
/// nor lost, and VAT comes back out of a gross as it went in.
///
/// Money is in cents and VAT rates in hundredths of a percent (1900 is 19.00 %). Hours are in any
/// unit, as long as a stretch and its period share it.
/// </summary>
public static partial class VerifiedBilling
{
    private const string Library = Native.Library;

    static VerifiedBilling() => Native.Load();

    /// <summary>What <paramref name="hours"/> of <paramref name="periodHours"/> on a plan of
    /// <paramref name="priceCents"/> net a month costs, gross, for <paramref name="copies"/> copies.</summary>
    public static ulong StretchGross(ulong priceCents, ulong copies, ulong hours, ulong periodHours, ulong rate)
    {
        Native.EnsureThread();
        return zv_bill_stretch_gross(priceCents, copies, hours, periodHours, rate);
    }

    /// <summary>
    /// A group of lines, as the invoice draft makes one for an instance: up to four stretches of
    /// <c>Hours</c> of <paramref name="periodHours"/> on plans of <c>PriceCents</c> a month, with
    /// <paramref name="copies"/> copies, rounded once and split across one line each.
    /// </summary>
    public static (ulong Gross, ulong[] Lines) Group(ulong rate, ulong periodHours, ulong copies,
        IReadOnlyList<(ulong PriceCents, ulong Hours)> stretches)
    {
        if (stretches.Count > 4)
            throw new ArgumentException("At most four stretches cross to Lean.", nameof(stretches));
        (ulong P, ulong H) At(int i) => i < stretches.Count ? stretches[i] : (0, 0);
        var (s0, s1, s2, s3) = (At(0), At(1), At(2), At(3));
        var n = (ulong)stretches.Count;
        Native.EnsureThread();
        var gross = zv_bill_group_gross(rate, periodHours, copies, n, s0.P, s0.H, s1.P, s1.H, s2.P, s2.H, s3.P, s3.H);
        var lines = new ulong[stretches.Count];
        for (var i = 0; i < lines.Length; i++)
            lines[i] = zv_bill_group_line(rate, periodHours, copies, n, s0.P, s0.H, s1.P, s1.H, s2.P, s2.H, s3.P, s3.H, (ulong)i);
        return (gross, lines);
    }

    /// <summary><paramref name="totalCents"/> split across lines in proportion to <paramref name="shares"/> (at most four).</summary>
    public static ulong[] Allocate(ulong totalCents, IReadOnlyList<ulong> shares)
    {
        var (n, x0, x1, x2, x3) = Spread(shares);
        Native.EnsureThread();
        var parts = new ulong[shares.Count];
        for (var i = 0; i < parts.Length; i++)
            parts[i] = zv_bill_allocate(totalCents, n, x0, x1, x2, x3, (ulong)i);
        return parts;
    }

    /// <summary>
    /// For each line of <see cref="Allocate"/>: its share floored to the cent, and whether it ties
    /// across the cut with a line that lost exactly as much, so that either of them may get the cent.
    /// </summary>
    public static (ulong Floor, bool Tied)[] AllocateTies(ulong totalCents, IReadOnlyList<ulong> shares)
    {
        var (n, x0, x1, x2, x3) = Spread(shares);
        Native.EnsureThread();
        return Enumerable.Range(0, shares.Count)
            .Select(i => (zv_bill_allocate_floor(totalCents, n, x0, x1, x2, x3, (ulong)i),
                          zv_bill_allocate_tied(totalCents, n, x0, x1, x2, x3, (ulong)i) == 1))
            .ToArray();
    }

    /// <summary><see cref="AllocateTies"/> for the lines of <see cref="Group"/>.</summary>
    public static (ulong Floor, bool Tied)[] GroupTies(ulong rate, ulong periodHours, ulong copies,
        IReadOnlyList<(ulong PriceCents, ulong Hours)> stretches)
    {
        (ulong P, ulong H) At(int i) => i < stretches.Count ? stretches[i] : (0, 0);
        var (s0, s1, s2, s3) = (At(0), At(1), At(2), At(3));
        var n = (ulong)stretches.Count;
        Native.EnsureThread();
        return Enumerable.Range(0, stretches.Count)
            .Select(i => (zv_bill_group_floor(rate, periodHours, copies, n, s0.P, s0.H, s1.P, s1.H, s2.P, s2.H, s3.P, s3.H, (ulong)i),
                          zv_bill_group_tied(rate, periodHours, copies, n, s0.P, s0.H, s1.P, s1.H, s2.P, s2.H, s3.P, s3.H, (ulong)i) == 1))
            .ToArray();
    }

    /// <summary>Credit spent on a total: what is applied, what is left to charge, and what credit remains.</summary>
    public static (ulong Applied, ulong Charged, long Remaining) ApplyCredit(long creditCents, ulong totalCents)
    {
        Native.EnsureThread();
        return (zv_bill_credit_applied(creditCents, totalCents),
                zv_bill_credit_charged(creditCents, totalCents),
                zv_bill_credit_remaining(creditCents, totalCents));
    }

    /// <summary>
    /// A month of <paramref name="owedCents"/> drawn on a prepaid balance: what it takes, the VAT inside
    /// that, the bonus on top, and what is left to charge.
    /// </summary>
    public static (ulong Applied, ulong Vat, ulong Bonus, ulong Due) ApplyPrepay(ulong balanceCents, ulong vatCents, ulong owedCents)
    {
        Native.EnsureThread();
        return (zv_bill_prepay_applied(balanceCents, vatCents, owedCents),
                zv_bill_prepay_vat(balanceCents, vatCents, owedCents),
                zv_bill_prepay_bonus(balanceCents, vatCents, owedCents),
                zv_bill_prepay_due(balanceCents, vatCents, owedCents));
    }

    /// <summary>VAT on a net of <paramref name="netMillionths"/> millionths of a euro: (gross, VAT) in cents.</summary>
    public static (ulong Gross, ulong Vat) ApplyVat(ulong netMillionths, ulong rate)
    {
        Native.EnsureThread();
        return (zv_bill_vat_gross(netMillionths, rate), zv_bill_vat_amount(netMillionths, rate));
    }

    /// <summary>The VAT in <paramref name="grossCents"/>, in cents.</summary>
    public static ulong VatFromGross(ulong grossCents, ulong rate)
    {
        Native.EnsureThread();
        return zv_bill_vat_from_gross(grossCents, rate);
    }

    private static (ulong N, ulong X0, ulong X1, ulong X2, ulong X3) Spread(IReadOnlyList<ulong> shares)
    {
        if (shares.Count > 4)
            throw new ArgumentException("At most four shares cross to Lean.", nameof(shares));
        ulong At(int i) => i < shares.Count ? shares[i] : 0;
        return ((ulong)shares.Count, At(0), At(1), At(2), At(3));
    }

    [LibraryImport(Library)] private static partial ulong zv_bill_stretch_gross(ulong p, ulong c, ulong h, ulong hh, ulong r);
    [LibraryImport(Library)] private static partial ulong zv_bill_group_gross(ulong r, ulong hh, ulong c, ulong n,
        ulong p0, ulong h0, ulong p1, ulong h1, ulong p2, ulong h2, ulong p3, ulong h3);
    [LibraryImport(Library)] private static partial ulong zv_bill_group_line(ulong r, ulong hh, ulong c, ulong n,
        ulong p0, ulong h0, ulong p1, ulong h1, ulong p2, ulong h2, ulong p3, ulong h3, ulong i);
    [LibraryImport(Library)] private static partial ulong zv_bill_allocate(ulong total, ulong n, ulong x0, ulong x1, ulong x2, ulong x3, ulong i);
    [LibraryImport(Library)] private static partial ulong zv_bill_allocate_floor(ulong total, ulong n, ulong x0, ulong x1, ulong x2, ulong x3, ulong i);
    [LibraryImport(Library)] private static partial byte zv_bill_allocate_tied(ulong total, ulong n, ulong x0, ulong x1, ulong x2, ulong x3, ulong i);
    [LibraryImport(Library)] private static partial ulong zv_bill_group_floor(ulong r, ulong hh, ulong c, ulong n,
        ulong p0, ulong h0, ulong p1, ulong h1, ulong p2, ulong h2, ulong p3, ulong h3, ulong i);
    [LibraryImport(Library)] private static partial byte zv_bill_group_tied(ulong r, ulong hh, ulong c, ulong n,
        ulong p0, ulong h0, ulong p1, ulong h1, ulong p2, ulong h2, ulong p3, ulong h3, ulong i);
    [LibraryImport(Library)] private static partial ulong zv_bill_credit_applied(long credit, ulong total);
    [LibraryImport(Library)] private static partial ulong zv_bill_credit_charged(long credit, ulong total);
    [LibraryImport(Library)] private static partial long zv_bill_credit_remaining(long credit, ulong total);
    [LibraryImport(Library)] private static partial ulong zv_bill_prepay_applied(ulong balance, ulong vat, ulong owed);
    [LibraryImport(Library)] private static partial ulong zv_bill_prepay_vat(ulong balance, ulong vat, ulong owed);
    [LibraryImport(Library)] private static partial ulong zv_bill_prepay_bonus(ulong balance, ulong vat, ulong owed);
    [LibraryImport(Library)] private static partial ulong zv_bill_prepay_due(ulong balance, ulong vat, ulong owed);
    [LibraryImport(Library)] private static partial ulong zv_bill_vat_gross(ulong n, ulong r);
    [LibraryImport(Library)] private static partial ulong zv_bill_vat_amount(ulong n, ulong r);
    [LibraryImport(Library)] private static partial ulong zv_bill_vat_from_gross(ulong g, ulong r);
}
