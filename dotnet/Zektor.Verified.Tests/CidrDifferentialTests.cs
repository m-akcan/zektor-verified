using System.Net;
using FsCheck;
using FsCheck.Fluent;
using FsCheck.Xunit;
using RedisBaaS.Configuration;
using Zektor.Verified;
using Xunit;

namespace Zektor.Verified.Tests;

/// <summary>
/// The backend's CidrRange against the proven Lean definitions, on random addresses and prefixes.
/// Any disagreement is a bug in one of them, and the Lean side is proven.
/// </summary>
public class CidrDifferentialTests
{
    private const int Runs = 20_000;

    private static IPAddress V4(uint v) => new([(byte)(v >> 24), (byte)(v >> 16), (byte)(v >> 8), (byte)v]);

    private static IPAddress V6(UInt128 v)
    {
        var b = new byte[16];
        System.Buffers.Binary.BinaryPrimitives.WriteUInt128BigEndian(b, v);
        return new IPAddress(b);
    }

    // FsCheck's default uint and ulong grow with the test size and stay under about 100, which kept
    // every IPv4 case in 0.0.0.0-0.0.0.100 and both halves of every IPv6 case below 100
    // (0:0:0:a::b). These draw every bit instead.

    private static readonly Gen<uint> AnyUInt = Gen.Choose(int.MinValue, int.MaxValue).Select(i => (uint)i);

    // ---- IPv4 generators ----

    private static uint Bit4(int k) => 1u << (31 - k);

    /// <summary>The top <paramref name="bits"/> bits set.</summary>
    private static uint Mask4(int bits) => bits == 0 ? 0u : uint.MaxValue << (32 - bits);

    /// <summary>
    /// About half uniform over all 32 bits, the rest 0.0.0.0, 255.255.255.255, the private ranges
    /// 10/8, 172.16/12 and 192.168/16, and one bit set or cleared anywhere.
    /// </summary>
    private static readonly Gen<uint> V4Addresses = Gen.Frequency(
        (8, AnyUInt),
        (1, Gen.Elements(0u, uint.MaxValue)),
        (3, Gen.Elements((Net: 0x0A00_0000u, Bits: 8), (Net: 0xAC10_0000u, Bits: 12), (Net: 0xC0A8_0000u, Bits: 16))
            .SelectMany(_ => AnyUInt, (range, v) => range.Net | v & ~Mask4(range.Bits))),
        (1, Gen.Choose(0, 31).Select(Bit4)),
        (1, Gen.Choose(0, 31).Select(k => ~Bit4(k))));

    /// <summary>Any prefix, a quarter of the time one on a boundary.</summary>
    private static readonly Gen<int> V4Prefixes = Gen.Frequency(
        (3, Gen.Choose(0, 32)),
        (1, Gen.Elements(0, 1, 7, 8, 9, 12, 16, 24, 31, 32)));

    public sealed record V4Range(uint Address, int Prefix)
    {
        public override string ToString() => $"{V4(Address)}/{Prefix}";
    }

    private static readonly Gen<V4Range> V4Ranges =
        V4Addresses.SelectMany(_ => V4Prefixes, (a, p) => new V4Range(a, p));

    public sealed record V4Pair(uint Network, int Prefix, uint Client)
    {
        public override string ToString() => $"{V4(Network)}/{Prefix} and {V4(Client)}";
    }

    /// <summary>The client is made from the network's address as in <see cref="V6Pairs"/>.</summary>
    private static readonly Gen<V4Pair> V4Pairs =
        from range in V4Ranges
        from client in Gen.Frequency(
            (3, Gen.Choose(0, 31).Select(k => range.Address ^ Bit4(k))),
            (3, Gen.Choose(0, 32).SelectMany(_ => V4Addresses, (k, r) => range.Address & Mask4(k) | r & ~Mask4(k))),
            (1, Gen.Constant(range.Address)),
            (2, V4Addresses))
        select new V4Pair(range.Address, range.Prefix, client);

    // ---- IPv6 generators ----

    private static readonly Gen<ulong> AnyHalf =
        AnyUInt.SelectMany(_ => AnyUInt, (a, b) => (ulong)a << 32 | b);

    private static UInt128 Bit(int k) => UInt128.One << (127 - k);

    /// <summary>The top <paramref name="bits"/> bits set.</summary>
    private static UInt128 Mask(int bits) => bits == 0 ? UInt128.Zero : UInt128.MaxValue << (128 - bits);

    /// <summary>
    /// About half uniform over all 128 bits, the rest from the regions where the rules turn: ::, ::1 and all
    /// ones, IPv4-mapped ::ffff:0:0/96, IPv4-compatible ::/96 and the ::/104 that stays IPv6,
    /// link-local fe80::/10, and one bit set or cleared anywhere, the high ones included.
    /// </summary>
    private static readonly Gen<UInt128> V6Addresses = Gen.Frequency(
        (8, AnyHalf.SelectMany(_ => AnyHalf, (hi, lo) => new UInt128(hi, lo))),
        (1, Gen.Elements(UInt128.Zero, UInt128.One, UInt128.MaxValue)),
        (2, AnyHalf.Select(v => (UInt128)(0xFFFF_0000_0000UL | (uint)v))),
        (1, AnyHalf.Select(v => (UInt128)(uint)v)),
        (1, Gen.Choose(0, 0xFF_FFFF).Select(v => (UInt128)(uint)v)),
        (2, AnyHalf.SelectMany(_ => AnyHalf, (hi, lo) => new UInt128(0xFE80_0000_0000_0000UL | hi & 0x003F_FFFF_FFFF_FFFFUL, lo))),
        (1, Gen.Choose(0, 127).Select(Bit)),
        (1, Gen.Choose(0, 127).Select(k => ~Bit(k))));

    /// <summary>Any prefix, a quarter of the time one on a boundary.</summary>
    private static readonly Gen<int> V6Prefixes = Gen.Frequency(
        (3, Gen.Choose(0, 128)),
        (1, Gen.Elements(0, 1, 10, 63, 64, 65, 95, 96, 97, 127, 128)));

    /// <summary>IPv4-mapped (::ffff:a.b.c.d) or IPv4-compatible (::a.b.c.d outside ::/104), which the backend refuses as a rule.</summary>
    private static bool EmbedsIPv4(UInt128 a) => a >> 32 == 0xFFFFu || (a >> 32 == 0u && a >> 24 != 0u);

    public sealed record V6Range(UInt128 Address, int Prefix)
    {
        public override string ToString() => $"{V6(Address)}/{Prefix}";
    }

    private static readonly Gen<V6Range> V6Ranges =
        V6Addresses.SelectMany(_ => V6Prefixes, (a, p) => new V6Range(a, p));

    public sealed record V6Pair(UInt128 Network, int Prefix, UInt128 Client)
    {
        public override string ToString() => $"{V6(Network)}/{Prefix} and {V6(Client)}";
    }

    /// <summary>
    /// The client is the network's address with one bit flipped (inside exactly when the bit is
    /// past the prefix), with its top k bits kept and the rest random, the same address, or any
    /// other, so both answers occur at every prefix but /0, which contains everything.
    /// </summary>
    private static readonly Gen<V6Pair> V6Pairs =
        from range in V6Ranges
        from client in Gen.Frequency(
            (3, Gen.Choose(0, 127).Select(k => range.Address ^ Bit(k))),
            (3, Gen.Choose(0, 128).SelectMany(_ => V6Addresses, (k, r) => range.Address & Mask(k) | r & ~Mask(k))),
            (1, Gen.Constant(range.Address)),
            (2, V6Addresses))
        select new V6Pair(range.Address, range.Prefix, client);

    private static string Backend(string input) =>
        CidrRange.TryNormalize(input, out var normalized) ? normalized : throw new Exception($"backend refused {input}");

    [Theory]
    [InlineData("10.1.2.3", 16, "10.1.0.0/16")]
    [InlineData("203.0.113.7", 32, "203.0.113.7/32")]
    [InlineData("203.0.113.7", 0, "0.0.0.0/0")]
    [InlineData("2001:db8:0:0:1::5", 64, "2001:db8::/64")]
    public void Examples(string address, int prefix, string expected)
    {
        var a = IPAddress.Parse(address);
        $"{VerifiedCidr.Normalize(a, prefix)}/{prefix}".Should(expected);
        Backend($"{address}/{prefix}").Should(expected);
    }

    [Property(MaxTest = Runs)]
    public Property NormalizeV4_AgreesWithBackend() => Prop.ForAll(Arb.From(V4Ranges), r =>
        Backend(r.ToString()) == $"{VerifiedCidr.Normalize(V4(r.Address), r.Prefix)}/{r.Prefix}");

    /// <summary>An address with an IPv4 address in it is refused, at any prefix; every other agrees.</summary>
    [Property(MaxTest = Runs)]
    public Property NormalizeV6_AgreesWithBackend() => Prop.ForAll(Arb.From(V6Ranges), r =>
    {
        var accepted = CidrRange.TryNormalize(r.ToString(), out var normalized);
        return EmbedsIPv4(r.Address)
            ? !accepted
            : accepted && normalized == $"{VerifiedCidr.Normalize(V6(r.Address), r.Prefix)}/{r.Prefix}";
    });

    [Property(MaxTest = Runs)]
    public Property BareAddress_IsItsOwnRange() => Prop.ForAll(Arb.From(V4Addresses.Select(V4)), a =>
        Backend(a.ToString()) == $"{VerifiedCidr.Normalize(a, 32)}/32");

    [Property(MaxTest = Runs)]
    public Property ContainsV4_AgreesWithBackend() => Prop.ForAll(Arb.From(V4Pairs), c =>
    {
        var stored = Backend($"{V4(c.Network)}/{c.Prefix}");
        var net = IPAddress.Parse(stored[..stored.IndexOf('/')]);
        var x = V4(c.Client);
        return CidrRange.Contains(stored, x) == VerifiedCidr.Contains(net, c.Prefix, x);
    });

    /// <summary>
    /// A range the backend refuses to store is matched in the form Lean normalises it to, so
    /// Contains is compared on IPv4-mapped and -compatible networks too.
    /// </summary>
    [Property(MaxTest = Runs)]
    public Property ContainsV6_AgreesWithBackend() => Prop.ForAll(Arb.From(V6Pairs), c =>
    {
        var input = $"{V6(c.Network)}/{c.Prefix}";
        var stored = CidrRange.TryNormalize(input, out var normalized)
            ? normalized
            : $"{VerifiedCidr.Normalize(V6(c.Network), c.Prefix)}/{c.Prefix}";
        var net = IPAddress.Parse(stored[..stored.IndexOf('/')]);
        var x = V6(c.Client);
        return CidrRange.Contains(stored, x) == VerifiedCidr.Contains(net, c.Prefix, x);
    });

    [Fact]
    public void V6_FromManyThreads()
    {
        var a = IPAddress.Parse("2001:db8:1:2:3:4:5:6");
        var results = new System.Collections.Concurrent.ConcurrentBag<string>();
        Parallel.For(0, 10_000, new ParallelOptions { MaxDegreeOfParallelism = 16 },
            _ => results.Add(VerifiedCidr.Normalize(a, 48).ToString()));
        Assert.All(results, r => Assert.Equal("2001:db8:1::", r));
    }
}

internal static class Assertions
{
    public static void Should(this string actual, string expected) => Assert.Equal(expected, actual);
}
