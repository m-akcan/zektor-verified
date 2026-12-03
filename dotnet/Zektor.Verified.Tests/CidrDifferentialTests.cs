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

    // ---- IPv6 generators ----
    // FsCheck's default ulong grows with the test size and stays under 100, which kept both halves
    // of every IPv6 case below 100 (0:0:0:a::b). These draw the whole 128 bits instead.

    private static readonly Gen<ulong> AnyHalf =
        Gen.Choose(int.MinValue, int.MaxValue).SelectMany(a => Gen.Choose(int.MinValue, int.MaxValue), (a, b) => (ulong)(uint)a << 32 | (uint)b);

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
    public bool NormalizeV4_AgreesWithBackend(uint address, byte prefixSeed)
    {
        var prefix = prefixSeed % 33;
        var a = V4(address);
        return Backend($"{a}/{prefix}") == $"{VerifiedCidr.Normalize(a, prefix)}/{prefix}";
    }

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
    public bool BareAddress_IsItsOwnRange(uint address)
    {
        var a = V4(address);
        return Backend(a.ToString()) == $"{VerifiedCidr.Normalize(a, 32)}/32";
    }

    /// <summary>Half the time the second address shares the first one's high bits, so both answers occur.</summary>
    [Property(MaxTest = Runs)]
    public bool ContainsV4_AgreesWithBackend(uint network, uint other, byte prefixSeed, bool near)
    {
        var prefix = prefixSeed % 33;
        var x = near ? (network & 0xFFFF0000u) | (other & 0xFFFFu) : other;
        var stored = Backend($"{V4(network)}/{prefix}");
        var net = IPAddress.Parse(stored[..stored.IndexOf('/')]);
        return CidrRange.Contains(stored, V4(x)) == VerifiedCidr.Contains(net, prefix, V4(x));
    }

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
