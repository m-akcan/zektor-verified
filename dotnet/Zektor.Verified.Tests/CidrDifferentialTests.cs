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

    private static IPAddress V6(ulong hi, ulong lo)
    {
        var b = new byte[16];
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64BigEndian(b, hi);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64BigEndian(b.AsSpan(8), lo);
        return new IPAddress(b);
    }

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

    [Property(MaxTest = Runs)]
    public bool NormalizeV6_AgreesWithBackend(ulong hi, ulong lo, byte prefixSeed)
    {
        var prefix = prefixSeed % 129;
        var a = V6(hi, lo);
        return Backend($"{a}/{prefix}") == $"{VerifiedCidr.Normalize(a, prefix)}/{prefix}";
    }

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

    [Property(MaxTest = Runs)]
    public bool ContainsV6_AgreesWithBackend(ulong hi, ulong lo, ulong otherLo, byte prefixSeed, bool near)
    {
        var prefix = prefixSeed % 129;
        var x = V6(hi, near ? otherLo : ~lo);
        var stored = Backend($"{V6(hi, lo)}/{prefix}");
        var net = IPAddress.Parse(stored[..stored.IndexOf('/')]);
        return CidrRange.Contains(stored, x) == VerifiedCidr.Contains(net, prefix, x);
    }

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
