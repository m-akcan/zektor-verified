using System.Net;
using System.Net.Sockets;
using System.Runtime.InteropServices;

namespace Zektor.Verified;

/// <summary>
/// IP rule ranges, computed by the Lean definitions proven in ZektorVerified/Cidr.lean
/// (normalising is idempotent, a range contains its own address, host bits are zero, a wider
/// range contains a narrower one's addresses).
/// </summary>
public static partial class VerifiedCidr
{
    private const string Library = "zektor_verified";

    [ThreadStatic] private static bool _threadReady;

    static VerifiedCidr()
    {
        NativeLibrary.SetDllImportResolver(typeof(VerifiedCidr).Assembly, (name, assembly, path) =>
            name == Library && NativeLibrary.TryLoad(Path.Combine(AppContext.BaseDirectory, NativeFileName), out var handle)
                ? handle
                : IntPtr.Zero);
        if (zv_init() != 1)
            throw new InvalidOperationException("The Lean runtime in libzektor_verified didn't start.");
    }

    private static string NativeFileName =>
        OperatingSystem.IsMacOS() ? "libzektor_verified.dylib" : "libzektor_verified.so";

    /// <summary>The network address of <paramref name="address"/>/<paramref name="prefix"/>.</summary>
    public static IPAddress Normalize(IPAddress address, int prefix)
    {
        var p = CheckedPrefix(address, prefix);
        if (address.AddressFamily == AddressFamily.InterNetwork)
            return FromV4(zv_normalize_v4(ToV4(address), p));

        var (hi, lo) = ToV6(address);
        EnsureThread();
        return FromV6(zv_normalize_v6_hi(hi, lo, p), zv_normalize_v6_lo(hi, lo, p));
    }

    /// <summary>Whether the range <paramref name="network"/>/<paramref name="prefix"/>, as stored (normalised), contains <paramref name="address"/>.</summary>
    public static bool Contains(IPAddress network, int prefix, IPAddress address)
    {
        if (network.AddressFamily != address.AddressFamily)
            return false;
        var p = CheckedPrefix(network, prefix);
        if (network.AddressFamily == AddressFamily.InterNetwork)
            return zv_contains_v4(ToV4(network), p, ToV4(address)) == 1;

        var (nHi, nLo) = ToV6(network);
        var (hi, lo) = ToV6(address);
        EnsureThread();
        return zv_contains_v6(nHi, nLo, p, hi, lo) == 1;
    }

    private static byte CheckedPrefix(IPAddress address, int prefix)
    {
        var max = address.AddressFamily == AddressFamily.InterNetwork ? 32 : 128;
        if (address.AddressFamily is not (AddressFamily.InterNetwork or AddressFamily.InterNetworkV6))
            throw new ArgumentException("Not an IPv4 or IPv6 address.", nameof(address));
        if (prefix < 0 || prefix > max)
            throw new ArgumentOutOfRangeException(nameof(prefix), prefix, $"0 to {max}");
        return (byte)prefix;
    }

    // The IPv6 functions allocate Lean numbers, which needs the calling thread registered.
    private static void EnsureThread()
    {
        if (_threadReady) return;
        zv_thread_init();
        _threadReady = true;
    }

    private static uint ToV4(IPAddress a)
    {
        Span<byte> b = stackalloc byte[4];
        a.TryWriteBytes(b, out _);
        return (uint)b[0] << 24 | (uint)b[1] << 16 | (uint)b[2] << 8 | b[3];
    }

    private static IPAddress FromV4(uint v) =>
        new([(byte)(v >> 24), (byte)(v >> 16), (byte)(v >> 8), (byte)v]);

    private static (ulong Hi, ulong Lo) ToV6(IPAddress a)
    {
        Span<byte> b = stackalloc byte[16];
        a.TryWriteBytes(b, out _);
        return (System.Buffers.Binary.BinaryPrimitives.ReadUInt64BigEndian(b),
                System.Buffers.Binary.BinaryPrimitives.ReadUInt64BigEndian(b[8..]));
    }

    private static IPAddress FromV6(ulong hi, ulong lo)
    {
        var b = new byte[16];
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64BigEndian(b, hi);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64BigEndian(b.AsSpan(8), lo);
        return new IPAddress(b);
    }

    [LibraryImport(Library)] private static partial byte zv_init();
    [LibraryImport(Library)] private static partial void zv_thread_init();
    [LibraryImport(Library)] private static partial uint zv_normalize_v4(uint addr, byte prefix);
    [LibraryImport(Library)] private static partial byte zv_contains_v4(uint net, byte prefix, uint addr);
    [LibraryImport(Library)] private static partial ulong zv_normalize_v6_hi(ulong hi, ulong lo, byte prefix);
    [LibraryImport(Library)] private static partial ulong zv_normalize_v6_lo(ulong hi, ulong lo, byte prefix);
    [LibraryImport(Library)] private static partial byte zv_contains_v6(ulong netHi, ulong netLo, byte prefix, ulong hi, ulong lo);
}
