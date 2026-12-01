using System.Runtime.InteropServices;

namespace Zektor.Verified;

/// <summary>Loads libzektor_verified and starts the Lean runtime in it, once for the whole assembly.</summary>
internal static partial class Native
{
    public const string Library = "zektor_verified";

    [ThreadStatic] private static bool _threadReady;

    static Native()
    {
        NativeLibrary.SetDllImportResolver(typeof(Native).Assembly, (name, assembly, path) =>
            name == Library && NativeLibrary.TryLoad(Path.Combine(AppContext.BaseDirectory, NativeFileName), out var handle)
                ? handle
                : IntPtr.Zero);
        if (zv_init() != 1)
            throw new InvalidOperationException("The Lean runtime in libzektor_verified didn't start.");
    }

    private static string NativeFileName =>
        OperatingSystem.IsMacOS() ? "libzektor_verified.dylib" : "libzektor_verified.so";

    /// <summary>Runs the static constructor: loads the library and starts Lean.</summary>
    public static void Load() { }

    /// <summary>Registers the calling thread with the Lean runtime, once; needed before anything that allocates Lean numbers.</summary>
    public static void EnsureThread()
    {
        if (_threadReady) return;
        zv_thread_init();
        _threadReady = true;
    }

    [LibraryImport(Library)] private static partial byte zv_init();
    [LibraryImport(Library)] private static partial void zv_thread_init();
}
