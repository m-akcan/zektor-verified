using System.Runtime.InteropServices;

namespace Zektor.Verified;

/// <summary>
/// The IP rule document the edge proxies read, published by the Lean definition proven in
/// ZektorVerified/IpAcl.lean: with ranges matched as Cidr.contains matches them, the decision on it
/// allows a connection exactly when the whole-database rules are none or one contains the address,
/// and so do the role's.
/// </summary>
public static partial class VerifiedIpAcl
{
    private const string Library = Native.Library;

    static VerifiedIpAcl() => Native.Load();

    /// <summary>Whom a rule applies to.</summary>
    public abstract record Scope
    {
        public sealed record Whole : Scope;
        /// <summary>The role keyed <paramref name="Key"/> (1 to 253).</summary>
        public sealed record Role(byte Key) : Scope;
        /// <summary>A role rule whose role is gone.</summary>
        public sealed record Orphan : Scope;
    }

    /// <summary>A published document: rule numbers for the whole database, and per role key.</summary>
    public sealed record Document(IReadOnlyList<int> Whole, IReadOnlyList<(byte Key, IReadOnlyList<int> Rules)> Roles);

    /// <summary>
    /// The document published for up to four rules, given by scope; rule <c>i</c> appears in it as
    /// <c>i</c>. Null when the key is deleted instead.
    /// </summary>
    public static Document? Publish(IReadOnlyList<Scope> rules)
    {
        if (rules.Count > 4)
            throw new ArgumentException("At most four rules cross to Lean.", nameof(rules));
        byte Code(int i) => i >= rules.Count ? (byte)0 : rules[i] switch
        {
            Scope.Whole => (byte)0,
            Scope.Orphan => (byte)255,
            Scope.Role { Key: > 0 and < 254 } r => r.Key,
            _ => throw new ArgumentException("A role key is 1 to 253.", nameof(rules)),
        };
        var (n, s0, s1, s2, s3) = ((byte)rules.Count, Code(0), Code(1), Code(2), Code(3));

        Native.EnsureThread();
        var code = new List<byte>();
        for (byte k = 0; ; k++)
        {
            var c = zv_acl_document(n, s0, s1, s2, s3, k);
            if (c == 254) break;
            code.Add(c);
        }
        return Decode(code);
    }

    /// <summary>Reads the list <c>1, whole…, 255, (key, rules…, 255)…</c>; empty is no document.</summary>
    private static Document? Decode(List<byte> code)
    {
        if (code.Count == 0)
            return null;
        var at = 1;
        var whole = new List<int>();
        while (code[at] != 255) whole.Add(code[at++]);
        at++;
        var roles = new List<(byte, IReadOnlyList<int>)>();
        while (at < code.Count)
        {
            var key = code[at++];
            var list = new List<int>();
            while (code[at] != 255) list.Add(code[at++]);
            at++;
            roles.Add((key, list));
        }
        return new Document(whole, roles);
    }

    [LibraryImport(Library)] private static partial byte zv_acl_document(byte n, byte s0, byte s1, byte s2, byte s3, byte k);
}
