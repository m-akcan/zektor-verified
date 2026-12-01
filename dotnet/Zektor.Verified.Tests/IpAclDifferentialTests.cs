using FsCheck;
using FsCheck.Fluent;
using FsCheck.Xunit;
using RedisBaaS.DTOs.Instances;
using RedisBaaS.Entities;
using RedisBaaS.Services;
using Zektor.Verified;
using Xunit;
using Scope = Zektor.Verified.VerifiedIpAcl.Scope;

namespace Zektor.Verified.Tests;

/// <summary>
/// The document the backend's IpRestrictionService publishes for the edge proxies, against the
/// proven Lean definition, for random rules: which rules go to the whole database, which to each
/// role and in what order, and which are left out. Rule <c>i</c> gets the range 10.0.i.0/24 so the
/// backend's document says which rule went where.
/// </summary>
public class IpAclDifferentialTests
{
    private const int Runs = 20_000;
    private const int InstanceId = 42;

    /// <summary>Mostly whole-database rules and three roles, so roles share rules; sometimes a role that is gone.</summary>
    private static readonly Gen<Scope> Scopes =
        Gen.Frequency(
            (3, Gen.Constant<Scope>(new Scope.Whole())),
            (4, Gen.Choose(1, 3).Select(k => (Scope)new Scope.Role((byte)k))),
            (1, Gen.Constant<Scope>(new Scope.Orphan())));

    private static readonly Gen<List<Scope>> RuleSets = Gen.Choose(0, 4).SelectMany(n => Gen.ListOf(Scopes, n)).Select(l => l.ToList());

    private static IpRestrictionRule BackendRule(Scope scope, int i)
    {
        var rule = new IpRestrictionRule { Id = i + 1, InstanceId = InstanceId, Cidr = $"10.0.{i}.0/24" };
        switch (scope)
        {
            case Scope.Role r:
                rule.PostgresRoleId = r.Key;
                rule.Role = new PostgresRole { Id = r.Key, InstanceId = InstanceId, Name = $"role {r.Key}", Username = $"r{r.Key}.zk{InstanceId}" };
                break;
            case Scope.Orphan:
                rule.PostgresRoleId = 99;
                break;
        }
        return rule;
    }

    private static int RuleOf(string cidr) => int.Parse(cidr.Split('.')[2]);

    /// <summary>The backend's document in rule numbers and role keys; its dictionary keeps insertion order.</summary>
    private static VerifiedIpAcl.Document? Numbered(IpAclDocument? document) => document is null ? null : new(
        document.Instance.Select(RuleOf).ToList(),
        document.Roles.Select(kv => (byte.Parse(kv.Key[1..]), (IReadOnlyList<int>)kv.Value.Select(RuleOf).ToList())).ToList());

    private static bool Same(VerifiedIpAcl.Document? a, VerifiedIpAcl.Document? b) =>
        a is null || b is null
            ? a is null && b is null
            : a.Whole.SequenceEqual(b.Whole)
              && a.Roles.Count == b.Roles.Count
              && a.Roles.Zip(b.Roles).All(p => p.First.Key == p.Second.Key && p.First.Rules.SequenceEqual(p.Second.Rules));

    [Property(MaxTest = Runs)]
    public Property Document_AgreesWithBackend() => Prop.ForAll(Arb.From(RuleSets), scopes =>
    {
        var backend = Numbered(IpRestrictionService.BuildDocument(scopes.Select(BackendRule).ToList()));
        return Same(backend, VerifiedIpAcl.Publish(scopes))
            .Classify(backend is null, "no document")
            .Classify(backend is { Whole.Count: 0, Roles.Count: 0 }, "empty document")
            .Classify(backend?.Roles.Any(r => r.Rules.Count > 1) == true, "a role with several rules");
    });

    [Fact]
    public void Example()
    {
        Scope[] scopes = [new Scope.Role(2), new Scope.Whole(), new Scope.Orphan(), new Scope.Role(2)];
        var lean = VerifiedIpAcl.Publish(scopes)!;
        Assert.Equal([1], lean.Whole);
        Assert.Equal((byte)2, Assert.Single(lean.Roles).Key);
        Assert.Equal([0, 3], lean.Roles[0].Rules);
        Assert.True(Same(lean, Numbered(IpRestrictionService.BuildDocument(scopes.Select(BackendRule).ToList()))));
        Assert.Null(VerifiedIpAcl.Publish([]));
    }
}
