# zektor-verified

Parts of the Zektor backend, proven correct in Lean 4 and callable from C#.

## At a glance

What is proven in Lean, what is only checked another way, and what is open, by the part of Zektor
it covers. Every proven box is also run against the backend's own C# on random inputs (20,000
cases per property), on every backend change.

```mermaid
flowchart TB
  subgraph billing["Billing: invoices"]
    direction TB
    b1["Proration<br/>a stretch costs between nothing and the month;<br/>more hours never cost less"]:::proven
    b2["Apportioning<br/>lines add up to the total,<br/>each within one cent of its share"]:::proven
    b3["Invoice lines add up to its total"]:::proven
    b4["Credit<br/>applied + charged = total; never negative"]:::proven
    b5["VAT<br/>gross = net + VAT at 19 % and 0 %;<br/>taking VAT back out inverts it"]:::proven
    b6["Storage above the plan, prorated"]:::open
    b7["VAT total printed on the invoice PDF"]:::open
  end

  subgraph storage["Storage"]
    direction TB
    s1["A database's storage never shrinks<br/>(grows, plan changes, restores)"]:::proven
    s2["On the same plan, the storage charge never falls"]:::proven
    s3["Storage stays within its limit"]:::proven
    s4["A node's pool backs what is sold on it<br/>(1.2 × sold, 10 GB steps, the smallest such)"]:::proven
  end

  subgraph ip["IP rules and the edge proxy"]
    direction TB
    i1["Address ranges (IPv4 and IPv6)<br/>normalising, containment, wider ranges"]:::proven
    i2["The published rule document:<br/>a connection is allowed exactly when<br/>the database's and the role's rules allow it"]:::proven
    i3["The edge proxy's Go matcher,<br/>checked against the proof"]:::open
    i4["IPv6 differential tests<br/>across the whole address space"]:::open
  end

  subgraph processes["Processes"]
    direction TB
    p1["Database lifecycle<br/>(create, move, upgrade, delete)"]:::modelled
    p2["Payments: dunning and Mollie webhooks"]:::modelled
    p3["HA switchover, major upgrade, free trials"]:::modelled
    p4["Server capacity and admission"]:::tested
    p5["Team roles × token scopes × pinned tokens"]:::tested
  end

  subgraph legend["Legend"]
    direction LR
    l1["Proven in Lean"]:::proven
    l2["Model-checked in TLA+ (backend repo)"]:::modelled
    l3["Tested, not proven"]:::tested
    l4["Open"]:::open
  end

  classDef proven fill:#dcfce7,stroke:#15803d,color:#14532d
  classDef modelled fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a
  classDef tested fill:#fef3c7,stroke:#b45309,color:#78350f
  classDef open fill:#f3f4f6,stroke:#6b7280,color:#374151,stroke-dasharray:4 3
```

The processes are not in Lean yet: their state machines are model-checked with TLA+ in the backend
repo, capacity has concurrency tests on a real Postgres, and the permission matrix is tested
exhaustively (5,031 combinations).

## Results

Run on 2026-12-02 against backend 3.51.0 (commit `a318e50`):

| Check | Result |
|---|---|
| `lake build` (every proof) | 82 theorems, all closed; no `sorry`, no `native_decide` |
| Axioms (`#print axioms` on all 82) | Only Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`); 8 need none |
| Differential tests against the backend's C# | 36 of 36 pass; random inputs, 20,000 cases per property |
| CI | `lake build` on every push here; the differential tests on every backend change |

What the proofs turned up in the backend, all fixed:

- **IP rules.** The edge proxy read an IPv4-mapped IPv6 range (`::ffff:0:0/96`) as covering every
  IPv4 client, while the backend's own range check said it covered none, so the lockout warning
  and the edge disagreed. The backend refuses such ranges since 3.47.0.
- **Billing.** A code comment said a database used for under about 43 minutes is free; with VAT
  the bound is about 36 minutes. Corrected.
- **Rounding.** With exactly equal remainders the backend's `decimal` may give the leftover cent to
  a different line than line order would. `apportioning` holds for every order, so both are right;
  the tests allow either there and nowhere else.

## What is proven

`ZektorVerified/Cidr.lean`: the address ranges of IP rules, for any address width (32 bits for
IPv4, 128 for IPv6).

| Theorem | Says |
|---|---|
| `normalize_idempotent` | Normalising a range again changes nothing. |
| `contains_own_address` | A range made from an address contains that address. |
| `host_bits_zero` | A stored range has no host bits set. |
| `contains_iff_same_network` | Two addresses are in the same range exactly when they normalise alike. |
| `contains_of_wider` | An address a `/24` rule allows is also allowed by the `/16` around it. |

`ZektorVerified/Billing.lean`: the arithmetic of an invoice, in whole cents, as the backend's
`BillingArithmetic` computes it in `decimal` euros (rounding half to even where it does, half up
where it does, and flooring where it does).

| Theorem | Says |
|---|---|
| `proration` | A stretch of `h ≤ H` hours costs between nothing and the whole month, and more hours never cost less. |
| `apportioning` | Splitting a rounded total across lines: they add up to it exactly, one line per share, each within one cent of its exact share, however ties between equal remainders are broken. |
| `allocate_not_within_half_a_cent` | One cent is the bound: two cents over three equal lines leave one line 2/3 of a cent short. |
| `draft_sum` | An invoice's lines add up exactly to its total. |
| `groupGross_close`, `groupGross_half_a_cent` | Rounding a group once is off by at most half a cent, and half a cent happens. |
| `credit_step` | Credit applied is the smaller of credit and total; charged plus applied is the total; the credit left is the credit less what was applied, never negative. |
| `applyVat_adds_up` | At 19 % and 0 %, gross is net plus VAT for any net of whole cents (not at every rate, and not for fractions of a cent: both shown). |
| `vatFromGross_close`, `vatFromGross_inverts_applyVat` | The VAT taken back out of a gross is within half a cent of what it contains, and is exactly the VAT `ApplyVat` added. |

`ZektorVerified/Storage.lean`: how a database's storage grows, what the part above its plan
costs, and how large the pool on its node is made. A database has two sizes: what its cluster
was asked for, and what was confirmed and is billed.

| Theorem | Says |
|---|---|
| `abovePlan_zero_iff` | Storage at or below the plan costs nothing, and above it costs something (€0.15 a GB). |
| `abovePlan_mono` | More storage never costs less, and a plan that includes more never charges more. |
| `gbOf_mono` | More MB never round to fewer whole GB. |
| `planChange_keeps_grown` | A plan change asks for the larger of the storage now and the new plan's. |
| `step_grows` | One grow, plan change or restore, whatever its outcome, shrinks neither size and keeps confirmed ≤ asked. |
| `storage_never_shrinks` | No sequence of them shrinks either size, and confirmed ≤ asked still holds. |
| `charge_never_falls` | On the same plan, no sequence of them lowers the charge for storage above it. |
| `storage_within_limit` | Operations within a limit (grows the API accepts, plans and restore sources no larger) keep storage within it. |
| `poolGb_covers` | A node's pool backs what is sold on it with a fifth on top: 1.2 · sold ≤ pool. |
| `poolGb_steps` | A pool is at least 10 GB and a multiple of 10 GB. |
| `poolGb_least` | It is the smallest pool that is both. |
| `poolGb_mono` | Selling more never asks for a smaller pool. |
| `nodeStep_backs` | One sale (room made first) or release keeps the pool backing what is sold, and never shrinks it. |
| `pool_backs_sold` | So does any sequence of them. |

`ZektorVerified/IpAcl.lean`: the IP rule document the backend publishes for the edge proxies, and
the decision the proxies make from it on each connection, with each range matched as
`Cidr.contains` matches it.

| Theorem | Says |
|---|---|
| `lookup_map` | Looking a role up in the published list finds its ranges exactly when it is listed. |
| `mem_roleKeys` | A role is listed exactly when it has rules. |
| `allowed_iff` | Given the published document, with ranges matched as `Cidr.contains` matches them, a connection as a role is allowed exactly when the rules for the whole database are none or one contains its address, and the rules for that role are none or one contains it. |
| `no_rules_allow_all` | With no rules, every connection is allowed. |

`ZektorVerified/Export.lean` exports these definitions to C. The `_spec` theorems state that each
export computes the proven definition.

| Theorem | Says |
|---|---|
| `storage_spec` | The storage exports compute `gbOf`, `abovePlanCents`, `keptMb` and `poolGb`. |
| `aclDocument_spec` | The IP rule export computes `publish` on the rules it is given. |

## How it reaches C#

Two ways, both in this repo:

1. **Native library.** `native/build.sh` compiles the Lean code to C and links it, with the parts
   of the Lean runtime it uses, into one library (`libzektor_verified.dylib`, about 11 MB, needing
   nothing else from Lean). On Linux, where Lean's static runtime can't go into a shared library,
   `libzektor_verified.so` loads Lean's `libleanshared.so`, which the script copies beside it.
   `dotnet/Zektor.Verified` calls it through P/Invoke: the code that runs is the code that was
   proven.
2. **Differential tests.** `dotnet/Zektor.Verified.Tests` runs the backend's own `CidrRange`
   against the proven functions on random addresses and prefixes (FsCheck, 20,000 cases per
   property, IPv4 and IPv6), and its `BillingArithmetic` on random prices, stretches, shares,
   credit and VAT rates (20,000 cases per function), its storage rules (`StorageGrowthService`,
   the plan change in `BuildScaledConfig`, `StoragePoolService.RequiredSizeGb`) on random sizes,
   weighted to where rounding turns, and the IP rule document `IpRestrictionService.BuildDocument`
   publishes on random sets of rules (20,000 cases each). Any disagreement fails the build, so the
   backend can stay plain C#.

   The backend's `decimal` keeps 28 or 29 significant digits, so of several lines with exactly
   equal remainders it can give the leftover cent to a different one than line order would
   (`EqualRemainders_EitherLineMayGetTheCent`). `apportioning` holds along every order, and the
   tests allow either line there and nowhere else.

Only numbers cross the boundary. The IPv6, billing, storage and IP rule functions allocate Lean
numbers, so each calling thread is registered with the Lean runtime once; the wrappers do that.

## Run

Needs [elan](https://github.com/leanprover/elan) (Lean `v4.34.1`, pinned in `lean-toolchain`) and
the .NET 9 SDK. The tests expect the backend checked out beside this repo, or
`-p:ZektorBackend=/path/to/RedisBaaS.csproj`. The backend's CI runs them on every change to it.

```sh
lake build                     # checks every proof
native/build.sh                # builds the native library
dotnet test dotnet/Zektor.Verified.Tests
```

To audit and chart a proof with the `statechart` skill (copy the package first, so `.lake/` and
the charts stay out of the checkout):

```sh
cp -R . /tmp/zv && cd /tmp/zv
~/.claude/skills/statechart/scripts/statechart ZektorVerified/Cidr.lean contains_of_wider --out /tmp/zv-charts
~/.claude/skills/statechart/scripts/statechart ZektorVerified/Billing.lean apportioning --out /tmp/zv-apportioning
```

Exit 0 means a closed proof on Lean's standard axioms only.
