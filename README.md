# zektor-verified

Parts of the Zektor backend, proven correct in Lean 4 and callable from C#.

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

`ZektorVerified/Export.lean` exports these definitions to C. The `_spec` theorems state that each
export computes the proven definition.

## How it reaches C#

Two ways, both in this repo:

1. **Native library.** `native/build.sh` compiles the Lean code to C and links it, with the parts
   of the Lean runtime it uses, into one library (`libzektor_verified.dylib` / `.so`, about 11 MB,
   needing nothing else from Lean). `dotnet/Zektor.Verified` calls it through P/Invoke: the code
   that runs is the code that was proven.
2. **Differential tests.** `dotnet/Zektor.Verified.Tests` runs the backend's own `CidrRange`
   against the proven functions on random addresses and prefixes (FsCheck, 20,000 cases per
   property, IPv4 and IPv6). Any disagreement fails the build, so the backend can stay plain C#.

Only numbers cross the boundary. The IPv6 functions allocate Lean numbers, so each calling thread
is registered with the Lean runtime once; the wrapper does that.

## Run

Needs [elan](https://github.com/leanprover/elan) (Lean `v4.34.1`, pinned in `lean-toolchain`) and
the .NET 9 SDK. The tests expect the backend checked out beside this repo, or
`-p:ZektorBackend=/path/to/RedisBaaS.csproj`.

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
```

Exit 0 means a closed proof on Lean's standard axioms only.
