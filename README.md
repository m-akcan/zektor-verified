# zektor-verified

Parts of the Zektor backend, proven correct in Lean 4 and callable from C#.

## At a glance

What is proven in Lean, what is only checked another way, and what is open, by the part of Zektor
it covers. Every proven function is also run against the backend's own C# on random inputs (20,000
cases per property), on every backend change. A process can't be called that way: its Lean model
names the backend method each step stands for.

![What is proven in Lean, and what is open](docs/proof-map.svg)

Of the processes, a billing month is proven in Lean for any number of requests, and deferred months
and dunning for any number of months. The others are model-checked with TLA+ in the backend repo,
for a few customers, months and requests. Capacity has concurrency tests on a real Postgres, and
the permission matrix is tested exhaustively (5,031 combinations).

## Results

Run on 2026-12-10 against backend 3.73.3 (commit `61ea5f3`):

| Check | Result |
|---|---|
| `lake build` (every proof) | 245 theorems, all closed; no `sorry`, no `native_decide` |
| Axioms (`#print axioms` on all 245) | Only Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`); 21 need none |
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

## What is proven about processes

`ZektorVerified/Processes/BillingMonth.lean`: one customer's month in Admin → Billing, as the
backend's TLA+ model `verification/billing-month` describes it, for any number of requests, any
amount, any starting credit and any number of invoices (TLC checks two requests, an amount of 2 and
a credit of 1). Admin requests bill or defer the month; each reads first and writes later. Mollie
answers and dunning collects or gives up in between. With the customer lock (`ICustomerLock`, a
Postgres advisory lock that Bill and Defer hold from before they read until they have saved):

| Theorem | Says |
|---|---|
| `oneLiveInvoice_invariant` | The month is never on two invoices that can still be charged. |
| `chargedOnce_invariant` | The month is paid at most once. |
| `notDeferredAndInvoiced_invariant` | A deferred month is never also invoiced. |
| `creditKept_invariant` | Credit is never created or lost: the account's credit plus what invoices used is what the customer started with. |
| `today_breaks_every_rule` | Without the lock, every rule breaks: two Bills that both check before either writes make two invoices, spend the credit twice and can be paid twice; a Bill and a Defer that both check first leave the month deferred and invoiced. |

Each step names the method it models: Bill is `MonthlyBilling.RebillCustomer` and
`ProcessCustomerBilling` (credit spent with `Billing.applyCredit`, as `ApplyCredit`), Defer is
`DeferCustomer`, Mollie's answer is `PaymentWebhookHandler.HandlePaymentWebhook`, and dunning is
`DunningService`. The model follows the code where it says more than the TLA+ model: a bill can also
be paid by credit, fail before Mollie made a payment (nothing collects it), or defer the month
itself; and the invoices a bill replaces are all failed ones, as `ReplacedInvoicesAsync` finds them.
Left out: lost and adopted payments, payments made from dunning, and several months
(`verification/billing-deferrals`); amounts other than credit; emails and PDFs.

`ZektorVerified/Processes/BillingDeferrals.lean`: one customer over any number of months, as the
backend's TLA+ model `verification/billing-deferrals` describes it in its widest configuration
(`any-order.cfg`): any finished month billed in any order, admin deferrals, lost and adopted
payments, webhooks at any time, the dunning checkout and the dunning job. TLC checks three
months, three invoices and four payments; here all three are unbounded, and each month may come to
any amount.

| Theorem | Says |
|---|---|
| `monthAccounted_invariant` | Every month with usage, once billed or deferred, is on exactly one invoice that counts; or on none, and still deferred or on a failed invoice waiting to be billed again. |
| `paidOnce_invariant` | No month is paid twice: by two payments, or by a payment and by credit. |
| `creditKept_invariant` | Credit is never created or lost: the account plus what the invoices hold (except failed ones a newer invoice replaced) is what the customer started with. |
| `deferralBillable_invariant` | A deferral still open when a later month is billed can be billed by itself: Bill's guard holds, so it adopts, refuses, defers or invoices (`canBill_step`). |
| `noWrongRefusal_invariant` | Bill never refuses with "bill X first" for a month X that is billed. |
| `paidNotDeleted_invariant` | Dunning never deletes the databases of a customer who paid the dunning invoice, here or at Mollie. |
| `unbilledAutoWithinCap_invariant` | Automatic deferrals that no invoice has taken never exceed the cap. |
| `deferralCapAtDeferral_invariant` | The cap as the code keeps it: no step defers a month automatically while two deferrals (`MaxDeferredMonths`) are open. |
| `deferralCap_breaks` | Intended, by the owner's decision of 2026-12-10: the count of open deferrals can go one cycle over the cap. Bill defers M1, invoices M2 with it, then defers M3 and M4, each within the cap. M2's invoice then fails and nothing collects it, so M1 opens again: three open, with a cap of two, until the next bill, which defers nothing and takes them all. |
| `monthAccountedAsWorded_breaks` | `MonthAccounted` as first worded breaks in one step, by design: a refused payment leaves the month on a failed invoice nothing collects, waiting to be billed again. |
| `deferralAgeAsWorded_breaks` | `DeferralAgeAsWorded` breaks, by design: billing is an admin's click, so a small deferred month with no later usage stays open while months pass. |

Each step names the method it models (`MonthlyBilling.ProcessCustomerBilling` and `DeferCustomer`,
`PaymentWebhookHandler.HandlePaymentWebhook`, `BillingPayments.CreateOutstandingPayment`,
`DunningService`). Where the TLA+ model and the code differ, the code wins. "Bill X first"
(`PlanChargeAsync`) refuses for any month with usage, not deferred, between the first deferral the
bill takes and the month billed. The TLA+ model checked only the months after the last one until
m-akcan/HetznerPaaS#443.
Left out, as in the TLA+ model: a payment Mollie is still collecting when a case is due, refunds
and chargebacks, card checks, and when money was received.

The first four rest on one invariant (`MInv` in `BillingDeferralsMoney.lean`). Its core: of two
invoices that hold a common month, the older one is failed, collected by no case, holds no credit,
and every payment for it failed. A bill keeps this because the invoice it creates holds no month
of an invoice that counts, and every failed invoice it overlaps is one it replaces or one already
replaced.

`ZektorVerified/Processes/DatabaseLifecycle.lean`: one database's status, as the backend's TLA+
model `verification/database-lifecycle` draws it from every place the code writes it: orders,
provisioning, plan changes, restores over it, upgrades, platform moves, dunning's stop, start and
deletion, the customer's deletion and the teardown jobs. TLC checks its 35 states; here any number
of queued teardowns. Where the TLA+ model and the code differ, the code wins: a deletion reads the
row and then writes Deleting (the TLA+ model makes it one step), and the customer may delete a
database that is already being deleted. A restore starts from any status but Maintenance, and the
teardown refuses a database not being deleted.

| Theorem | Says |
|---|---|
| `deletedNeverLive_invariant` | In the code as it is, a deleted database is never live again: once `DeletedAt` is set it shows Deleted, or at worst Deleting. |
| `deletedIsFinal_invariant` | A deleted database stays Deleted (the TLA+ rule `DeletedIsFinal`), once a deletion writes Deleting only over the status it read. The code lacks that check. |
| `deletingHasATeardown_invariant` | With that check, a database being deleted always has a teardown on its way. |
| `maintenanceHasAJob_invariant` | With or without it, a database in Maintenance has the upgrade or the move running that put it there and ends it. |
| `deletedIsFinal_breaks` | The code breaks `DeletedIsFinal` in seven steps: a second delete of a database being deleted reads Deleting, the first teardown writes Deleted, and the second request writes Deleting over it. |
| `deletingHasATeardown_breaks` | The database is then left Deleting for good: the second request's teardown sees `DeletedAt` set and writes nothing. |
| `deletedIsFinal_breaks_withoutProvisionCheck` | Without provisioning's check (bug 10), provisioning writes Active over Deleted. |
| `deletedIsFinal_breaks_withoutTeardownGuard` | Without the teardown's guard, a second teardown that fails writes Error over Deleted. |
| `stoppedRestoredWithoutPaying` | A database stopped by dunning becomes Active through a restore over it, without a payment: no request refuses a restore of a stopped database. |

Each step names the method it models (`InstanceProvisioner`, `JobStatus.TrySetAsync` and
`TryMarkDeletedAsync`, `CnpgRestore.PerformCnpgRestoreAsync`, `MajorUpgradeService`,
`MinorUpgradeService`, the four move services, `DunningService`, `InstanceDeletion`). Left out, as
in the TLA+ model: branches and high availability, storage growth, Valkey's statuses, and who may
call what. Each kind of job runs once at a time, one deletion request is between its read and
its write at a time, and a teardown is one step (in the code it works for minutes between its
read and its write).

`ZektorVerified/Processes/TrialLifecycle.lean`: a free trial, as the backend's TLA+ model
`verification/trial-lifecycle` describes it: start, keep free, claim, the copy job, admin retries
and the reaper. TLC checks at most two claims, two copy jobs and two customers. Here the trial
claimed has any number of claim requests, customers, copy jobs, retries and reaper runs; other
trials appear only through keep-free. With the claim's save conditional on "claimed by" and
`ClaimUntil` (the fix of #323):

| Theorem | Says |
|---|---|
| `billedOnlyWithCard_invariant` | Billing starts only at a claim, for a customer with a card or credit. |
| `oneClaimInstance_invariant` | However many requests claim at once, the trial is claimed into one instance (a failed one aside). |
| `dataMovedOnce_invariant` | The trial's data is restored at most once, into one instance. |
| `dataToClaimer_invariant` | Every restore is into the instance of whoever the trial is claimed by. |
| `noRestoreOverData_invariant` | A copy job never restores into an instance the data already reached. |
| `claimedNotLost_invariant` | A customer billed for a claim whose trial was dropped got the data, or was told it was deleted. |
| `oneFreeTrial_invariant` | No customer keeps two trials free. |
| `billedOnlyAfterFreeEndsAsWorded_breaks` | By design: a customer who keeps a trial free, adds a card and claims it in the free week is billed from the claim. |
| `oneClaimInstance_breaks_withoutClaimCheck` | Without the conditional save (bug 1), two requests of one customer both create an instance, in seven steps. |

All seven rest on one invariant (`Inv`). Its core:
- A request with no token changed since it read the trial saw it unclaimed.
- An instance that didn't fail is the one the claim records.
- A copy job holding the trial's gate copies for the claim as it stands.
- A dropped trial's claimer was told, or the data arrived, or nobody can claim it any more.

Each step names the method it models (`TrialClaims`, `TrialCopy`, `TrialReaper`, `KeptTrials`,
`InstanceService.CreateInstance`). The model follows the code where it says more than the TLA+
model: `CreateInstance` can throw for any reason, not only for want of a card, and the claim is
then undone. Left out:
- `CleanedUp`, which is a liveness property.
- The 30-minute wait at a trial's gate.
- The caps on live and kept-free trials.
- Reminders.
- The save of the instance id after `CreateInstance` (one step here).
- A process that dies mid-claim.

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
