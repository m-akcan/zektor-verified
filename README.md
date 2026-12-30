# zektor-verified

Parts of the Zektor backend, proven correct in Lean 4 and callable from C#.

## At a glance

What is proven in Lean, what is only checked another way, and what is open, by the part of Zektor
it covers. The proven billing, storage and IP functions are also run against the backend's own C# on
random inputs (20,000 cases per property), on every backend change. A process can't be called that
way: its Lean model names the backend method each step stands for.

![What is proven in Lean, and what is open](docs/proof-map.svg)

Every process the backend model-checks with TLA+ (a billing month, deferred months and dunning,
a database's lifecycle, free trials, the major upgrade, HA databases) is also proven in Lean, for
any number of requests, months, restarts or databases where TLC checks a few. Storage and
server moves, and the annual prepaid balance over its life, are modelled here from the code, for their safety; the backend's TLA+ models of
them (`verification/storage-move/`, `verification/server-move/`) take the "eventually" side. Capacity has
concurrency tests on a real Postgres, and the permission matrix is tested exhaustively (5,031
combinations).

## Results

Run on 2026-12-30 against backend 3.81.9 (commit `fa9e91f`, #588):

| Check | Result |
|---|---|
| `lake build` (every proof) | 501 theorems, all closed; no `sorry`, no `native_decide` |
| Axioms (`#print axioms` on all 501) | Only Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`); 57 need none |
| Differential tests against the backend's C# | 40 of 40 pass; random inputs, 20,000 cases per property |
| CI | `lake build` on every push here; the differential tests on every backend change |

What the proofs turned up in the backend and was fixed early on (the process findings are under
Findings below):

- **IP rules.** The edge proxy read an IPv4-mapped IPv6 range (`::ffff:0:0/96`) as covering every
  IPv4 client, while the backend's own range check said it covered none, so the lockout warning
  and the edge disagreed. The backend refuses such ranges since 3.47.0.
- **Billing.** A code comment said a database used for under about 43 minutes is free; with VAT
  the bound is about 36 minutes. Corrected.
- **Deletes.** A second delete of a database being deleted could write Deleting over a finished
  teardown, leaving the database Deleting for good (`deletedIsFinal_breaks_before444`). Since
  3.73.4 the delete's `UPDATE` refuses a deleted row.
- **Restores.** A restore over a database stopped for an unpaid invoice started it again without a
  payment (`stoppedRestoredWithoutPaying_before444`). Since 3.73.4 the request refuses it.
- **Rounding.** With exactly equal remainders the backend's `decimal` may give the leftover cent to
  a different line than line order would. `apportioning` holds for every order, so both are right;
  the tests allow either there and nowhere else.

## Findings

Every possible bug the process models turned up. "Bad timing" means two things must land within a
short window, such as a restart or a deletion in the middle of a move; "admin mistake" means an
admin must do something the page offers but shouldn't be done then.

| # | Finding | How it happens | Status |
|---|---|---|---|
| 1 | Server move: a restart or deploy after the original is hibernated leaves the database in maintenance; the re-run is refused and the push asks for a hand (`cutOff_leavesDown`). | A restart or deploy during a move | By design |
| 2 | Server move: a restart between recording the target and deleting the original made the re-run refuse, the action end Failed though the database had moved, and the original stay hibernated on the source (`originalKept_afterRestart_before446`). | Bad timing | Fixed in 3.73.5 (#446) |
| 3 | Server move: a restart mid-move and then a deletion left the copy, the target's reservation or both behind for good, with no push (`orphanCopy_afterDeletion_before446`, `reservationKept_afterDeletion_before446`). The same leftover by another path is row 15. | Bad timing | Fixed in 3.73.5 (#446) |
| 4 | Server move: when `SetRoute` landed and `SetEndpointRoutes` failed, the put-back deleted the copy that had taken writes (`servedCopyDeleted_before446`). | Bad timing | Fixed in 3.73.5 (#446) |
| 5 | Storage move, plain into encrypted: CNPG fails back to the old instance between S8 and S9; the only copy is plaintext while the record says encrypted, and the move is stuck (`stuckOnPlain_recordedEnc`). | Bad timing | Open |
| 6 | Storage move: Recover on a move refused at its plan writes Active over another change's maintenance, such as a minor upgrade's (`maintenanceHeld_breaks_byRecovery`). | Admin mistake | Open |
| 7 | Server move: when a step after the record fails, the "Move half-finished" push tells the admin to give the source its share back, which the record already did, so following it frees the share twice. Not modelled (hand fixes are left out). | A database error, then an admin following the push | Open |
| 8 | Server move: the put-back reads the database alive, a deletion lands, and the put-back routes the deleted database to the source (`routeToDeleted`). | Bad timing; the route points at nothing | Open |
| 9 | Server move: when deleting the original fails after the move, the original stays hibernated on the source until someone deletes it ("Move left the old copy"). Not modelled beyond the push. | A failed delete | Open |
| 10 | Storage move: a move that starts between a minor upgrade's checks and its hold ends the upgrade's maintenance (`maintenanceHeld_breaks_atStart`). | Bad timing; the two are a few database reads apart | Open |
| 11 | Storage move: a rollback's best-effort steps can leave the cluster's storage class or the old volume's reclaim policy behind; the next plan's check 5 then refuses. Not modelled. | A failed rollback step | Open |
| 12 | Storage move: a failure after the switchover is not rolled back; the database stays on the new storage under maintenance until an admin rolls forward (`failedAfterSwitchover_staysOnNew`). | Any failure after the switchover | By design |
| 13a | Lifecycle: dunning loads a database, the customer deletes it and the teardown finishes, then dunning's save writes Deleting over Deleted, for good (`deletedIsFinal_breaks_byDunning`). | Bad timing | Open |
| 13b | Lifecycle: a restore requested while Active, whose job runs after dunning stopped the database, makes it Active without a payment (`stoppedRestoredWithoutPaying_queued`). | Bad timing | Open |
| 13c | Lifecycle: a customer's delete writes Deleting over Maintenance while an upgrade or a move holds it. | Bad timing | Open |
| 13d | Lifecycle: dunning queues its teardowns before its save, so a teardown that starts first finds the database not being deleted and refuses it. Not modelled (one step here). | Bad timing | Open |
| 14 | Server move: the check accepted an encrypted database while the target's encryption was ready; it stopped being ready and the copy landed on the plain dataset (`encLost_before439`). | Bad timing | Fixed in #439 |
| 15 | Server move, found against 3.73.5: a deletion completes while the run writes the route, then the route writes fail. The catch read the status loaded before the deletion, so the push was "Move half-finished", whose hand fix finishes the move: the copy stayed, booked and routed to, for a deleted database (`halfFinished_afterDeletion_before448`). 3.73.4 took the copy and the reservation away here (`deletedDuringRoute_cleared_before446`); 3.73.6 reads the status again and puts it back (`routeFails_deleted_putsBack`). | Bad timing | Fixed in 3.73.6 (#448) |
| 16 | Prepay: a month draws on the prepaid balance and its remainder fails; a refund takes that month's bonus back; the month is billed again with the bonus anew; the next refund took it back a second time (`bonusTakenOnce_breaks_beforeFix`). | A failed month billed again after a refund, then another prepayment refunded | Fixed in #592 |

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
| `prepayWhole_close` | What pays a month in full from the annual prepaid balance is ten twelfths of it, within half a cent. |
| `prepay_step` | A month drawn on the prepaid balance adds up: what the balance gives, the bonus and what is charged are the month. No more is taken than the balance and its VAT hold, a balance that is used up has given all its VAT, and one that covers the month leaves nothing to charge. |
| `prepay_bonus` | The bonus is a fifth of what the balance gives, within three fifths of a cent. |
| `prepay_year` | Ten months paid ahead pay twelve equal ones, within six cents of rounding over the year. |
| `applyVat_adds_up` | At 19 % and 0 %, gross is net plus VAT for any net of whole cents (not at every rate, and not for fractions of a cent: both shown). |
| `vatFromGross_close`, `vatFromGross_inverts_applyVat` | The VAT taken back out of a gross is within half a cent of what it contains, and is exactly the VAT `ApplyVat` added. |

`ZektorVerified/Storage.lean`: how a database's storage grows, what the part above its plan
costs, for a whole month or part of one (`BillingPricing.StorageLines`: €0.15 a GB a month,
per copy, prorated by the hour and rounded as a group with the plan's arithmetic), and how
large the pool on its node is made. A database has two sizes: what its cluster was asked for,
and what was confirmed and is billed.

| Theorem | Says |
|---|---|
| `abovePlan_zero_iff` | Storage at or below the plan costs nothing, and above it costs something (€0.15 a GB). |
| `abovePlan_mono` | More storage never costs less, and a plan that includes more never charges more. |
| `gbOf_mono` | More MB never round to fewer whole GB. |
| `storageProration` | Storage above the plan for part of a month is prorated like a plan (`proration`): between nothing and the whole month, and more hours never cost less. |
| `storageStretch_full` | The whole period costs the month: €0.15 a GB above the plan for each copy, before VAT. |
| `storageStretch_mono_gb` | For the same hours, more GB, or a plan that includes fewer, never cost less. |
| `storageStretch_atPlan` | Storage at or below the plan costs nothing, for any stretch. |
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
| `billPrepay_spec` | The prepay exports compute `applyPrepay`. |
| `storage_spec` | The storage exports compute `gbOf`, `abovePlanCents`, `keptMb` and `poolGb`. |
| `aclDocument_spec` | The IP rule export computes `publish` on the rules it is given. |

## What is proven about processes

`ZektorVerified/Processes/BillingMonth.lean`: one customer's month in Admin → Billing, as the
backend's TLA+ model `verification/billing-month` describes it, for any number of requests, any
amount, any starting credit and prepaid balance, and any number of invoices (TLC checks two requests,
an amount of 2, a credit of 1 and a prepaid balance of 1). Admin requests bill or defer the month; each reads first and writes later. Mollie
answers and dunning collects or gives up in between. With the customer lock (`ICustomerLock`, a
Postgres advisory lock that Bill and Defer hold from before they read until they have saved):

| Theorem | Says |
|---|---|
| `oneLiveInvoice_invariant` | The month is never on two invoices that can still be charged. |
| `chargedOnce_invariant` | The month is paid at most once. |
| `notDeferredAndInvoiced_invariant` | A deferred month is never also invoiced. |
| `creditKept_invariant` | Credit is never created or lost: the account's credit plus what invoices used is what the customer started with. |
| `prepaidKept_invariant` | The same for the annual prepaid balance: what is left plus what invoices took is what the customer started with, also when a failed month is billed again. |
| `today_breaks_every_rule` | Without the lock, every rule breaks: two Bills that both check before either writes make two invoices, spend the credit and the prepaid balance twice and can be paid twice; a Bill and a Defer that both check first leave the month deferred and invoiced. |

Each step names the method it models: Bill is `MonthlyBilling.RebillCustomer` and
`ProcessCustomerBilling` (credit spent with `Billing.applyCredit`, as `ApplyCredit`, then the prepaid
balance with `Billing.applyPrepay`, as `ApplyPrepay`), Defer is
`DeferCustomer`, Mollie's answer is `PaymentWebhookHandler.HandlePaymentWebhook`, and dunning is
`DunningService`. The model follows the code where it says more than the TLA+ model: a bill can also
be paid by credit, fail before Mollie made a payment (nothing collects it), or defer the month
itself; and the invoices a bill replaces are all failed ones, as `ReplacedInvoicesAsync` finds them.
Left out: lost and adopted payments, payments made from dunning, and several months
(`verification/billing-deferrals`); amounts other than credit and prepay; emails and PDFs.

`ZektorVerified/Processes/PrepayBalance.lean`: the annual prepaid balance over its life
(`PrepayService`, `InvoicePlanner.PrepaidPoolAsync`), read from the code: prepayments collected, months
that draw on it, months that fail and are billed again, and refunds. The backend stores no balance but
adds it up from the invoices, and so does the model. For any number of each and any amounts:

| Theorem | Says |
|---|---|
| `neverOverdrawn_invariant` | Neither the balance nor the VAT inside it falls below zero. |
| `vatStatedOnce_invariant` | When the balance is used up or paid back, the months and refunds have deducted exactly the VAT the prepayments charged. |
| `refund_closes` | A refund leaves nothing, so a second one is refused. |
| `refundsWithinPaid_invariant` | All refunds, with what months still hold, never exceed what the customer prepaid. |
| `bonusTakenOnce` | Since #592, a refund takes back only bonus that months have and no refund took before, also when a failed month from before a refund was billed again. |
| `refund_same` | The fix changes no other refund. |
| `bonusTakenOnce_breaks_beforeFix` | Before #592: €98 paid back of €100, €4 kept for a month whose bonus is €2. With the fix the refund pays €100. |

Every step runs under the customer lock, so it is one step here. Left out: the refusal to bill once
the customer's VAT rate has changed, how Mollie pays a refund out over several payments, the reminder,
and credit (`BillingMonth` above has both together, for one month).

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
Left out, as in the TLA+ model: the annual prepaid balance (`BillingMonth` and `PrepayBalance` above),
a payment Mollie is still collecting when a case is due, refunds and chargebacks, card checks, and when money was received.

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
database that is already being deleted. A restore is a request and then a job: the request
refuses Maintenance and, since backend #444, a Stopped database; the job refuses only a database
being deleted, and writes Restoring over the status it loaded. The teardown refuses a database not
being deleted.

| Theorem | Says |
|---|---|
| `deletedNeverLive_invariant` | In the code as it is, a deleted database is never live again: once `DeletedAt` is set it shows Deleted, or at worst Deleting. |
| `deletedIsFinal_invariant` | A deleted database stays Deleted (the TLA+ rule `DeletedIsFinal`) once no deletion writes over a finished teardown: the customer's since #444, and dunning's too (`fixed`). |
| `deletingHasATeardown_invariant` | With both writes checked, a database being deleted always has a teardown on its way. |
| `code_eq` | The code differs from `fixed` only in dunning's save, so the two rules above hold in the code for every run in which dunning deletes nothing. |
| `maintenanceHasAJob_invariant` | Whatever the guards, a database in Maintenance has the upgrade or the move running that put it there and ends it. |
| `restoreRequest_refusesStopped` | In the code, no restore is requested over a Stopped database. |
| `deletedIsFinal_breaks_byDunning` | The code still breaks `DeletedIsFinal` in seven steps: dunning loads the database, the customer deletes it and the teardown writes Deleted, and dunning's save writes Deleting over it. |
| `deletingHasATeardown_breaks_byDunning` | The database is then left Deleting for good: dunning's teardown sees `DeletedAt` set and writes nothing. |
| `stoppedRestoredWithoutPaying_queued` | A restore requested while Active, whose job runs after dunning stopped the database, makes it Active without a payment. |
| `deletedIsFinal_breaks_before444` | Before #444: a second delete of a database being deleted reads Deleting, the first teardown writes Deleted, and the second request writes Deleting over it. Seven steps. |
| `deletingHasATeardown_breaks_before444` | Before #444, the database was then left Deleting for good. |
| `stoppedRestoredWithoutPaying_before444` | Before #444, a restore requested over a Stopped database made it Active without a payment. |
| `deletedIsFinal_breaks_withoutProvisionCheck` | Without provisioning's check (bug 10), provisioning writes Active over Deleted. |
| `deletedIsFinal_breaks_withoutTeardownGuard` | Without the teardown's guard, a second teardown that fails writes Error over Deleted. |

Each step names the method it models (`InstanceProvisioner`, `JobStatus.TrySetAsync` and
`TryMarkDeletedAsync`, `RestoreRequests`, `CnpgRestore.PerformCnpgRestoreAsync`,
`MajorUpgradeService`, `MinorUpgradeService`, the four move services, `DunningService`,
`InstanceDeletion`). Left out, as in the TLA+ model: high availability, storage
growth, Valkey's statuses, and who may call what. Each kind of job runs once at a time, at most one
customer's deletion and one dunning's are between their read and their write at a time, and a
teardown is one step (in the code it works for minutes between its read and its write). Dunning
queues its teardowns before it saves; here the save and the queueing are one step.

`ZektorVerified/Processes/CopyCleaning.lean`: a branch, a restore into a new database and a restore over
a branch, when the database they come from holds logins and sessions that no copy may keep. The backend
cleans such a copy and sets its route again before it shows Active. The model runs next to everything
`DatabaseLifecycle` does to a database, for any number of restores, each step by step, each of which can
fail, or die and run again from its start. The two rules are the TLA+ model's
(`verification/database-lifecycle`), which has one restore at a time:

| Theorem | Says |
|---|---|
| `activeIsCleaned_invariant` | With one restore over a copy at a time, no copy is Active while it holds its source's logins or sessions. |
| `activeIsReachable_invariant` | With one restore at a time, an active copy has the route that a restore took away, also if that restore failed or died. |
| `deletedNeverLive_invariant` | A deleted copy is never live again, however many restores run. |
| `activeIsCleaned_breaks_byTwoRestores`, `activeIsReachable_breaks_byTwoRestores` | Both rules need one restore at a time: with two at once, the first can write Active while the second recovers its backup. |
| `activeIsCleaned_breaks_withoutCleaning`, `activeIsReachable_breaks_withoutRoute` | Without the cleaning, or without setting the route again, the rules break. |

Left out: the route a plan change sets (refused beside a restore since 3.79.7), and who may call what.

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

`ZektorVerified/Processes/MajorUpgrade.lean`: one single-copy database moved from PostgreSQL
16/17 to 18 in place, as the backend's TLA+ model `verification/major-upgrade` describes it. It
covers what Zektor has on record and what the cluster really has, the job step by step, CNPG's
`pg_upgrade`, the nightly backup, other changes, the daily delete of the old archive, a restore
from before the upgrade, and the admin. TLC checks at most two requests and one backend restart.
Here there are any number of requests, and the backend may restart (Hangfire runs the job again)
any number of times, at any step. With the index on running and stuck rows
(`ux_instance_upgrade_open`):

| Theorem | Says |
|---|---|
| `oldKeptUntilVerified_invariant` | The archive from before the upgrade is deleted only once the new archive holds a backup of 18. |
| `primaryOrWindow_invariant` | Without a primary serving, the database is in maintenance: the upgrade's window, or a stuck upgrade that was announced. |
| `failedLeavesOld_invariant` | An upgrade reported as rolled back left 16/17 running on its own data, and on record. |
| `archivesDontMix_invariant` | A primary writes into its own version's archive; every backup is recorded where it went, and that archive holds its version. |
| `oneAtATime_invariant` | At most one job acts on the database, however many requests and restarts. |
| `recordMatchesCluster_invariant` | Outside maintenance, the image and archive on record are the cluster's. |
| `restoreReadsKeptArchive_invariant` | A restore of a backup from before the upgrade never reads an archive being deleted or gone. |
| `stuckHeld_invariant` | A stuck upgrade leaves the database in maintenance. |
| `oneAtATime_breaks_withoutIndex` | Without the index, two requests both save a running row and both jobs head for their backup, in six steps. |

All eight rest on one invariant (`Inv`):
- At most one row is running or stuck.
- A running row's job is at a step whose situation (`Sit`) matches the record and the cluster.
  For example, at its start after a restart it has 16/17 on record and running, 18 in the
  manifest, or (rolling back) 18 failed or 16/17 deployed.
- ACTIVE means a primary, the record matching the cluster, and no open row.
- The delete's mark is set exactly while it runs or once it is done.

Each step names the method it models (`MajorUpgradeService.StartAsync`, `RunAsync`, `ApplyAsync`,
`RollBackAsync`, `ResolveStuckAsync`, `DeleteExpiredArchivesAsync`). The model follows the code
where it says more than the TLA+ model:
- An admin can resolve a stuck upgrade while its job is still reporting; the code doesn't wait.
- Reporting after the final save is best effort, so `FinishThenThrows` and
  `RollbackDoneThenThrows` are the same steps as `finishBackupFails` and `rollbackDone`.

Left out:
- High availability, the trial pool, PostGIS and image families, which `PlanAsync` refuses.
- Our own database failing twice in a row.
- An admin who reads the cluster wrong (the resolve assumes they see a primary).
- WAL purge.
- Extension updates.
- Timing.

`ZektorVerified/Processes/HaSwitchover.lean`: HA databases (three copies, one on each node of the
HA cluster) beside ordinary ones, from the order to the deletion, with HA nodes failing one at a
time, as the backend's TLA+ model `verification/ha-switchover` describes it. It keeps what Zektor
has on record (status, `CapacityHeld`, pool, `ServerId`, what each pool can sell, the proxy route)
apart from what runs (pods, the primary, which nodes are up). TLC checks two databases. Here there
are any number, each HA or not, with any capacities:

| Theorem | Says |
|---|---|
| `capacityExact_invariant` | What each pool can still sell is what it has less one share per database holding one: nothing booked twice, nothing given back twice. |
| `separateNodes_invariant` | HA copies run only on HA nodes, ordinary databases only on the ordinary node. |
| `routeIsCopies_invariant` | An active database's route lists every copy's node, and `ServerId` is always a copy's node, also after a switchover. |
| `writesReachPrimary_invariant` | Writes never wait longer than CNPG takes to promote a copy (`k` ticks, assumed, as in the TLA+ model). |
| `cleanupPending_invariant` | A deleted database that still has pods or capacity always has a job coming that removes them (a safety version of the liveness rule `DeletedEventuallyClean`). |
| `notFreedWhileRunning_breaks` | For a while, pods run on capacity already given back: a deploy lands after the deletion job, in six steps. The provisioning then queues a teardown. |
| `deletedStaysDeleted_breaks` | In the same run a `DELETED` database has pods, until that teardown. |

The two that break do so in the TLA+ model too, with the code's settings (`status-fixed.cfg`); both
are by design, and the queued teardown ends them. All five that hold rest on one invariant
(`Inv`): per database (`DbOk`), its pool is the one it was ordered for, its pods and `ServerId`
are on that pool's nodes, its primary runs on a node that is up, and an active database is routed
to every copy; across them, the capacity count; and at most one node is down.

Each step names the method it models (`InstanceService.CreateInstance`, `ProvisionInstanceAsync`,
`PlaceAndBookAsync`, `GiveBackCapacityAsync`, `LeaveToOthersAsync`, `JobStatus`,
`ProxyService.SetRoute`, `InstanceDeletion`, `HaMonitorService.CheckAsync`). The model follows the
code where it has moved on from the TLA+ model:
- Placement and booking are one save that books only while every node has room
  (`AppDbContext.MustFit`); the TLA+ model books later from a read.
- With no room, `ERROR` is written only over `CREATING`; a database deleted meanwhile gets a
  teardown queued. The TLA+ model writes `ERROR` whatever the status.
- A job that finds the database deleted when it starts does nothing.
- The deletion job frees the capacity in its own save, only if `CapacityHeld` is still set.

Left out:
- Liveness (`DeletedEventuallyClean`); `cleanupPending_invariant` is its safety half.
- More than one node down at once, and the ordinary node failing.
- Placement across several clusters or servers (one HA cluster, one ordinary node here).
- How long anything takes, beyond CNPG's promise.
- A placement that loses a race and places again (up to five times in the code); here placement
  and booking are one step.
- More than one deletion job at a time: a delete is taken only while none runs, and a queued
  teardown only after it. The code also takes a second delete of a database being deleted
  (`DatabaseLifecycle` above), so two teardowns racing on `CapacityHeld` are not covered.
- The window between `JobStatus.StillAsync` and `SetRoute` (a delete there leaves a route to a
  `DELETED` database until the queued teardown clears it): `routes` is one step.
- The gaps inside a failed start (teardown, capacity release, the `ERROR` write): one step here.

`ZektorVerified/Processes/StorageMove.lean`: an admin's storage move (`StorageMoveService`,
`Services/StorageMove/*`): a database moved inside its own CNPG cluster onto the class its node
gives new volumes, from the node's disk onto its ZFS pool or from the pool's plain dataset into its
encrypted one. It is read from the code and `docs/ops/storage-pool-move.md`; the backend's TLA+
model `verification/storage-move/` takes the liveness this one leaves out. It keeps the record (status, the class `PoolClasses.Recorded`
reads, the plan row, the actions) apart from the cluster (its storage class, the old and the new
instance with their classes, the old volume and its reclaim policy, the primary, whether a
switchover settled, the node's encryption). Steps S1–S13, the reconcile, the rollback and the
recovery are one step each per method; every step that can fail can fail with or without its
effect, a restart can cut any run off, and CNPG can fail over while both instances run. For any
number of moves, recoveries, failures and restarts:

| Theorem | Says |
|---|---|
| `oneMove_invariant` | A move's run and a recovery's never act on the database at once. |
| `oneHot_invariant` | Two racing requests can both leave a Running move action, but at most one Running action has progress, is a recovery's or is being carried out: the plan refuses while another move action runs. |
| `primaryAlive_invariant` | The primary always has its data: the new instance, ready, or the old one on its bound volume. |
| `oldKeptUntilVerified_invariant` | The old volume is released only while the new instance is the primary, and deleted only after S11's checks passed with it as the settled, single primary. |
| `encKept_invariant` | Once on record as encrypted, the record, the cluster's class and any new instance stay on the encrypted dataset (the plan refuses a move off it; S8 writes the plan row's class; a rollback goes only back to where it came from). |
| `encData_invariant` | While the standing instance (the only one, or the one a finished move leaves) is on the encrypted dataset, the primary and the record are there too. |
| `encData_step` | Every step keeps the standing instance on the encrypted dataset once it is there: only a finished move replaces it, with the instance S11 checked is on the class on record. |
| `encStart_staysEnc` | A database that starts on the encrypted dataset has its primary and its record there in every reachable state. |
| `failedLeavesOld_invariant` | A rollback past its scale-down has one instance, the old one, the primary, on its bound volume, on the class on record, which is the class the move came from. |
| `recordMatches_invariant` | A finishing move has passed S11's checks and the class on record is the class moved to. |
| `done_leavesOneInstance` | A finished move leaves one settled instance, the primary, on its bound volume, on the class on record. |
| `rollback_endsServing_fixed` | With the fix below, a rollback ends on the old storage and writes Active, unless another change holds maintenance. |
| `maintenanceHeld_fixed` | With the fix, a move never ends maintenance another change holds. |
| `rollback_endsActive_code` | The code's finish and rollback write Active over any maintenance. |
| `maintenanceHeld_breaks_byRecovery` | A move refused at its plan, then a minor upgrade's maintenance: the admin page offers Recover, the recovery rolls back (one instance, the class written) under the upgrade and writes Active over its maintenance. Twelve steps; needs an admin to press Recover. |
| `maintenanceHeld_breaks_atStart` | The same from a move that starts between an upgrade's checks and its hold. Eleven steps; in the code those are a few database reads apart. |
| `stuckOnPlain_recordedEnc` | Plain into encrypted: after S8 records encrypted, CNPG fails back to the old instance; S9's "one instance" lets the operator remove the new one, S9 throws, and the reconcile can go neither way. The only copy is plaintext, on record as encrypted, stuck. Thirteen steps; timing only. |
| `failedAfterSwitchover_staysOnNew` | A failure after the switchover is not rolled back: the database stays on the new storage under maintenance, with the old class on record, until an admin recovers (rolls forward). By design. |

So the rules hold as far as the code supports them:
- at most one move at a time: holds;
- some copy always holds the data, and nothing is deleted before the new copy is the verified
  primary: holds;
- encrypted stays encrypted: holds, for the data (`encData_*`, `encStart_staysEnc`) and for the
  record and the cluster's class (`encKept_invariant`). A move into the encrypted dataset can
  still get stuck with its only copy on the plain dataset while the record says encrypted
  (`stuckOnPlain_recordedEnc`): a record that is wrong, not data that left the encrypted dataset;
- a failed move leaves the database on its old storage, serving, on record as such: holds for a
  rollback that gets past its scale-down (`failedLeavesOld_invariant`), except that the code's
  Active can be another change's maintenance ended (`maintenanceHeld_breaks_*`). The other failed
  ends are not serving: a rollback whose scale-down fails, a reconcile that finds neither way, and
  a failure after the switchover (by design, `failedAfterSwitchover_staysOnNew`) all end failed,
  under maintenance, for an admin to recover;
- the record matches the cluster once the move ends: holds for a finished move and a rollback
  (class and status). At the stuck ends it does not: after the switchover the record keeps the
  old class (`failedAfterSwitchover_staysOnNew`), and after a failback it says encrypted over a
  plain copy (`stuckOnPlain_recordedEnc`). The cluster's own storage class a failed rollback step
  leaves behind is best effort and left out (the next plan's check 5 refuses it).

The fix the model proves (`Guards.fixed`): the finish and the rollback write Active only over the
maintenance the move itself started, so neither a race at the start nor a recovery ends another
change's.

Left out:
- Liveness: that a move ends and a removed copy is gone (the backend's TLA+ model).
- The Hangfire locks are taken as given: one move run and one recovery run at a time
  (`DisableConcurrentExecution` per method, for every database; a job that waits over two hours
  for it fails and is retried).
- A copy lost outright (a pod or volume that never comes back): only a failover while both run.
- The plan's checks other than 1, 2, 5 and 6: here any plan may be refused.
- Server rescales and server moves: the plan and they refuse each other through Running actions.
- A deletion during a move, and more than one database.
- What the manual removal of a released volume does beyond clearing it.
- The rollback's best-effort steps leaving the cluster's class or the volume's policy behind.
- How long anything takes (S9's 600 s wait for the rejoin, the stale-action cut-off).

`ZektorVerified/Processes/ServerMove.lean`: an admin's server move (`ServerMoveService`): a
database moved to another server, which is a separate k3s cluster, so the copy is recovered on the
target from the database's own archive after the original was stopped, its last WAL archived and
it hibernated. It keeps the record (status, the server on record, `CapacityHeld`, the class, the
target's reservation, each server's counter, the actions) apart from what runs (the original, the
copy with its class, the edge route, whether the copy took writes, the target's encryption). Each
`await` that changes something is a step, and every step that can fail is a branch; the
put-back is one step per stage it undoes; a restart can cut any run off (Hangfire runs it again
from its check); a deletion (a customer's, or dunning's) and its job can come at any time.
`Guards` picks the code (`code`, 3.73.6), the code before #448 (`before448`, 3.73.5), before #446
(`before446`, 3.73.4) and before #439 (`before439`). Since 3.73.6 the status is read again when the
route writes fail, so a database deleted meanwhile is put back. Since 3.73.5 a re-run first looks at what the cut-off run left (`ResumeAsync`):
a move on record on the target is finished, a deleted database's copy and reservation are taken
away; the stage is Routed before the route is written; and the deletion job deletes a copy an
ended move left. For any number of requests, failures, restarts and deletions:

| Theorem | Says |
|---|---|
| `oneMove` | A job whose check passes finds no run under way: two moves of one database never run at once, also when two requests race, or a cut-off run's job comes again. |
| `capExact_invariant` | Each server's counter is exactly the database's share there: the server on record's while `CapacityHeld`, plus the target's reservation. Nothing booked or freed twice. |
| `neverBothMissing_invariant` | Until the database is deleted, the server on record is booked, and so is the target while a copy is on it: the target is booked before the copy is made, the source freed only in the save that puts the target on record. |
| `sourceFreedAfter_invariant` | Until the database is deleted, nothing booked on the source means the target is on record, its copy ready and routed. |
| `oldKept_invariant` | Until the database is deleted, the original is gone only once the target is on record, its copy ready and routed. |
| `copyKept` | Since 3.73.5 (the stage Routed before the route is written), until a deletion, a copy that is on record, routed to, or took writes is ready: no put-back deletes it. |
| `rerun_deletesOnlyOriginal` | Since 3.73.5, a re-run changes the original only when the target is on record, and then only deletes it: the copy, the route, the record and the status stay, the copy ready and routed unless the database was deleted. |
| `rerun_recordedFinishes` | Since 3.73.5, a re-run of a move on record on the target is not refused: its action ends Success. |
| `rerun_deletedClears` | Since 3.73.5, a re-run that finds the database deleted on the source with the move's reservation still there takes the copy, the route and the reservation away, or a push asks for a hand. |
| `delJob_clears` | Since 3.73.5, the deletion job, on a database whose move no longer runs, leaves no copy and no reservation, or a push asks for a hand. |
| `deleted_leavesNothing` | Since 3.73.5, a deleted database on the source with no run and no job queued has no copy and no reservation left, or a push has asked for a hand (`inv2_reachable`). Once any push has asked, it says nothing more; `delJob_clears` and `rerun_deletedClears` are the step-by-step statements. |
| `encKept_invariant` | Since #439, a database on record as encrypted has any copy encrypted. |
| `encRec`, `encStays` | Since #439, a database on the encrypted dataset stays on record as encrypted, with any copy encrypted, whatever the target's encryption does. |
| `putBack_leavesOld` | A put-back that found the database alive ends with the original running, no copy, the source's route, the source on record with its class, the reservation given back, and Active (or Deleting, if a deletion came meanwhile). |
| `recordMatches` | A recorded move has the target on record with the copy's class, the copy ready and routed, the reservation ended, the source at 0 and the target at the plan's share, and Active (or Deleting). |
| `deleted_staysAsIs` | A deleted database with no run and no reservation left stays as it is, for good: nothing touches its copy, counters or route again. Before 3.73.5 that held whatever was left. |
| `encLost_before439` | Before #439: the check accepts the move while the target's encryption is ready, it stops being ready, the copy lands on the plain dataset and is recorded. Thirteen steps; timing. |
| `servedCopyDeleted_before446` | Before 3.73.5: `SetRoute` lands, `SetEndpointRoutes` throws; the stage is still Recovering, so the put-back deletes the copy the edge has been sending writes to. Thirteen steps; timing (a proxy error between two calls). |
| `originalKept_afterRestart_before446` | Before 3.73.5: a restart between the record and the original's deletion; the re-run is refused, the action ends Failure though the move happened, the original stays hibernated on the source. Thirteen steps; timing. |
| `orphanCopy_afterDeletion_before446` | Before 3.73.5: a restart after the deploy, the re-run refused, then a deletion: the copy runs on the target, booked nowhere, no push, for good. Eleven steps. |
| `reservationKept_afterDeletion_before446` | Before 3.73.5: the same with the deletion before the re-run: the copy and the target's reservation stay for good, no push. Eleven steps. |
| `cutOff_leavesDown` | Also in 3.73.5: a restart after the hibernation: the re-run is refused (maintenance), the move ends failed, the database down until a hand fixes it. Eight steps; by design, the push asks for the hand. |
| `routeToDeleted` | Also in 3.73.5: the put-back reads the database alive, a deletion lands, the put-back routes it to the source: a route to a deleted database, for good. Thirteen steps; timing. |
| `routeFails_deleted_putsBack` | Since 3.73.6, while a run writes the route of a database being deleted, every step that moves the run on is a restart, the route written (the record then finds the database deleted), or a put-back from Routed: never "Move half-finished". |
| `putBack_deletedFromRouted` | Since 3.73.6, a put-back from Routed that read the database as deleted has, at its last step, no copy, no route and no reservation left. |
| `deletedDuringRoute_putBack` | Since 3.73.6, the timing of `halfFinished_afterDeletion_before448` ends with the copy, the route and the reservation gone, and no push. Nineteen steps. |
| `halfFinished_afterDeletion_before448` | 3.73.5: a deletion completes while the run writes the route (the move's copy and reservation are kept, the move still runs), then the route writes fail. The catch reads the status loaded before the deletion, so the push is "Move half-finished", whose hand fix finishes the move: the copy stays, booked and routed to, for a deleted database. Twelve steps; timing. Fixed in 3.73.6. |
| `deletedDuringRoute_cleared_before446` | Before 3.73.5 the same timing, with the route writes failing before anything was written, ended in a put-back that found the database deleted and took the copy and the reservation away, with no push. Nineteen steps. 3.73.5 left more behind here than 3.73.4 did. |

So the rules hold as far as the code supports them:
- at most one move per database at a time: holds (`oneMove`);
- capacity booked on the target before the move and released on the source after it, never both
  missing: holds (`capExact_invariant`, `neverBothMissing_invariant`, `sourceFreedAfter_invariant`);
- some copy holds the data, and the original is deleted only after the copy is the verified,
  routed primary on record: holds (`oldKept_invariant`); since 3.73.5 also for writes the copy
  took when the route moved half way (`copyKept`; broke before, `servedCopyDeleted_before446`),
  and a re-run deletes only the original, only when the target is on record
  (`rerun_deletesOnlyOriginal`);
- an encrypted database never ends on a plain class: holds since #439 (`encStays`), broke before
  (`encLost_before439`);
- a failed move leaves the database on its source, serving, on record as such: holds for a
  put-back that finds it alive (`putBack_leavesOld`); a put-back that fails writes ERROR, and a
  restart mid-move leaves it down (`cutOff_leavesDown`), both for a hand;
- the record matches what runs once the move ends: holds for a recorded move (`recordMatches`),
  also when a restart cut it off before the original was deleted (`rerun_recordedFinishes`; broke
  before 3.73.5, `originalKept_afterRestart_before446`). After a deletion during a move, since
  3.73.5 no copy or reservation is left without a push (`deleted_leavesNothing`; broke before,
  `orphanCopy_afterDeletion_before446`, `reservationKept_afterDeletion_before446`); since 3.73.6 a
  deletion while the route writes fail is put back (`routeFails_deleted_putsBack`; in 3.73.5 the
  push asked for the wrong hand, `halfFinished_afterDeletion_before448`). A put-back can still
  route a deleted database (`routeToDeleted`).

Left out:
- Liveness: that a move ends and what it leaves is gone (the backend's TLA+ model,
  `verification/server-move/`).
- The admin's hand fix after a push: `hand` only records that a push asked for one.
- A re-run whose action has already ended (a restart during the server cleanup): `finish` is one
  step here, so there is none.
- Jobs queued before 3.73.5 with the old three-argument signature.
- `ResumeAsync`'s refusal when the job's source is the target or no longer exists: here a re-run
  that finds the target on record always finishes the move, so `rerun_recordedFinishes` covers
  only re-runs whose source is the one the move started from.
- The plan checks other than the status, the other actions, the encryption and the server.
- The server cleanup after a move, and a source server deleted once empty.
- How long anything takes (the 30-minute restore wait, the 10-minute hibernation wait).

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
   credit, prepaid balances and VAT rates (20,000 cases per function), its storage rules (`StorageGrowthService`,
   the plan change in `BuildScaledConfig`, `StoragePoolService.RequiredSizeGb`) on random sizes,
   weighted to where rounding turns, the invoice lines for storage above the plan
   (`BillingPricing.StorageLines`, rounded and split as `AppendLines` does) on random stretches,
   and the IP rule document `IpRestrictionService.BuildDocument` publishes on random sets of
   rules (20,000 cases each). Any disagreement fails the build, so the backend can stay plain C#.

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
