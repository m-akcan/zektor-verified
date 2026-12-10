import ZektorVerified.Billing

/-!
# Deferred months, failed invoices and dunning

One customer over any number of months in Admin → Billing, as the backend's TLA+ model
`verification/billing-deferrals/BillingDeferrals.tla` describes it in its most general
configuration (`any-order.cfg`: any finished month in any order, and Mollie may make a payment
whose answer never arrives). TLC checks three months, at most three invoices and four payments;
here months, invoices and payments are unbounded, and what a month comes to is any amount.

One request per customer at a time (the customer lock), so each admin click and each webhook is
one step. Month `m` is billed during a later month; `now` is the month we are in.

The backend code each step models (`Services/Billing/` unless named):

* `bill`: `MonthlyBilling.ProcessCustomerBilling`, from the admin's Bill (`RebillCustomer`):
  `FindExistingInvoiceAsync`, `WaitingDeferralOfAsync`, `OpenDeferralsAsync`,
  `ReplacedInvoicesAsync`, `AdoptLostPaymentsAsync`, `PlanChargeAsync` (its "Bill X first" check
  and its decision to defer), credit by `BillingArithmetic.ApplyCredit` (`Billing.applyCredit`),
  and `BillingPayments.CreatePayment`, which Mollie answers, refuses, or makes but its answer is
  lost, or makes and answers but saving its id fails.
* `adminDefers`: `MonthlyBilling.DeferCustomer`.
* `mollieSettles`: Mollie collecting a payment, or failing to.
* `webhook`: `PaymentWebhookHandler.HandlePaymentWebhook`, which `settle` follows: paid stores the
  mandate (`UpdateMandateFromMollie`, best-effort) and ends the case collecting the invoice
  (`ResolveDunningOnAsync`); failed starts dunning (`DunningService.StartDunning`) when a mandate is
  stored, the invoice is for money and no case is open.
* `customerPaysOutstanding`, `customerSettlesPaid`: `BillingPayments.CreateOutstandingPayment`.
* `dunningGivesUp`, `dunningSeesPaid`, `dunningSettlesPaid`: `DunningService`'s daily job, which
  asks Mollie before it deletes (`UnpaidAtMollieAsync`) and settles a payment Mollie has paid.

Where the TLA+ model and the code differ, this model follows the code: "Bill X first"
(`PlanChargeAsync`) refuses for any month with usage between the first open deferral and the
month billed that is not deferred, as the code walks back to the first deferral; the TLA+ model
only checks the months after the last deferral (`gap` below).
-/

namespace ZektorVerified.Processes.BillingDeferrals

open ZektorVerified.Billing

inductive Status | pending | paid | failed
  deriving DecidableEq, Repr

/-- A Mollie payment: open (Mollie may still collect it), paid, or failed (failed, expired or
cancelled). -/
inductive PayStatus | «open» | paid | failed
  deriving DecidableEq, Repr

/-- Whether a month is deferred, and by whom: automatically by Bill, or by an admin. -/
inductive Deferral | no | auto | admin
  deriving DecidableEq, Repr

/-- An invoice covers the months `first` to `last`. `pay` is the payment it follows, numbered from
1; 0 is none. -/
structure Invoice where
  first : Nat
  last : Nat
  /-- What is charged after credit, in cents. -/
  amount : Nat
  /-- Credit applied to it, in cents. -/
  credit : Nat
  status : Status
  pay : Nat
  deriving DecidableEq, Repr

/-- A payment names its invoice (`inv`, numbered from 1), as every payment's metadata does. -/
structure Payment where
  inv : Nat
  st : PayStatus
  deriving DecidableEq, Repr

/-- What the model is checked for: any amounts, any minimum, any cap. -/
structure Params where
  /-- What month `m` comes to, gross, in cents; 0 is a month with nothing to bill. -/
  amt : Nat → Nat
  /-- `MinimumChargeEur`, in cents. -/
  minimum : Nat
  /-- `MaxDeferredMonths`. -/
  cap : Nat
  /-- Whether the customer has a database while billing runs in month `now`. -/
  hasDb : Nat → Bool

structure State where
  now : Nat
  /-- The customer's account credit, in cents. -/
  credit : Int
  /-- Invoice `i` is `invoices[i - 1]`. -/
  invoices : List Invoice
  /-- Payment `p` is `payments[p - 1]`. -/
  payments : List Payment
  deferred : Nat → Deferral
  /-- The invoice a deferred month was billed on; 0 is none. -/
  defInv : Nat → Nat
  /-- The invoice an open dunning case collects; 0 is none. -/
  openCase : Nat
  /-- A mandate is stored. -/
  mandate : Bool
  /-- Bill has refused with "bill X first" for a month X that is billed. -/
  wrongRefusal : Bool
  /-- Dunning has deleted the databases of a customer who paid the dunning invoice. -/
  paidDeleted : Bool

/-- The state before any billing: month 2, nothing billed or deferred, a mandate stored. -/
def init (startCredit : Int) : State :=
  ⟨2, startCredit, [], [], fun _ => .no, fun _ => 0, 0, true, false, false⟩

/-! ## What the code reads -/

section
variable (P : Params) (s : State)

/-- Invoice `i`, numbered from 1. -/
def inv? (i : Nat) : Option Invoice := if i = 0 then none else s.invoices[i - 1]?

/-- Payment `p`, numbered from 1. -/
def pay? (p : Nat) : Option Payment := if p = 0 then none else s.payments[p - 1]?

/-- The invoices with their numbers. -/
def numbered : List (Nat × Invoice) := s.invoices.zipIdx.map fun (v, k) => (k + 1, v)

def Invoice.covers (v : Invoice) (m : Nat) : Bool := v.first ≤ m && m ≤ v.last

/-- `FindExistingInvoiceAsync`: an invoice counts unless it failed and no open case collects it. -/
def live (i : Nat) (v : Invoice) : Bool :=
  v.status = .pending || v.status = .paid || (v.status = .failed && s.openCase = i)

/-- A failed invoice nothing collects. -/
def uncollected (i : Nat) : Bool :=
  match inv? s i with
  | some v => v.status = .failed && s.openCase != i
  | none => false

/-- Month `m` is on an invoice that counts. -/
def existing (m : Nat) : Bool := (numbered s).any fun (i, v) => v.covers m && live s i v

/-- `OpenDeferralsAsync`: deferred, and on no invoice or on a failed one nothing collects. -/
def openDeferral (d : Nat) : Bool :=
  s.deferred d != .no && (s.defInv d == 0 || uncollected s (s.defInv d))

/-- The open deferrals a bill of `m` takes: those before `m` after the last month in between that
is billed. In month order. -/
def openDefs (m : Nat) : List Nat :=
  (List.range m).filter fun d =>
    openDeferral s d && !((List.range m).any fun k => d < k && existing s k)

/-- `FindLaterInvoiceAsync`: a month after `m` is billed. -/
def laterBilled (m : Nat) : Bool := (List.range s.now).any fun k => m < k && existing s k

/-- "Bill X first" (`PlanChargeAsync`): the months with usage between the first open deferral `D`
takes and `m` that are not deferred. -/
def gap (m : Nat) (D : List Nat) : List Nat :=
  (List.range m).filter fun k => D.any (· < k) && !D.contains k && P.amt k != 0

/-- `ReplacedInvoicesAsync`: the failed invoices a bill of `m` replaces, those covering `m` and
those its open deferrals were billed on. -/
def replaced (m : Nat) (D : List Nat) : List Nat :=
  ((numbered s).filter fun (i, v) =>
    v.status = .failed && (v.covers m || D.any fun d => s.defInv d == i)).map (·.1)

/-- The payments Mollie has for invoice `i` that it may still collect, or has. -/
def lostPays (i : Nat) : List Nat :=
  ((List.range s.payments.length).map (· + 1)).filter fun p =>
    match pay? s p with
    | some q => q.inv == i && q.st != .failed
    | none => false

/-- `AdoptLostPaymentsAsync`: replaced invoices with no payment id that Mollie has a payment for. -/
def lost (R : List Nat) : List Nat :=
  R.filter fun i =>
    match inv? s i with
    | some v => v.pay == 0 && v.amount != 0 && !(lostPays s i).isEmpty
    | none => false

/-- A newer invoice holds one of invoice `i`'s months. -/
def replacedByNewer (i : Nat) : Bool :=
  match inv? s i with
  | some v => (numbered s).any fun (j, w) => i < j && w.first ≤ v.last && v.first ≤ w.last
  | none => false

/-- Every open deferral, of any month: the cap counts them all. -/
def allOpenDefs : List Nat := (List.range s.now).filter (openDeferral s)

/-- Month `m` is on a failed invoice. -/
def failedHere (m : Nat) : Bool := s.invoices.any fun v => v.covers m && v.status = .failed

/-- The credit on the invoices `R`. -/
def creditOf (R : List Nat) : Nat := (R.map fun i => ((inv? s i).map Invoice.credit).getD 0).sum

/-- What months `D` come to. -/
def amtOf (D : List Nat) : Nat := (D.map P.amt).sum

end

/-! ## The steps -/

/-- How `CreatePayment` ended, for an invoice with something to charge. -/
inductive Outcome
  /-- Mollie made the payment and its id is saved. -/
  | created
  /-- It threw before Mollie made anything: the invoice is failed. -/
  | refused
  /-- It threw after Mollie made the payment (a timeout): failed, but Mollie collects it. -/
  | lost
  /-- Mollie made it and answered, but saving its id failed: pending with none. -/
  | unsaved

section
variable (P : Params) (s : State)

/-- Change invoice `i` (numbered from 1). -/
def setInv (i : Nat) (v : Invoice) : List Invoice := s.invoices.set (i - 1) v

/-- Bill adopts Mollie's payment `choose i` for each lost invoice `i` of `L`: pending, following it. -/
def adopt (L : List Nat) (choose : Nat → Nat) : State :=
  { s with invoices := (numbered s).map fun (i, v) =>
      if L.contains i then { v with pay := choose i, status := .pending } else v }

/-- Bill refuses with "bill X first": wrong if X is billed. -/
def refuse (m : Nat) (D : List Nat) : State :=
  { s with wrongRefusal := s.wrongRefusal || (gap P m D).any (existing s) }

/-- Bill invoices `m` and the deferrals `D` it takes, from the first, giving back the credit of the
invoices `R` it replaces, spending credit, and creating the payment. -/
def invoice (m : Nat) (D R : List Nat) (o : Outcome) : State :=
  let total := P.amt m + amtOf P D
  let a := applyCredit (s.credit + creditOf s R) total
  let n := s.invoices.length
  let first := D.headD m
  let old := (numbered s).map fun (i, v) => if R.contains i then { v with credit := 0 } else v
  let new (st : Status) (p : Nat) : Invoice := ⟨first, m, a.2.1, a.1, st, p⟩
  let s' := { s with
    credit := a.2.2
    defInv := fun d => if D.contains d || (d == m && s.deferred m != Deferral.no) then n + 1 else s.defInv d }
  if a.2.1 = 0 then { s' with invoices := old ++ [new .paid 0] }
  else match o with
    | .created => { s' with invoices := old ++ [new .pending (s.payments.length + 1)],
                            payments := s.payments ++ [(⟨n + 1, .open⟩ : Payment)] }
    | .refused => { s' with invoices := old ++ [new .failed 0] }
    | .lost => { s' with invoices := old ++ [new .failed 0], payments := s.payments ++ [(⟨n + 1, .open⟩ : Payment)] }
    | .unsaved => { s' with invoices := old ++ [new .pending 0], payments := s.payments ++ [(⟨n + 1, .open⟩ : Payment)] }

/-- What a bill of `m` would owe after credit is small: above nothing and below the minimum, the
month has usage and is not on a failed invoice. -/
def small (m : Nat) (D : List Nat) : Bool :=
  let total := P.amt m + amtOf P D
  let owed := (applyCredit (s.credit + creditOf s (replaced s m D)) total).2.1
  P.amt m != 0 && owed != 0 && owed < P.minimum && !failedHere s m

/-- `PlanChargeAsync` defers: small, fewer than the cap deferred, a database, and no later month
billed. -/
def defers (m : Nat) (D : List Nat) : Bool :=
  small P s m D && (allOpenDefs s).length < P.cap && P.hasDb s.now &&
    !((List.range s.now).any fun k => m < k && existing s k)

/-- `HandlePaymentWebhook` settling invoice `i`, read as `rec`, with payment `p`'s status. With no
mandate stored, a paid payment stores one or fails to (`stored`). -/
def settle (i p : Nat) (rec : Invoice) (stored : Bool) : State :=
  match pay? s p with
  | some q =>
    if q.st = .paid && rec.status != .paid then
      let s' := { s with invoices := setInv s i { rec with status := .paid } }
      if !s.mandate then
        { s' with mandate := stored, openCase := if stored || s.openCase == i then 0 else s.openCase }
      else { s' with openCase := if s.openCase == i then 0 else s.openCase }
    else if q.st = .failed && rec.status != .failed then
      let s' := { s with invoices := setInv s i { rec with status := .failed } }
      if s.mandate && rec.amount != 0 && s.openCase == 0 then { s' with openCase := i, mandate := false }
      else s'
    else if q.st = .paid && rec.status = .paid && s.openCase == i then
      { s with invoices := setInv s i rec, openCase := 0 }
    else { s with invoices := setInv s i rec }
  | none => s

/-- A month passes. -/
def tick : State := { s with now := s.now + 1 }

/-- Month `m` is deferred, by Bill (`auto`) or an admin. -/
def deferAs (m : Nat) (k : Deferral) : State := { s with deferred := fun d => if d = m then k else s.deferred d }

/-- Payment `p` is now `q`. -/
def setPayment (p : Nat) (q : Payment) : State := { s with payments := s.payments.set (p - 1) q }

/-- The payment of the invoice the open case collects. -/
def curPay : Nat := ((inv? s s.openCase).map Invoice.pay).getD 0

/-- Mollie has the case's invoice paid: its current payment. -/
def paidAtMollie : Bool :=
  match pay? s (curPay s) with
  | some q => q.st = .paid
  | none => false

/-- The dunning job deletes the databases of the case's customer and ends the case. -/
def giveUp (v : Invoice) : State :=
  { s with paidDeleted := (v.status == .paid || paidAtMollie s), openCase := 0 }

end

/-- One step. -/
inductive Step (P : Params) : State → State → Prop
  | timePasses (s : State) : Step P s (tick s)
  /-- Bill `m` finds a lost payment of an invoice it would replace and adopts it. -/
  | billAdopts (s : State) (m : Nat) (choose : Nat → Nat) :
      m < s.now → existing s m = false → (s.deferred m = .no ∨ laterBilled s m = true) →
      (lost s (replaced s m (openDefs s m))) ≠ [] →
      (∀ i ∈ lost s (replaced s m (openDefs s m)), choose i ∈ lostPays s i) →
      Step P s (adopt s (lost s (replaced s m (openDefs s m))) choose)
  /-- Bill `m` refuses: "bill X first". -/
  | billRefuses (s : State) (m : Nat) :
      m < s.now → existing s m = false → (s.deferred m = .no ∨ laterBilled s m = true) →
      lost s (replaced s m (openDefs s m)) = [] →
      0 < P.amt m + amtOf P (openDefs s m) → gap P m (openDefs s m) ≠ [] →
      Step P s (refuse P s m (openDefs s m))
  /-- Bill `m` defers it. -/
  | billDefers (s : State) (m : Nat) :
      m < s.now → existing s m = false → (s.deferred m = .no ∨ laterBilled s m = true) →
      lost s (replaced s m (openDefs s m)) = [] →
      0 < P.amt m + amtOf P (openDefs s m) → gap P m (openDefs s m) = [] →
      defers P s m (openDefs s m) = true →
      Step P s (deferAs s m .auto)
  /-- Bill `m` invoices it. -/
  | billInvoices (s : State) (m : Nat) (o : Outcome) :
      m < s.now → existing s m = false → (s.deferred m = .no ∨ laterBilled s m = true) →
      lost s (replaced s m (openDefs s m)) = [] →
      0 < P.amt m + amtOf P (openDefs s m) → gap P m (openDefs s m) = [] →
      defers P s m (openDefs s m) = false →
      Step P s (invoice P s m (openDefs s m) (replaced s m (openDefs s m)) o)
  /-- An admin defers `m`: only a small bill that billing would charge anyway. -/
  | adminDefers (s : State) (m : Nat) :
      m < s.now → existing s m = false → s.deferred m = .no →
      ((List.range s.now).any fun k => m < k && existing s k) = false →
      0 < P.amt m + amtOf P (openDefs s m) → gap P m (openDefs s m) = [] →
      small P s m (openDefs s m) = true → defers P s m (openDefs s m) = false →
      Step P s (deferAs s m .admin)
  /-- Mollie settles an open payment: paid, or failed. -/
  | mollieSettles (s : State) (p : Nat) (q : Payment) (st : PayStatus) :
      pay? s p = some q → q.st = .open → st ≠ .open →
      Step P s (setPayment s p { q with st := st })
  /-- The webhook of payment `p`, for the invoice that has it. -/
  | webhook (s : State) (p : Nat) (q : Payment) (i : Nat) (v : Invoice) (stored : Bool) :
      pay? s p = some q → q.st ≠ .open →
      (numbered s).find? (fun (_, w) => w.pay == p) = some (i, v) →
      Step P s (settle s i p v stored)
  /-- The webhook of payment `p`, for the invoice it names, which has no payment id. -/
  | webhookAdopts (s : State) (p : Nat) (q : Payment) (v : Invoice) (stored : Bool) :
      pay? s p = some q → q.st ≠ .open →
      (numbered s).find? (fun (_, w) => w.pay == p) = none →
      inv? s q.inv = some v → v.pay = 0 → (v.status = .failed ∨ v.status = .pending) →
      replacedByNewer s q.inv = false →
      Step P s (settle s q.inv p { v with pay := p, status := .pending } stored)
  /-- In dunning, the customer adds a payment method, and Mollie has the invoice paid. -/
  | customerSettlesPaid (s : State) (v : Invoice) (stored : Bool) :
      s.openCase ≠ 0 → s.mandate = false → inv? s s.openCase = some v → curPay s ≠ 0 →
      paidAtMollie s = true →
      Step P s { s with invoices := setInv s s.openCase { v with status := .paid }, mandate := stored,
                        openCase := 0 }
  /-- In dunning, the customer adds a payment method: a new payment for the case's invoice. -/
  | customerPaysOutstanding (s : State) (v : Invoice) :
      s.openCase ≠ 0 → s.mandate = false → inv? s s.openCase = some v → v.amount ≠ 0 →
      (curPay s = 0 ∨ (pay? s (curPay s)).map Payment.st = some .failed) →
      Step P s { s with payments := s.payments ++ [⟨s.openCase, .open⟩],
                        invoices := setInv s s.openCase
                          { v with pay := s.payments.length + 1, status := .pending } }
  /-- The case runs out: Mollie says not paid, and the databases are deleted. -/
  | dunningGivesUp (s : State) (v : Invoice) :
      s.openCase ≠ 0 → inv? s s.openCase = some v → v.status ≠ .paid → paidAtMollie s = false →
      Step P s (giveUp s v)
  /-- The dunning job finds the case's invoice paid and ends the case. -/
  | dunningSeesPaid (s : State) (v : Invoice) :
      s.openCase ≠ 0 → inv? s s.openCase = some v → v.status = .paid →
      Step P s { s with openCase := 0 }
  /-- The dunning job finds the invoice paid at Mollie and settles it as the webhook would. -/
  | dunningSettlesPaid (s : State) (v : Invoice) (stored : Bool) :
      s.openCase ≠ 0 → inv? s s.openCase = some v → v.status ≠ .paid → paidAtMollie s = true →
      Step P s (settle s s.openCase (curPay s) v stored)

/-- The states reachable from the start, with `startCredit` of credit. -/
inductive Reachable (P : Params) (startCredit : Int) : State → Prop
  | init : Reachable P startCredit (init startCredit)
  | step : Reachable P startCredit s → Step P s t → Reachable P startCredit t

/-! ## The rules -/

/-- Bill never refuses with "bill X first" for a month X that is billed already. -/
def NoWrongRefusal (s : State) : Prop := s.wrongRefusal = false

/-- Dunning never deletes the databases of a customer who paid the dunning invoice: here, or at
Mollie with its webhook not handled. -/
def PaidNotDeleted (s : State) : Prop := s.paidDeleted = false

/-- Automatic deferral never leaves more than the cap of months deferred and unbilled while the
customer has a database. -/
def DeferralCap (P : Params) (s : State) : Prop :=
  P.hasDb s.now = true →
    ((List.range s.now).filter fun d => openDeferral s d && s.deferred d == .auto).length ≤ P.cap

/-- Automatic deferrals on no invoice never exceed the cap: what the cap's guard keeps. -/
def UnbilledAutoWithinCap (P : Params) (s : State) : Prop :=
  ((List.range s.now).filter fun d => s.deferred d == .auto && s.defInv d == 0).length ≤ P.cap

/-- The invoices that count and cover month `m`. -/
def onLive (s : State) (m : Nat) : List Nat :=
  ((numbered s).filter fun (i, v) => v.covers m && live s i v).map (·.1)

/-- `MonthAccounted` as first worded: every month with usage, once billed or deferred, is on
exactly one invoice that counts and not open, or still deferred and on no invoice. -/
def MonthAccountedAsWorded (P : Params) (s : State) : Prop :=
  ∀ m, (s.deferred m != .no || s.invoices.any (·.covers m)) = true → P.amt m ≠ 0 →
    ((onLive s m).length = 1 ∧ openDeferral s m = false) ∨
    (onLive s m = [] ∧ s.deferred m ≠ .no ∧ s.defInv m = 0)

/-! ## Frames: what a step leaves alone -/

theorem settle_frame (s : State) (i p : Nat) (rec : Invoice) (stored : Bool) :
    (settle s i p rec stored).now = s.now ∧ (settle s i p rec stored).credit = s.credit ∧
    (settle s i p rec stored).payments = s.payments ∧
    (settle s i p rec stored).deferred = s.deferred ∧ (settle s i p rec stored).defInv = s.defInv ∧
    (settle s i p rec stored).wrongRefusal = s.wrongRefusal ∧
    (settle s i p rec stored).paidDeleted = s.paidDeleted := by
  unfold settle
  split
  · split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem invoice_frame (P : Params) (s : State) (m : Nat) (D R : List Nat) (o : Outcome) :
    (invoice P s m D R o).now = s.now ∧ (invoice P s m D R o).deferred = s.deferred ∧
    (invoice P s m D R o).wrongRefusal = s.wrongRefusal ∧
    (invoice P s m D R o).paidDeleted = s.paidDeleted ∧
    (invoice P s m D R o).defInv = fun d =>
      if D.contains d || (d == m && s.deferred m != Deferral.no) then s.invoices.length + 1 else s.defInv d := by
  cases o <;> (unfold invoice; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-! ## The rules that hold for any number of months -/

/-- A month in a gap is after an open deferral the bill takes, so it is not billed: else that
deferral would not be taken. -/
theorem gap_not_existing (P : Params) (s : State) (m : Nat) :
    (gap P m (openDefs s m)).any (existing s) = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [List.any_eq_true, gap, List.mem_filter, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨k, ⟨hkm, hrest⟩, hk⟩ := h
  have hd := hrest.1.1
  simp only [decide_eq_true_eq] at hd
  obtain ⟨d, hdD, hdk⟩ := hd
  simp only [openDefs, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false] at hdD
  exact absurd (by simp [hdk, hk]) (hdD.2.2 k hkm)

@[simp] theorem settle_wrongRefusal (s : State) (i p : Nat) (rec : Invoice) (stored : Bool) :
    (settle s i p rec stored).wrongRefusal = s.wrongRefusal := (settle_frame s i p rec stored).2.2.2.2.2.1

@[simp] theorem settle_paidDeleted (s : State) (i p : Nat) (rec : Invoice) (stored : Bool) :
    (settle s i p rec stored).paidDeleted = s.paidDeleted := (settle_frame s i p rec stored).2.2.2.2.2.2

@[simp] theorem invoice_wrongRefusal (P : Params) (s : State) (m : Nat) (D R : List Nat) (o : Outcome) :
    (invoice P s m D R o).wrongRefusal = s.wrongRefusal := (invoice_frame P s m D R o).2.2.1

@[simp] theorem invoice_paidDeleted (P : Params) (s : State) (m : Nat) (D R : List Nat) (o : Outcome) :
    (invoice P s m D R o).paidDeleted = s.paidDeleted := (invoice_frame P s m D R o).2.2.2.1

/-- Every step keeps "no wrong refusal". -/
theorem Step.noWrongRefusal {P : Params} {s t : State} (hst : Step P s t) (h : NoWrongRefusal s) :
    NoWrongRefusal t := by
  unfold NoWrongRefusal at h ⊢
  cases hst <;> simp_all [refuse, gap_not_existing, adopt, tick, deferAs, setPayment, giveUp]

/-- **No wrong refusal.** In every reachable state, for any number of months, Bill has never
refused with "bill X first" for a month X that is billed. -/
theorem noWrongRefusal_invariant (h : Reachable P c s) : NoWrongRefusal s := by
  induction h with
  | init => rfl
  | step _ hst ih => exact hst.noWrongRefusal ih

/-- Every step keeps "paid, not deleted": dunning deletes only when neither the invoice nor Mollie
says paid. -/
theorem Step.paidNotDeleted {P : Params} {s t : State} (hst : Step P s t) (h : PaidNotDeleted s) :
    PaidNotDeleted t := by
  unfold PaidNotDeleted at h ⊢
  cases hst <;> simp_all [refuse, adopt, tick, deferAs, setPayment, giveUp]

/-- **Paid, not deleted.** In every reachable state, dunning has never deleted the databases of a
customer who paid the dunning invoice, here or at Mollie. -/
theorem paidNotDeleted_invariant (h : Reachable P c s) : PaidNotDeleted s := by
  induction h with
  | init => rfl
  | step _ hst ih => exact hst.paidNotDeleted ih

/-! ## Past three months, the cap breaks

A deferral that an invoice took opens again when that invoice fails and nothing collects it: dunning
gives up, or the payment fails while another case is open (`StartDunning` opens none), or with no
mandate stored. Months deferred meanwhile, each within the cap when it was deferred, then add up to
more than the cap. TLC can't reach this with three months. -/

/-- Four months: a small one, a large one, two small ones; a minimum of 8 and a cap of 2, as the TLA+
configs scale them. -/
def fourMonths : Params := ⟨fun m => [0, 2, 9, 2, 2].getD m 0, 8, 2, fun _ => true⟩

/-- Bill defers M1 (in month 2). -/
def cap1 : State := deferAs (init 0) 1 .auto
/-- In month 3, Bill invoices M2 with M1, and Mollie makes the payment. -/
def cap2 : State := invoice fourMonths (tick cap1) 2 [1] [] .created
/-- In month 4, Bill defers M3: none is open. -/
def cap3 : State := deferAs (tick cap2) 3 .auto
/-- In month 5, Bill defers M4: one is open. -/
def cap4 : State := deferAs (tick cap3) 4 .auto
/-- The payment fails, its webhook opens dunning on the invoice, and dunning gives up. -/
def cap5 : State :=
  let s := setPayment cap4 1 ⟨1, .failed⟩
  let t := settle s 1 1 ⟨1, 2, 11, 0, .pending, 1⟩ false
  giveUp t ⟨1, 2, 11, 0, .failed, 1⟩

/-- **The cap breaks past three months.** With four months, three automatic deferrals end up open
while the customer has a database, though the cap is two: M1's, opened again when the invoice that
took it failed and nothing collects it, and M3's and M4's, deferred while that invoice was pending. -/
theorem deferralCap_breaks : ∃ s, Reachable fourMonths 0 s ∧ ¬ DeferralCap fourMonths s := by
  have r1 : Reachable fourMonths 0 cap1 :=
    .step .init (.billDefers _ 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r2 : Reachable fourMonths 0 cap2 :=
    .step (.step r1 (.timePasses _)) (.billInvoices _ 2 .created (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
  have r3 : Reachable fourMonths 0 cap3 :=
    .step (.step r2 (.timePasses _)) (.billDefers _ 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
  have r4 : Reachable fourMonths 0 cap4 :=
    .step (.step r3 (.timePasses _)) (.billDefers _ 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
  have r5 : Reachable fourMonths 0 cap5 :=
    .step (.step (.step r4 (.mollieSettles _ 1 ⟨1, .open⟩ .failed (by decide) rfl (by decide)))
      (.webhook _ 1 ⟨1, .failed⟩ 1 _ false (by decide) (by decide) (by decide)))
      (.dunningGivesUp _ _ (by decide) (by decide) (by decide) (by decide))
  exact ⟨cap5, r5, by unfold DeferralCap; decide⟩

end ZektorVerified.Processes.BillingDeferrals
