import ZektorVerified.Billing

/-!
# A billing month

One customer's month in Admin → Billing, as the backend's TLA+ model
`verification/billing-month/BillingMonth.tla` describes it, and proven here for every number of
requests, any amount, any starting credit and prepaid balance, and any number of invoices (TLC checked
two requests, an amount of 2, a credit of 1 and a prepaid balance of 1).

Admin requests bill or defer the month. Each reads first (is the month billed or deferred? what
credit and prepaid balance are there?) and writes later. Mollie and dunning move an invoice on their
own.

The backend code each action models (`Services/Billing/`):

* `billCheck`, `billWrite`, `billDefers`: `MonthlyBilling.RebillCustomer` and
  `ProcessCustomerBilling`. The check is `FindExistingInvoiceAsync` and `WaitingDeferralOfAsync`;
  the write gives back the credit and the prepaid draw of the invoices `ReplacedInvoicesAsync` finds,
  spends credit with `BillingArithmetic.ApplyCredit` (`Billing.applyCredit` here), then the annual
  prepaid balance with `ApplyPrepay` (`Billing.applyPrepay`), and saves the invoice. It is paid when
  nothing is left to charge; otherwise `CreatePayment` makes a payment (pending) or
  throws before Mollie made one (failed, and no dunning case: nothing collects it).
  `billDefers` is Bill deferring the month itself (`plan.Defer`, `DeferAsync`).
* `deferCheck`, `deferWrite`: `MonthlyBilling.DeferCustomer`; the unique index on (customer, month)
  lets one deferral in (`BillingDeferralConfiguration`).
* `molliePaid`, `mollieFailed`: Mollie's answer through `PaymentWebhookHandler.HandlePaymentWebhook`;
  a failed payment opens dunning.
* `dunningCollects`, `dunningGivesUp`: `DunningService` collecting the failed invoice, or giving up.

The fix is the customer lock (`Services/CustomerLock.cs`, a Postgres advisory lock) that
`RebillCustomer` and `DeferCustomer` hold from before they read until they have saved: with
`serialized` a request may only start its check while no other is between check and write.
Without it (`serialized := false`, how the code was before the lock), every rule breaks; the
`today_breaks_…` theorems show one run for each.
-/

namespace ZektorVerified.Processes.BillingMonth

open ZektorVerified.Billing

inductive Status | pending | paid | failed
  deriving DecidableEq

/-- Dunning on an invoice: none started, open (collecting it), or closed. -/
inductive Dunning | none | «open» | closed
  deriving DecidableEq

structure Invoice where
  status : Status
  /-- Credit applied to it, in cents. -/
  credit : Nat
  /-- What it took from the annual prepaid balance, in cents (`PrepaidApplied`). -/
  prepaid : Nat
  dunning : Dunning
  deriving DecidableEq

/-- Where a request is: not started, between check and write, or finished. -/
inductive Phase | idle | billing | deferring | done
  deriving DecidableEq

structure State where
  invoices : List Invoice
  deferred : Bool
  /-- The customer's account credit, in cents (`AccountCredit`). -/
  credit : Int
  /-- Each request's phase; requests are numbered, and there may be any number of them. -/
  pc : Nat → Phase
  /-- The credit a billing request read at its check. -/
  seen : Nat → Int
  /-- The annual prepaid balance, in cents. The backend derives it from the invoices
  (`PrepaidPoolAsync`); `Processes/PrepayBalance.lean` models that. -/
  prepaid : Int
  /-- The prepaid balance a billing request read at its check. -/
  seenPrepaid : Nat → Int

/-- `FindExistingInvoiceAsync`: an invoice counts unless it failed and nothing collects it. -/
def counts (i : Invoice) : Bool :=
  i.status = .pending || i.status = .paid || (i.status = .failed && i.dunning = .open)

/-- The month is billed: an invoice counts. -/
def billed (s : State) : Prop := ∃ i ∈ s.invoices, counts i = true

/-- `ReplacedInvoicesAsync`: the failed invoices covering the month, which a new bill replaces. -/
def replaced (i : Invoice) : Bool := i.status = .failed

/-- A replaced invoice's credit goes back to the account, and its prepaid draw to the balance. -/
def giveBack (i : Invoice) : Invoice := if replaced i then { i with credit := 0, prepaid := 0 } else i

/-- The credit on a list of invoices. -/
def creditOn (l : List Invoice) : Nat := (l.map Invoice.credit).sum

/-- What a list of invoices took from the prepaid balance. -/
def prepaidOn (l : List Invoice) : Nat := (l.map Invoice.prepaid).sum

def inFlight (s : State) (r : Nat) : Prop := s.pc r = .billing ∨ s.pc r = .deferring

def setPc (s : State) (r : Nat) (p : Phase) : Nat → Phase := fun q => if q = r then p else s.pc q

/-- How `CreatePayment` ended, when something is left to charge. -/
inductive Outcome
  /-- Mollie made the payment: the invoice is pending. -/
  | created
  /-- It threw before Mollie made one: the invoice is failed and nothing collects it. -/
  | refused

/-- The invoice a bill saves: paid when credit and the prepaid balance leave nothing to charge. -/
def newInvoice (applied prepaid charged : Nat) (o : Outcome) : Invoice :=
  if charged = 0 then ⟨.paid, applied, prepaid, .none⟩
  else match o with
    | .created => ⟨.pending, applied, prepaid, .none⟩
    | .refused => ⟨.failed, applied, prepaid, .none⟩

/-- The model's state before any request. -/
def init (startCredit startPrepaid : Int) : State :=
  ⟨[], false, startCredit, fun _ => .idle, fun _ => 0, startPrepaid, fun _ => 0⟩

/-- Bill's check, when the month is neither billed nor deferred: request `r` reads the credit
and the prepaid balance. -/
def billCheck (s : State) (r : Nat) : State :=
  { s with pc := setPc s r .billing, seen := fun q => if q = r then s.credit else s.seen q,
           seenPrepaid := fun q => if q = r then s.prepaid else s.seenPrepaid q }

/-- What Bill writes for request `r` on a month of `total` cents, when the prepaid balance holds `vat`
of VAT: the replaced invoices give their credit and prepaid draw back, credit is spent on the total and
the prepaid balance on the rest, and the invoice is saved. -/
def billWrite (s : State) (r : Nat) (total vat : Nat) (o : Outcome) : State :=
  let a := applyCredit (s.seen r + creditOn (s.invoices.filter replaced)) total
  let balance := s.seenPrepaid r + prepaidOn (s.invoices.filter replaced)
  let p := applyPrepay balance.toNat vat a.2.1
  { s with invoices := s.invoices.map giveBack ++ [newInvoice a.1 p.applied p.due o], credit := a.2.2,
           pc := setPc s r .done, prepaid := balance - p.applied }

/-- One step of the month. `serialized` is the customer lock. -/
inductive Step (serialized : Bool) : State → State → Prop
  /-- Bill reads: already billed or deferred does nothing; otherwise it reads the credit. -/
  | billCheckDone (s : State) (r : Nat) :
      s.pc r = .idle → (serialized → ∀ q, ¬ inFlight s q) → (billed s ∨ s.deferred = true) →
      Step serialized s { s with pc := setPc s r .done }
  | billCheck (s : State) (r : Nat) :
      s.pc r = .idle → (serialized → ∀ q, ¬ inFlight s q) → ¬ billed s → s.deferred = false →
      Step serialized s (billCheck s r)
  /-- Bill writes: replaced invoices give their credit and prepaid draw back, both are spent on
  `total`, the invoice is saved. -/
  | billWrite (s : State) (r : Nat) (total vat : Nat) (o : Outcome) :
      s.pc r = .billing → Step serialized s (billWrite s r total vat o)
  /-- Bill defers the month itself (`plan.Defer`). -/
  | billDefers (s : State) (r : Nat) :
      s.pc r = .billing → Step serialized s { s with deferred := true, pc := setPc s r .done }
  | deferCheckDone (s : State) (r : Nat) :
      s.pc r = .idle → (serialized → ∀ q, ¬ inFlight s q) → (billed s ∨ s.deferred = true) →
      Step serialized s { s with pc := setPc s r .done }
  | deferCheck (s : State) (r : Nat) :
      s.pc r = .idle → (serialized → ∀ q, ¬ inFlight s q) → ¬ billed s → s.deferred = false →
      Step serialized s { s with pc := setPc s r .deferring }
  | deferWrite (s : State) (r : Nat) :
      s.pc r = .deferring → Step serialized s { s with deferred := true, pc := setPc s r .done }
  | molliePaid (s : State) (k : Nat) (i : Invoice) :
      s.invoices[k]? = some i → i.status = .pending →
      Step serialized s { s with invoices := s.invoices.set k { i with status := .paid } }
  | mollieFailed (s : State) (k : Nat) (i : Invoice) :
      s.invoices[k]? = some i → i.status = .pending →
      Step serialized s { s with invoices := s.invoices.set k { i with status := .failed, dunning := .open } }
  | dunningCollects (s : State) (k : Nat) (i : Invoice) :
      s.invoices[k]? = some i → i.status = .failed → i.dunning = .open →
      Step serialized s { s with invoices := s.invoices.set k { i with status := .paid, dunning := .closed } }
  | dunningGivesUp (s : State) (k : Nat) (i : Invoice) :
      s.invoices[k]? = some i → i.status = .failed → i.dunning = .open →
      Step serialized s { s with invoices := s.invoices.set k { i with dunning := .closed } }

/-- The states reachable from the start, with `startCredit` of credit and `startPrepaid` prepaid. -/
inductive Reachable (serialized : Bool) (startCredit startPrepaid : Int) : State → Prop
  | init : Reachable serialized startCredit startPrepaid (init startCredit startPrepaid)
  | step : Reachable serialized startCredit startPrepaid s → Step serialized s t →
      Reachable serialized startCredit startPrepaid t

/-! ## The rules -/

/-- The month is paid at most once. -/
def ChargedOnce (s : State) : Prop := (s.invoices.filter (·.status = .paid)).length ≤ 1

/-- The month is never on two invoices that can still be charged. -/
def OneLiveInvoice (s : State) : Prop := (s.invoices.filter counts).length ≤ 1

/-- A deferred month is never also invoiced. -/
def NotDeferredAndInvoiced (s : State) : Prop := ¬ (s.deferred = true ∧ billed s)

/-- Credit is never created or lost: what the account holds plus what invoices used. -/
def CreditKept (startCredit : Int) (s : State) : Prop := s.credit + creditOn s.invoices = startCredit

/-- The prepaid balance is never created or lost: what is left plus what invoices took. -/
def PrepaidKept (startPrepaid : Int) (s : State) : Prop := s.prepaid + prepaidOn s.invoices = startPrepaid

/-! ## Lists -/

/-- The credit on two lists of invoices is the credit on each, added. -/
theorem creditOn_append (l l' : List Invoice) : creditOn (l ++ l') = creditOn l + creditOn l' := by
  simp [creditOn]

/-- Giving back the replaced invoices' credit moves it, and loses none: what stays on the invoices
plus what came back is what was on them. -/
theorem creditOn_giveBack (l : List Invoice) :
    creditOn (l.map giveBack) + creditOn (l.filter replaced) = creditOn l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [creditOn, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    by_cases h : replaced x = true
    · simp only [giveBack, h, ite_true, List.map_cons, List.sum_cons]; omega
    · simp only [giveBack, h, ite_false, Bool.false_eq_true]; omega

/-- What two lists of invoices took from the prepaid balance is what each took, added. -/
theorem prepaidOn_append (l l' : List Invoice) : prepaidOn (l ++ l') = prepaidOn l + prepaidOn l' := by
  simp [prepaidOn]

/-- Giving back the replaced invoices' prepaid draw moves it, and loses none. -/
theorem prepaidOn_giveBack (l : List Invoice) :
    prepaidOn (l.map giveBack) + prepaidOn (l.filter replaced) = prepaidOn l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [prepaidOn, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    by_cases h : replaced x = true
    · simp only [giveBack, h, ite_true, List.map_cons, List.sum_cons]; omega
    · simp only [giveBack, h, ite_false, Bool.false_eq_true]; omega

/-- Giving credit back doesn't change whether an invoice counts. -/
theorem counts_giveBack (i : Invoice) : counts (giveBack i) = counts i := by
  unfold giveBack; split <;> rfl

/-- The invoices that count after credit is given back are those that counted before. -/
theorem filter_counts_giveBack (l : List Invoice) :
    (l.map giveBack).filter counts = (l.filter counts).map giveBack := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : counts x = true <;> simp_all [counts_giveBack]

/-- The month is not billed exactly when no invoice counts. -/
theorem not_billed_iff (s : State) : ¬ billed s ↔ (s.invoices.filter counts).length = 0 := by
  simp [billed, List.filter_eq_nil_iff]

/-- Changing one invoice to one that counts only if it did keeps as many or fewer that count. -/
theorem length_filter_set_le {l : List Invoice} {k : Nat} {i j : Invoice} (hk : l[k]? = some i)
    (h : counts j = true → counts i = true) :
    ((l.set k j).filter counts).length ≤ (l.filter counts).length := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    cases k with
    | zero =>
      simp at hk; subst hk
      by_cases hj : counts j = true <;> by_cases hx : counts x = true <;> simp_all
    | succ k =>
      simp at hk
      have := ih hk
      by_cases hx : counts x = true <;> simp_all

/-- Changing one invoice to one with the same credit keeps the credit on the invoices. -/
theorem creditOn_set {l : List Invoice} {k : Nat} {i j : Invoice} (hk : l[k]? = some i)
    (hc : j.credit = i.credit) : creditOn (l.set k j) = creditOn l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    cases k with
    | zero => simp at hk; subst hk; simp [creditOn, hc]
    | succ k => simp at hk; have := ih hk; simp_all [creditOn]

/-- Changing one invoice to one with the same prepaid draw keeps what the invoices took. -/
theorem prepaidOn_set {l : List Invoice} {k : Nat} {i j : Invoice} (hk : l[k]? = some i)
    (hc : j.prepaid = i.prepaid) : prepaidOn (l.set k j) = prepaidOn l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    cases k with
    | zero => simp at hk; subst hk; simp [prepaidOn, hc]
    | succ k => simp at hk; have := ih hk; simp_all [prepaidOn]

/-- A paid invoice counts. -/
theorem paid_counts (i : Invoice) (h : i.status = .paid) : counts i = true := by
  simp [counts, h]

/-! ## The invariant

The five rules are not inductive on their own. The lock gives three facts more: at most one
request is between check and write; while one is, the month is neither billed nor deferred (so
Mollie and dunning have nothing to move); and a billing request's credit and prepaid balance are the account's. -/

/-- The invariant the lock keeps: the five rules and the three facts that make them inductive. -/
structure Inv (startCredit startPrepaid : Int) (s : State) : Prop where
  one_in_flight : ∀ q r, inFlight s q → inFlight s r → q = r
  in_flight_open : ∀ r, inFlight s r → ¬ billed s ∧ s.deferred = false
  seen_credit : ∀ r, s.pc r = .billing → s.seen r = s.credit
  seen_prepaid : ∀ r, s.pc r = .billing → s.seenPrepaid r = s.prepaid
  one_live : OneLiveInvoice s
  not_both : NotDeferredAndInvoiced s
  credit_kept : CreditKept startCredit s
  prepaid_kept : PrepaidKept startPrepaid s

/-- Before any request, the invariant holds: no invoice, nothing deferred, the credit and the
prepaid balance untouched. -/
theorem inv_init (c p : Int) : Inv c p (init c p) where
  one_in_flight := by simp [inFlight, init]
  in_flight_open := by simp [inFlight, init]
  seen_credit := by simp [init]
  seen_prepaid := by simp [init]
  one_live := by simp [OneLiveInvoice, init]
  not_both := by simp [NotDeferredAndInvoiced, init]
  credit_kept := by simp [CreditKept, init, creditOn]
  prepaid_kept := by simp [PrepaidKept, init, prepaidOn]

/-- Once request `r` is finished, the requests in flight are those that were, other than `r`. -/
theorem inFlight_setPc_done {s : State} {r q : Nat} :
    inFlight { s with pc := setPc s r .done } q ↔ q ≠ r ∧ inFlight s q := by
  unfold inFlight setPc; by_cases h : q = r <;> simp [h]

/-- A step that only finishes request `r` keeps the invariant. -/
theorem inv_done {c p : Int} {s : State} (h : Inv c p s) (r : Nat) :
    Inv c p { s with pc := setPc s r .done } where
  one_in_flight q q' hq hq' := h.one_in_flight q q' (inFlight_setPc_done.1 hq).2 (inFlight_setPc_done.1 hq').2
  in_flight_open q hq := h.in_flight_open q (inFlight_setPc_done.1 hq).2
  seen_credit q hq := by
    simp only [setPc] at hq; split at hq
    · cases hq
    · exact h.seen_credit q hq
  seen_prepaid q hq := by
    simp only [setPc] at hq; split at hq
    · cases hq
    · exact h.seen_prepaid q hq
  one_live := h.one_live
  not_both := h.not_both
  credit_kept := h.credit_kept
  prepaid_kept := h.prepaid_kept

/-- No request is in flight once the invoices count one. -/
theorem none_in_flight {c p : Int} {s : State} (h : Inv c p s) (hb : billed s) : ∀ q, ¬ inFlight s q :=
  fun q hq => (h.in_flight_open q hq).1 hb

/-- An invoice that counts makes the month billed. -/
theorem billed_of_getElem {s : State} {k : Nat} {i : Invoice} (hk : s.invoices[k]? = some i)
    (hi : counts i = true) : billed s :=
  ⟨i, List.mem_of_getElem? hk, hi⟩

/-- A step that changes invoice `k`, which counts, to one that counts only if it did, keeps the
invariant. -/
theorem inv_set {c p : Int} {s : State} (h : Inv c p s) {k : Nat} {i j : Invoice}
    (hk : s.invoices[k]? = some i) (hi : counts i = true) (hc : j.credit = i.credit) (hp : j.prepaid = i.prepaid) :
    Inv c p { s with invoices := s.invoices.set k j } := by
  have hb := billed_of_getElem hk hi
  have hnone := none_in_flight h hb
  have hdef : s.deferred = false := by
    have := h.not_both; unfold NotDeferredAndInvoiced at this; cases hd : s.deferred <;> simp_all
  refine ⟨fun q _ hq => absurd hq (hnone q), fun q hq => absurd hq (hnone q), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; exact absurd (Or.inl hq) (hnone q)
  · intro q hq; exact absurd (Or.inl hq) (hnone q)
  · exact Nat.le_trans (length_filter_set_le hk (fun _ => hi)) h.one_live
  · simp [NotDeferredAndInvoiced, hdef]
  · have hck := h.credit_kept
    unfold CreditKept at hck ⊢
    rw [creditOn_set hk hc]; exact hck
  · have hpk := h.prepaid_kept
    unfold PrepaidKept at hpk ⊢
    rw [prepaidOn_set hk hp]; exact hpk

/-- With the lock, every step keeps the invariant. -/
theorem Inv.step {c p : Int} {s t : State} (h : Inv c p s) : Step true s t → Inv c p t
  | .billCheckDone _ r _ _ _ => inv_done h r
  | .deferCheckDone _ r _ _ _ => inv_done h r
  | .billCheck _ r _ hfree hnb hnd => by
    have hfree := hfree rfl
    dsimp only [BillingMonth.billCheck]
    refine ⟨?_, ?_, ?_, ?_, h.one_live, h.not_both, h.credit_kept, h.prepaid_kept⟩
    · intro q q' hq hq'
      simp only [inFlight, setPc] at hq hq'
      by_cases e : q = r <;> by_cases e' : q' = r <;> simp_all [inFlight]
    · intro q hq
      simp only [inFlight, setPc] at hq
      exact ⟨hnb, hnd⟩
    · intro q hq
      simp only [setPc] at hq
      by_cases e : q = r
      · simp [e]
      · simp [e] at hq ⊢; exact absurd (Or.inl hq) (hfree q)
    · intro q hq
      simp only [setPc] at hq
      by_cases e : q = r
      · simp [e]
      · simp [e] at hq ⊢; exact absurd (Or.inl hq) (hfree q)
  | .deferCheck _ r _ hfree hnb hnd => by
    have hfree := hfree rfl
    refine ⟨?_, ?_, ?_, ?_, h.one_live, h.not_both, h.credit_kept, h.prepaid_kept⟩
    · intro q q' hq hq'
      simp only [inFlight, setPc] at hq hq'
      by_cases e : q = r <;> by_cases e' : q' = r <;> simp_all [inFlight]
    · intro q hq
      exact ⟨hnb, hnd⟩
    · intro q hq
      simp only [setPc] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e] at hq; exact absurd (Or.inl hq) (hfree q)
    · intro q hq
      simp only [setPc] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e] at hq; exact absurd (Or.inl hq) (hfree q)
  | .billDefers _ r hr => by
    have ⟨hnb, _⟩ := h.in_flight_open r (Or.inl hr)
    have hd := inv_done h r
    exact { hd with
      in_flight_open := fun q hq => absurd (h.one_in_flight q r (inFlight_setPc_done.1 hq).2 (Or.inl hr))
        (inFlight_setPc_done.1 hq).1
      not_both := fun ⟨_, hb⟩ => hnb hb }
  | .deferWrite _ r hr => by
    have ⟨hnb, _⟩ := h.in_flight_open r (Or.inr hr)
    have hd := inv_done h r
    exact { hd with
      in_flight_open := fun q hq => absurd (h.one_in_flight q r (inFlight_setPc_done.1 hq).2 (Or.inr hr))
        (inFlight_setPc_done.1 hq).1
      not_both := fun ⟨_, hb⟩ => hnb hb }
  | .billWrite _ r total vat o hr => by
    have ⟨hnb, hnd⟩ := h.in_flight_open r (Or.inl hr)
    have hseen := h.seen_credit r hr
    have hseenP := h.seen_prepaid r hr
    have hd := inv_done h r
    have hzero := (not_billed_iff s).1 hnb
    have hcs := credit_step (s.seen r + ↑(creditOn (s.invoices.filter replaced))) total
    dsimp only [BillingMonth.billWrite]
    refine ⟨hd.one_in_flight, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      exact absurd (h.one_in_flight q r (inFlight_setPc_done.1 hq).2 (Or.inl hr)) (inFlight_setPc_done.1 hq).1
    · intro q hq
      simp only [setPc] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e] at hq
        exact absurd (h.one_in_flight q r (Or.inl hq) (Or.inl hr)) e
    · intro q hq
      simp only [setPc] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e] at hq
        exact absurd (h.one_in_flight q r (Or.inl hq) (Or.inl hr)) e
    · simp only [OneLiveInvoice, List.filter_append, List.length_append, filter_counts_giveBack,
        List.length_map, hzero, Nat.zero_add]
      exact List.length_filter_le _ [_]
    · intro ⟨hd', _⟩; simp [hnd] at hd'
    · have hck := h.credit_kept
      have hgb := creditOn_giveBack s.invoices
      unfold CreditKept at hck ⊢
      simp only [creditOn_append]
      have hnew : ∀ a p d, creditOn [newInvoice a p d o] = a := by
        intro a p d; unfold newInvoice; split
        · simp [creditOn]
        · cases o <;> simp [creditOn]
      rw [hnew, hcs.2.2.2.1, hseen]
      omega
    · have hpk := h.prepaid_kept
      have hgb := prepaidOn_giveBack s.invoices
      unfold PrepaidKept at hpk ⊢
      simp only [prepaidOn_append]
      have hnew : ∀ a p d, prepaidOn [newInvoice a p d o] = p := by
        intro a p d; unfold newInvoice; split
        · simp [prepaidOn]
        · cases o <;> simp [prepaidOn]
      rw [hnew, hseenP]
      omega
  | .molliePaid _ k i hk hs => inv_set h hk (by simp [counts, hs]) rfl rfl
  | .mollieFailed _ k i hk hs => inv_set h hk (by simp [counts, hs]) rfl rfl
  | .dunningCollects _ k i hk hs hd => inv_set h hk (by simp [counts, hs, hd]) rfl rfl
  | .dunningGivesUp _ k i hk hs hd => inv_set h hk (by simp [counts, hs, hd]) rfl rfl

/-- With the lock, every reachable state satisfies the invariant. -/
theorem inv_reachable {c p : Int} {s : State} : Reachable true c p s → Inv c p s
  | .init => inv_init c p
  | .step hs ht => (inv_reachable hs).step ht

/-! ## The rules, with the customer lock -/

/-- **One live invoice.** With the customer lock, however many requests, Mollie answers and dunning
steps, the month is never on two invoices that can still be charged. -/
theorem oneLiveInvoice_invariant (h : Reachable true c p s) : OneLiveInvoice s :=
  (inv_reachable h).one_live

/-- **Charged once.** With the customer lock, the month is paid at most once. -/
theorem chargedOnce_invariant (h : Reachable true c p s) : ChargedOnce s := by
  have := oneLiveInvoice_invariant h
  unfold ChargedOnce; unfold OneLiveInvoice at this
  rw [← List.countP_eq_length_filter] at this ⊢
  exact Nat.le_trans (List.countP_mono_left (fun x _ hx => paid_counts x (by simpa using hx))) this

/-- **Not deferred and invoiced.** With the customer lock, a deferred month is never also on an
invoice that counts. -/
theorem notDeferredAndInvoiced_invariant (h : Reachable true c p s) : NotDeferredAndInvoiced s :=
  (inv_reachable h).not_both

/-- **Credit kept.** With the customer lock, credit is never created or lost: the account's credit
plus what the invoices used is the credit the customer started with. -/
theorem creditKept_invariant (h : Reachable true c p s) : CreditKept c s :=
  (inv_reachable h).credit_kept

/-- **Prepaid balance kept.** With the customer lock, the annual prepaid balance is never created or
lost: what is left plus what the invoices took is what the customer started with. A failed month that
is billed again gives back what it took. -/
theorem prepaidKept_invariant (h : Reachable true c p s) : PrepaidKept p s :=
  (inv_reachable h).prepaid_kept

/-! ## Without the lock

Requests overlapping, as the code allowed before the customer lock (`today.cfg`): every rule
breaks. Each run starts with €0.01 of credit and €0.01 prepaid on a month of €0.03 (`today.cfg` has the
same on a month of €0.02, without the bonus a prepaid cent brings). -/

/-- Two Bills both check, then both write. -/
def twoBills : State := billWrite (billWrite (billCheck (billCheck (init 1 1) 0) 1) 0 3 0 .created) 1 3 0 .created

/-- Without the lock, two Bills can both check before either writes. -/
theorem twoBills_reachable : Reachable false 1 1 twoBills :=
  .step (.step (.step (.step .init (.billCheck _ 0 rfl (by simp) (by simp [billed, init]) rfl))
    (.billCheck _ 1 rfl (by simp) (by simp [billed, init, billCheck]) rfl)) (.billWrite _ 0 3 0 .created rfl))
    (.billWrite _ 1 3 0 .created rfl)

/-- **Without the lock, every rule breaks.** Two Bills that both check before either writes put
the month on two invoices that can be charged, spend the one cent of credit and the one
prepaid cent twice, and once Mollie
collects both, the month is paid twice. A Bill and a Defer that both check first leave the month
deferred and invoiced. -/
theorem today_breaks_every_rule :
    (∃ s, Reachable false 1 1 s ∧ ¬ OneLiveInvoice s) ∧
    (∃ s, Reachable false 1 1 s ∧ ¬ CreditKept 1 s) ∧
    (∃ s, Reachable false 1 1 s ∧ ¬ PrepaidKept 1 s) ∧
    (∃ s, Reachable false 1 1 s ∧ ¬ ChargedOnce s) ∧
    (∃ s, Reachable false 1 1 s ∧ ¬ NotDeferredAndInvoiced s) := by
  refine ⟨⟨_, twoBills_reachable, by unfold OneLiveInvoice; decide⟩,
    ⟨_, twoBills_reachable, by unfold CreditKept; decide⟩,
    ⟨_, twoBills_reachable, by unfold PrepaidKept; decide⟩,
    ⟨_, .step (.step twoBills_reachable (.molliePaid _ 0 _ rfl rfl)) (.molliePaid _ 1 _ rfl rfl),
      by unfold ChargedOnce; decide⟩,
    ⟨_, .step (.step (.step (.step .init (.billCheck _ 0 rfl (by simp) (by simp [billed, init]) rfl))
      (.deferCheck _ 1 rfl (by simp) (by simp [billed, init, billCheck]) rfl)) (.billWrite _ 0 3 0 .created rfl))
      (.deferWrite _ 1 rfl), by unfold NotDeferredAndInvoiced billed; decide⟩⟩

end ZektorVerified.Processes.BillingMonth
