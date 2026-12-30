import ZektorVerified.Billing

/-!
# The annual prepaid balance over its life

A customer pays ten months ahead (`PrepayService`), monthly invoices draw on it with a fifth on top,
and an admin can pay the unused rest back. The balance is stored nowhere: the backend adds it up from
the invoices (`InvoicePlanner.PrepaidPoolAsync`), as here. The backend's TLA+ model of a billing month
(`verification/billing-month`) has the draw; the balance over many months, its VAT and the refund are
modelled only here, from the code (backend commit `fa9e91f`).

The backend code each step models, each under the customer lock, so one step here:

* `pays`: Mollie collected a prepayment of `amount` cents, `vat` of it VAT. Asking for one, and one
  that fails or expires, changes no balance, so neither is a step.
* `bill`: a month's invoice of `owed` cents after credit draws on the balance with `ApplyPrepay`
  (`Billing.applyPrepay` here).
* `fails`: that invoice's payment fails and nothing collects it any more.
* `release`: a failed invoice is billed again (`MonthlyBilling`). The replaced one gives back what it
  took, with its VAT and its bonus; the new one is a `bill`. The code does both in one transaction.
* `refund`: `PrepayService.RefundAsync`. It pays back the balance less the bonus months got since the
  last refund, never below zero, and its row takes the whole balance and its VAT. It refuses when
  there is no balance. A failed month from before a refund that is billed again has its bonus on a new
  invoice; since backend #592 a refund leaves out what an earlier one took for it (`takenTooMuch`).
  `fixed` is whether it does.

The numbers of payments, months and refunds are unbounded, and so are the amounts. Left out: the
refusal to bill once the customer's VAT rate has changed, how Mollie pays a refund out over several
payments, the reminder, and credit (`Processes/BillingMonth.lean`).
-/

namespace ZektorVerified.Processes.PrepayBalance

open ZektorVerified.Billing

/-- What a month's invoice took from the balance. -/
structure Month where
  applied : Nat
  vat : Nat
  bonus : Nat
  failed : Bool
  /-- Billed since the last refund (its id is above the refund's), so the next one takes its bonus. -/
  fresh : Bool
  deriving DecidableEq, Repr

/-- A refund's row: what it took from the balance, and what the customer was paid. -/
structure Refund where
  applied : Nat
  vat : Nat
  amount : Nat
  deriving DecidableEq, Repr

/-- One customer's prepayments, collected and added up, with their months and refunds. -/
structure State where
  paid : Nat
  paidVat : Nat
  months : List Month
  refunds : List Refund
  deriving DecidableEq, Repr

/-- Nothing prepaid. -/
def init : State := ⟨0, 0, [], []⟩

/-- A field added up over a list. -/
def total (f : α → Nat) (l : List α) : Nat := (l.map f).sum

/-- The balance, as `PrepaidPoolAsync` adds it up. -/
def balance (s : State) : Int := s.paid - (total Month.applied s.months + total Refund.applied s.refunds : Nat)

/-- The VAT inside the balance. -/
def balanceVat (s : State) : Int := s.paidVat - (total Month.vat s.months + total Refund.vat s.refunds : Nat)

/-- A month's bonus, if it was billed since the last refund. -/
def freshBonus (m : Month) : Nat := if m.fresh then m.bonus else 0

/-- A month's bonus, if it was billed before the last refund. -/
def oldBonus (m : Month) : Nat := if m.fresh then 0 else m.bonus

/-- What refunds kept of the balance: the bonus they took back. -/
def withheld (s : State) : Int := total Refund.applied s.refunds - total Refund.amount s.refunds

/-- What refunds took back for months whose invoice has since been replaced. -/
def takenTooMuch (s : State) : Nat := (withheld s - total oldBonus s.months).toNat

/-- What a refund takes back (`BonusSinceRefund`). -/
def bonusSinceRefund (fixed : Bool) (s : State) : Nat :=
  total freshBonus s.months - if fixed then takenTooMuch s else 0

/-- What a refund pays (`PrepayService.RefundOf`): the balance less the bonus, never below zero. -/
def refundOf (fixed : Bool) (s : State) : Nat := (balance s - bonusSinceRefund fixed s).toNat

/-- The invoice of a month of `owed` cents. -/
def billed (s : State) (owed : Nat) : Month :=
  let d := applyPrepay (balance s).toNat (balanceVat s).toNat owed
  ⟨d.applied, d.vat, d.bonus, false, true⟩

/-- A refund: the rest is paid back, and every month's bonus counts as taken back. -/
def refunded (fixed : Bool) (s : State) : State :=
  { s with months := s.months.map ({ · with fresh := false }),
           refunds := s.refunds ++ [⟨(balance s).toNat, (balanceVat s).toNat, refundOf fixed s⟩] }

/-- One step, with a refund that leaves out what earlier ones took for replaced months, or not. -/
inductive Step (fixed : Bool) : State → State → Prop
  | pays (s : State) (amount vat : Nat) : 0 < amount →
      Step fixed s { s with paid := s.paid + amount, paidVat := s.paidVat + vat }
  | bill (s : State) (owed : Nat) : Step fixed s { s with months := s.months ++ [billed s owed] }
  | fails (s : State) (k : Nat) (m : Month) : s.months[k]? = some m →
      Step fixed s { s with months := s.months.set k { m with failed := true } }
  | release (s : State) (k : Nat) (m : Month) : s.months[k]? = some m → m.failed = true →
      Step fixed s { s with months := s.months.set k ⟨0, 0, 0, true, m.fresh⟩ }
  | refund (s : State) : 0 < balance s → Step fixed s (refunded fixed s)

/-- The states reachable from nothing prepaid. -/
inductive Reachable (fixed : Bool) : State → Prop
  | init : Reachable fixed init
  | step {s t : State} : Reachable fixed s → Step fixed s t → Reachable fixed t

/-! ## Sums -/

theorem total_append (f : α → Nat) (l l' : List α) : total f (l ++ l') = total f l + total f l' := by
  simp [total]

theorem total_one (f : α → Nat) (x : α) : total f [x] = f x := by simp [total]

/-- Changing one element changes the sum by that much. -/
theorem total_set (f : α → Nat) {l : List α} {k : Nat} {x y : α} (h : l[k]? = some x) :
    total f (l.set k y) + f x = total f l + f y := by
  induction l generalizing k with
  | nil => simp at h
  | cons z l ih =>
    cases k with
    | zero => simp at h; subst h; simp [total]; omega
    | succ k => simp at h; have := ih h; simp [total] at this ⊢; omega

theorem total_map (f : β → Nat) (g : α → β) (l : List α) : total f (l.map g) = total (f ∘ g) l := by
  simp [total]

/-! ## The balance -/

/-- A draw that takes nothing takes no VAT, and one that takes all of it takes all the VAT. -/
theorem applyPrepay_vat (b v o : Nat) :
    ((applyPrepay b v o).applied = 0 → (applyPrepay b v o).vat = 0) ∧
      (0 < b → (applyPrepay b v o).applied = b → (applyPrepay b v o).vat = v) := by
  refine ⟨fun h => ?_, fun hb h => ?_⟩
  · unfold applyPrepay at h ⊢
    split
    · rfl
    · rename_i hn
      have := prepayWhole_close o
      simp [hn] at h
      omega
  · by_cases ho : 0 < o
    · exact (prepay_step b v o).2.2.2.1 ho hb h
    · have : o = 0 := by omega
      subst this
      simp [applyPrepay] at h
      omega

/-- What holds in every reachable state: the balance and its VAT never go below zero, a balance that
is used up holds no VAT, and neither does an invoice that took nothing. -/
structure Inv (s : State) : Prop where
  balance_nonneg : 0 ≤ balance s
  vat_nonneg : 0 ≤ balanceVat s
  empty : balance s = 0 → balanceVat s = 0
  months : ∀ m ∈ s.months, m.applied = 0 → m.vat = 0

theorem inv_init : Inv init :=
  ⟨by simp [balance, init, total], by simp [balanceVat, init, total],
   by simp [balance, balanceVat, init, total], by simp [init]⟩

/-- After a refund nothing is left, and no VAT in it. -/
theorem refunded_balance {fixed : Bool} {s : State} (hb : 0 ≤ balance s) (hv : 0 ≤ balanceVat s) :
    balance (refunded fixed s) = 0 ∧ balanceVat (refunded fixed s) = 0 := by
  have e1 : total Month.applied (s.months.map ({ · with fresh := false })) = total Month.applied s.months := by
    rw [total_map]; rfl
  have e2 : total Month.vat (s.months.map ({ · with fresh := false })) = total Month.vat s.months := by
    rw [total_map]; rfl
  constructor
  · simp only [balance, refunded, total_append, total_one, e1] at hb ⊢; omega
  · simp only [balanceVat, refunded, total_append, total_one, e2] at hv ⊢; omega

theorem Inv.step {fixed : Bool} {s t : State} (h : Inv s) (hst : Step fixed s t) : Inv t := by
  obtain ⟨hb, hv, he, hm⟩ := h
  cases hst with
  | pays a v ha =>
    refine ⟨?_, ?_, ?_, hm⟩ <;> simp only [balance, balanceVat] at hb hv ⊢ <;> omega
  | bill o =>
    have hs := prepay_step (balance s).toNat (balanceVat s).toNat o
    have ha := applyPrepay_vat (balance s).toNat (balanceVat s).toNat o
    simp only at hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [balance, total_append, total_one, billed] at hb hs ⊢; omega
    · simp only [balanceVat, total_append, total_one, billed] at hv hs ⊢; omega
    · have hb' : balance { s with months := s.months ++ [billed s o] } =
          balance s - (billed s o).applied := by
        simp only [balance, total_append, total_one]; omega
      have hv' : balanceVat { s with months := s.months ++ [billed s o] } =
          balanceVat s - (billed s o).vat := by
        simp only [balanceVat, total_append, total_one]; omega
      rw [hb', hv']
      simp only [billed]
      intro h0
      by_cases hz : balance s = 0
      · have := he hz
        have := hs.2.2.1
        omega
      · have := ha.2 (by omega) (by omega)
        omega
    · intro m hmem
      rcases List.mem_append.mp hmem with h1 | h1
      · exact hm m h1
      · rw [List.mem_singleton.mp h1]; exact ha.1
  | fails k m hk =>
    have h1 := total_set Month.applied (y := { m with failed := true }) hk
    have h2 := total_set Month.vat (y := { m with failed := true }) hk
    simp only at h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [balance] at hb ⊢; omega
    · simp only [balanceVat] at hv ⊢; omega
    · simp only [balance, balanceVat] at he ⊢; omega
    · intro x hx
      rcases List.mem_or_eq_of_mem_set hx with h | h
      · exact hm x h
      · subst h; exact hm m (List.mem_of_getElem? hk)
  | release k m hk hf =>
    have h1 := total_set Month.applied (y := ⟨0, 0, 0, true, m.fresh⟩) hk
    have h2 := total_set Month.vat (y := ⟨0, 0, 0, true, m.fresh⟩) hk
    have h3 := hm m (List.mem_of_getElem? hk)
    simp only at h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [balance] at hb ⊢; omega
    · simp only [balanceVat] at hv ⊢; omega
    · simp only [balance, balanceVat] at hb he ⊢; omega
    · intro x hx
      rcases List.mem_or_eq_of_mem_set hx with h | h
      · exact hm x h
      · subst h; intro _; rfl
  | refund hp =>
    have h := refunded_balance (fixed := fixed) hb hv
    refine ⟨by omega, by omega, fun _ => h.2, ?_⟩
    intro x hx
    simp only [refunded, List.mem_map] at hx
    obtain ⟨m, hmem, rfl⟩ := hx
    exact hm m hmem

theorem inv_reachable {fixed : Bool} {s : State} (h : Reachable fixed s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ hst ih => exact ih.step hst

/-! ## The rules -/

/-- **The balance is never overdrawn.** Whatever is bought, billed, billed again and refunded, neither
the balance nor the VAT inside it falls below zero. -/
theorem neverOverdrawn_invariant {fixed : Bool} {s : State} (h : Reachable fixed s) :
    0 ≤ balance s ∧ 0 ≤ balanceVat s := ⟨(inv_reachable h).1, (inv_reachable h).2⟩

/-- **The VAT of prepayments is stated once.** When the balance is used up or paid back, the months and
refunds have deducted exactly the VAT the prepayments charged, to the cent. -/
theorem vatStatedOnce_invariant {fixed : Bool} {s : State} (h : Reachable fixed s) (h0 : balance s = 0) :
    total Month.vat s.months + total Refund.vat s.refunds = s.paidVat := by
  have := (inv_reachable h).empty h0
  simp only [balanceVat] at this
  omega

/-- **A refund closes the balance.** Nothing is left after it, so a second one is refused. -/
theorem refund_closes {fixed : Bool} {s : State} (h : Reachable fixed s) :
    balance (refunded fixed s) = 0 ∧ ∀ t, Step fixed (refunded fixed s) t → t ≠ refunded fixed (refunded fixed s) := by
  have hz := (refunded_balance (fixed := fixed) (inv_reachable h).1 (inv_reachable h).2).1
  refine ⟨hz, fun t hst he => ?_⟩
  have hlen : t.refunds.length = (refunded fixed s).refunds.length + 1 := by rw [he]; simp [refunded]
  cases hst with
  | refund hp => omega
  | _ => simp at hlen

/-- Refunds pay out no more than they take from the balance. -/
def RefundsWithinTaken (s : State) : Prop := total Refund.amount s.refunds ≤ total Refund.applied s.refunds

/-- **No refund pays out money that isn't there.** All refunds together, with what months still hold,
never exceed what the customer prepaid. -/
theorem refundsWithinPaid_invariant {fixed : Bool} {s : State} (h : Reachable fixed s) :
    total Refund.amount s.refunds + total Month.applied s.months ≤ s.paid := by
  have hr : RefundsWithinTaken s := by
    induction h with
    | init => simp [RefundsWithinTaken, init, total]
    | @step s t hr hst ih =>
      cases hst with
      | refund hp =>
        simp only [RefundsWithinTaken, refunded, total_append, total_one, refundOf] at ih ⊢
        omega
      | _ => exact ih
  have hb := (inv_reachable h).1
  simp only [RefundsWithinTaken, balance] at hr hb
  omega

/-! ## The bonus a refund takes back -/

/-- A refund of `s` leaves refunds having taken back no more bonus than the months have, unless they had
already before it. -/
def BonusTakenOnce (fixed : Bool) (s : State) : Prop :=
  withheld (refunded fixed s) ≤ max (withheld s) (total Month.bonus s.months)

theorem bonus_split (l : List Month) : total Month.bonus l = total freshBonus l + total oldBonus l := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases hf : m.fresh <;> simp [freshBonus, oldBonus, hf] <;> omega

/-- **Each bonus is taken back at most once** (since backend #592): in any state, a refund takes back
only bonus that months have and no refund took before, also when a failed month from before a refund was
billed again. -/
theorem bonusTakenOnce (s : State) : BonusTakenOnce true s := by
  have hs := bonus_split s.months
  simp only [BonusTakenOnce, withheld, refunded, total_append, total_one, refundOf, bonusSinceRefund,
    takenTooMuch, ite_true]
  omega

/-- **The fix changes no other refund**: while refunds took no more than the months they were for still
have, the refund pays the same with it. -/
theorem refund_same {s : State} (h : withheld s ≤ total oldBonus s.months) :
    refundOf true s = refundOf false s := by
  have : takenTooMuch s = 0 := by unfold takenTooMuch; omega
  simp [refundOf, bonusSinceRefund, this]

/-- The state before the last refund of `bonusTakenOnce_breaks_beforeFix`: €10 prepaid, all of it drawn by
a month of €23.80 with €2 of bonus, whose remainder failed; €100 more, paid back less the €2; the month
billed again, with €2 of bonus again; €100 more. -/
def billedAgain : State :=
  { paid := 21000, paidVat := 0, refunds := [⟨10000, 0, 9800⟩],
    months := [⟨0, 0, 0, true, false⟩, ⟨1000, 0, 200, false, true⟩] }

/-- That state is reached, with the fix and without: the first refund is the same. -/
theorem billedAgain_reachable (fixed : Bool) : Reachable fixed billedAgain := by
  have r1 : Reachable fixed ⟨1000, 0, [], []⟩ := .step .init (.pays _ 1000 0 (by decide))
  have r2 : Reachable fixed ⟨1000, 0, [⟨1000, 0, 200, false, true⟩], []⟩ := .step r1 (.bill _ 2380)
  have r3 : Reachable fixed ⟨1000, 0, [⟨1000, 0, 200, true, true⟩], []⟩ :=
    .step r2 (.fails _ 0 ⟨1000, 0, 200, false, true⟩ rfl)
  have r4 : Reachable fixed ⟨11000, 0, [⟨1000, 0, 200, true, true⟩], []⟩ :=
    .step r3 (.pays _ 10000 0 (by decide))
  have r5 : Reachable fixed ⟨11000, 0, [⟨1000, 0, 200, true, false⟩], [⟨10000, 0, 9800⟩]⟩ := by
    have := Reachable.step r4 (.refund _ (by decide)); cases fixed <;> exact this
  have r6 : Reachable fixed ⟨11000, 0, [⟨0, 0, 0, true, false⟩], [⟨10000, 0, 9800⟩]⟩ :=
    .step r5 (.release _ 0 ⟨1000, 0, 200, true, false⟩ rfl rfl)
  have r7 : Reachable fixed
      ⟨11000, 0, [⟨0, 0, 0, true, false⟩, ⟨1000, 0, 200, false, true⟩], [⟨10000, 0, 9800⟩]⟩ :=
    .step r6 (.bill _ 2380)
  exact .step r7 (.pays _ 10000 0 (by decide))

/-- **Before the fix, a refund could take the same bonus back twice.** The new invoice of a month billed
again has the bonus anew and counts as billed since the refund, so the next refund took it again: €98
paid back of €100, €4 kept for a month whose bonus is €2. With the fix the refund pays €100. -/
theorem bonusTakenOnce_breaks_beforeFix :
    ∃ s, Reachable false s ∧ ¬ BonusTakenOnce false s ∧ refundOf false s = 9800 ∧
      refundOf true s = 10000 :=
  ⟨billedAgain, billedAgain_reachable false, by unfold BonusTakenOnce; decide, by decide, by decide⟩

end ZektorVerified.Processes.PrepayBalance
