import ZektorVerified.Processes.BillingDeferrals

/-!
# Deferred months and dunning: the money rules

`MonthAccounted`, `PaidOnce`, `CreditKept` and `DeferralBillable` of
`verification/billing-deferrals`, for the model in `BillingDeferrals.lean`, in every reachable
state, for any number of months, invoices and payments.

They rest on one invariant (`MInv`). Its centre is `dead`: of two invoices that hold a common month,
the older one is failed, collected by no dunning case, holds no credit, and every payment for it
failed. A new bill keeps it because the invoice it saves holds no month of an invoice that counts,
and every failed invoice whose months it holds is one it replaces (or was replaced before).
-/

namespace ZektorVerified.Processes.BillingDeferrals

open ZektorVerified.Billing

/-! ## Reading the state -/

/-- Invoice `i` exists when `i` is at least 1 and in the list. -/
theorem inv?_eq_some {s : State} {i : Nat} {v : Invoice} :
    inv? s i = some v ↔ 0 < i ∧ s.invoices[i - 1]? = some v := by
  unfold inv?; split <;> simp_all <;> omega

/-- An invoice's number is between 1 and the number of invoices. -/
theorem inv?_lt {s : State} {i : Nat} {v : Invoice} (h : inv? s i = some v) :
    0 < i ∧ i ≤ s.invoices.length := by
  rw [inv?_eq_some] at h
  have := (List.getElem?_eq_some_iff.1 h.2).1
  omega

/-- Payment `p` exists when `p` is at least 1 and in the list. -/
theorem pay?_eq_some {s : State} {p : Nat} {q : Payment} :
    pay? s p = some q ↔ 0 < p ∧ s.payments[p - 1]? = some q := by
  unfold pay?; split <;> simp_all <;> omega

/-- A payment's number is between 1 and the number of payments. -/
theorem pay?_lt {s : State} {p : Nat} {q : Payment} (h : pay? s p = some q) :
    0 < p ∧ p ≤ s.payments.length := by
  rw [pay?_eq_some] at h
  have := (List.getElem?_eq_some_iff.1 h.2).1
  omega

/-- The numbered invoices are exactly the invoices with their numbers. -/
theorem mem_numbered {s : State} {i : Nat} {v : Invoice} :
    (i, v) ∈ numbered s ↔ inv? s i = some v := by
  simp only [numbered, List.mem_map, Prod.exists, Prod.mk.injEq, inv?_eq_some]
  constructor
  · rintro ⟨w, k, hk, rfl, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hk
    simpa using hk
  · rintro ⟨hi, hv⟩
    exact ⟨v, i - 1, by rw [List.mem_zipIdx_iff_getElem?]; simpa using hv, by omega, rfl⟩

/-- A month is billed when an invoice that counts holds it. -/
theorem existing_iff {s : State} {m : Nat} :
    existing s m = true ↔ ∃ i v, inv? s i = some v ∧ v.covers m = true ∧ live s i v = true := by
  simp only [existing, List.any_eq_true, Prod.exists, Bool.and_eq_true, mem_numbered]

/-- An invoice is uncollected when it failed and no case collects it. -/
theorem uncollected_iff {s : State} {i : Nat} :
    uncollected s i = true ↔ ∃ v, inv? s i = some v ∧ v.status = .failed ∧ s.openCase ≠ i := by
  unfold uncollected
  split
  · rename_i v hv; simp [hv]
  · rename_i hv; simp [hv]

/-- An invoice does not count exactly when it failed and no case collects it. -/
theorem live_eq_false {s : State} {i : Nat} {v : Invoice} :
    live s i v = false ↔ v.status = .failed ∧ s.openCase ≠ i := by
  unfold live
  cases h : v.status <;> simp

/-- A deferral is open when the month is deferred and on no invoice, or on one nothing collects. -/
theorem openDeferral_iff {s : State} {d : Nat} :
    openDeferral s d = true ↔ s.deferred d ≠ .no ∧ (s.defInv d = 0 ∨ uncollected s (s.defInv d) = true) := by
  simp [openDeferral]

/-- The deferrals a bill of `m` takes: open, before `m`, with no billed month after them. -/
theorem mem_openDefs {s : State} {m d : Nat} :
    d ∈ openDefs s m ↔ d < m ∧ openDeferral s d = true ∧ ∀ k, d < k → k < m → existing s k = false := by
  simp only [openDefs, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, decide_eq_true_eq, not_and, Bool.not_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun k hdk hkm => h3 k hkm hdk⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun k hkm hdk => h3 k hdk hkm⟩

/-- The invoices a bill of `m` replaces: failed ones that hold `m` or a deferral it takes. -/
theorem mem_replaced {s : State} {m i : Nat} {D : List Nat} :
    i ∈ replaced s m D ↔ ∃ v, inv? s i = some v ∧ v.status = .failed ∧
      (v.covers m = true ∨ ∃ d ∈ D, s.defInv d = i) := by
  simp only [replaced, List.mem_map, List.mem_filter, Prod.exists, mem_numbered, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨j, v, ⟨hv, hs, hc⟩, rfl⟩; exact ⟨v, hv, hs, hc⟩
  · rintro ⟨v, hv, hs, hc⟩; exact ⟨i, v, ⟨hv, hs, hc⟩, rfl⟩

/-- Mollie's payments for invoice `i` that have not failed. -/
theorem mem_lostPays {s : State} {i p : Nat} :
    p ∈ lostPays s i ↔ ∃ q, pay? s p = some q ∧ q.inv = i ∧ q.st ≠ .failed := by
  simp only [lostPays, List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, h⟩
    split at h
    · rename_i q hq; simp at h; exact ⟨q, hq, h.1, h.2⟩
    · simp at h
  · rintro ⟨q, hq, hi, hst⟩
    have := pay?_lt hq
    refine ⟨⟨p - 1, by omega, by omega⟩, ?_⟩
    rw [hq]; simp [hi, hst]

/-- Lost invoices: replaced, for money, following no payment, with a payment at Mollie. -/
theorem mem_lost {s : State} {R : List Nat} {i : Nat} :
    i ∈ lost s R ↔ i ∈ R ∧ ∃ v, inv? s i = some v ∧ v.pay = 0 ∧ v.amount ≠ 0 ∧ lostPays s i ≠ [] := by
  simp only [lost, List.mem_filter]
  constructor
  · rintro ⟨hR, h⟩
    split at h
    · rename_i v hv; simp at h; exact ⟨hR, v, hv, h.1.1, h.1.2, h.2⟩
    · simp at h
  · rintro ⟨hR, v, hv, h1, h2, h3⟩
    refine ⟨hR, ?_⟩
    rw [hv]; simp [h1, h2, h3]

/-- An invoice is replaced by a newer one when a later invoice holds one of its months. -/
theorem replacedByNewer_iff {s : State} {i : Nat} :
    replacedByNewer s i = true ↔ ∃ v j w, inv? s i = some v ∧ inv? s j = some w ∧ i < j ∧
      w.first ≤ v.last ∧ v.first ≤ w.last := by
  unfold replacedByNewer
  split
  · rename_i v hv
    simp only [List.any_eq_true, Prod.exists, mem_numbered, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, w, hw, ⟨hij, h1⟩, h2⟩; exact ⟨v, j, w, hv, hw, hij, h1, h2⟩
    · rintro ⟨v', j, w, hv', hw, hij, h1, h2⟩
      rw [hv] at hv'; cases hv'
      exact ⟨j, w, hw, ⟨hij, h1⟩, h2⟩
  · rename_i hv; simp [hv]

/-- A month is on a failed invoice when a failed invoice holds it. -/
theorem failedHere_iff {s : State} {m : Nat} :
    failedHere s m = true ↔ ∃ i v, inv? s i = some v ∧ v.covers m = true ∧ v.status = .failed := by
  simp only [failedHere, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, hc, hs⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hv
    exact ⟨k + 1, v, by rw [inv?_eq_some]; simpa using hk, hc, hs⟩
  · rintro ⟨i, v, hv, hc, hs⟩
    rw [inv?_eq_some] at hv
    exact ⟨v, List.mem_of_getElem? hv.2, hc, hs⟩

/-- "Bill X first" is silent when every month with usage after the first deferral is one the bill takes. -/
theorem gap_eq_nil {P : Params} {m : Nat} {D : List Nat} :
    gap P m D = [] ↔ ∀ k, k < m → (∃ d ∈ D, d < k) → k ∉ D → P.amt k = 0 := by
  simp only [gap, List.filter_eq_nil_iff, List.mem_range]
  constructor
  · intro h k hk hd hn
    have := h k hk
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      bne_iff_ne, ne_eq, not_and, Classical.not_not] at this
    exact this ⟨hd, by simpa using hn⟩
  · intro h k hk hc
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at hc
    exact hc.2 (h k hk hc.1.1 (by simpa using hc.1.2))

/-- The invoice the webhook finds follows the payment. -/
theorem find?_some {s : State} {p i : Nat} {v : Invoice}
    (h : (numbered s).find? (fun (_, w) => w.pay == p) = some (i, v)) :
    inv? s i = some v ∧ v.pay = p := by
  have hm := mem_numbered.1 (List.mem_of_find?_eq_some h)
  have hp := List.find?_some h
  simp at hp
  exact ⟨hm, hp⟩

/-- When the webhook finds no invoice, none follows the payment. -/
theorem find?_none {s : State} {p : Nat}
    (h : (numbered s).find? (fun (_, w) => w.pay == p) = none) :
    ∀ i v, inv? s i = some v → v.pay ≠ p := by
  intro i v hv hp
  rw [List.find?_eq_none] at h
  exact h (i, v) (mem_numbered.2 hv) (by simp [hp])

/-- The `k`-th numbered invoice is invoice `k + 1`. -/
theorem numbered_getElem? (s : State) (k : Nat) :
    (numbered s)[k]? = s.invoices[k]?.map fun v => (k + 1, v) := by
  simp only [numbered, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases s.invoices[k]? <;> simp

/-- There are as many numbered invoices as invoices. -/
theorem length_numbered (s : State) : (numbered s).length = s.invoices.length := by
  simp [numbered]

/-- Invoice `j` after every invoice was changed by `f`, as `adopt` and `invoice` change them. -/
theorem inv?_mapNumbered {s t : State} (f : Nat × Invoice → Invoice)
    (h : t.invoices = (numbered s).map f) (j : Nat) :
    inv? t j = (inv? s j).map fun v => f (j, v) := by
  unfold inv?
  split
  · rfl
  · rename_i hj
    rw [h, List.getElem?_map, numbered_getElem?]
    have e : j - 1 + 1 = j := by omega
    rw [e]
    cases s.invoices[j - 1]? <;> rfl

/-- Invoice `j` after invoice `i` is changed to `v'`. -/
theorem inv?_setInv {s t : State} {i : Nat} {v v' : Invoice} (hi : inv? s i = some v)
    (h : t.invoices = setInv s i v') (j : Nat) :
    inv? t j = if j = i then some v' else inv? s j := by
  have hlt := inv?_lt hi
  by_cases e : j = i
  · subst e
    have h0 : ¬ j = 0 := by omega
    have h1 : j - 1 < s.invoices.length := by omega
    unfold inv?
    simp only [h0, h1, h, setInv, List.getElem?_set, ↓reduceIte]
  · unfold inv?
    by_cases h0 : j = 0
    · subst h0; simp; omega
    · have h1 : ¬ i - 1 = j - 1 := by omega
      simp only [h0, e, h1, h, setInv, List.getElem?_set, ↓reduceIte]

/-- Payment `p` after one is added. -/
theorem pay?_append {s t : State} {x : Payment} (h : t.payments = s.payments ++ [x]) (p : Nat) :
    pay? t p = if p = s.payments.length + 1 then some x else pay? s p := by
  unfold pay?
  by_cases e : p = s.payments.length + 1
  · subst e
    simp only [h, Nat.add_sub_cancel, List.getElem?_concat_length, ↓reduceIte, Nat.add_one_ne_zero]
  · by_cases h0 : p = 0
    · simp [h0]
    · simp only [e, h0, h, List.getElem?_append, ↓reduceIte]
      split
      · rfl
      · have h1 : s.payments[p - 1]? = none := List.getElem?_eq_none (by omega)
        have h2 : [x][p - 1 - s.payments.length]? = none :=
          List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
        rw [h1, h2]

/-- Payment `p'` after payment `p` is changed to `q'`. -/
theorem pay?_set {s t : State} {p : Nat} {q q' : Payment} (hp : pay? s p = some q)
    (h : t.payments = s.payments.set (p - 1) q') (p' : Nat) :
    pay? t p' = if p' = p then some q' else pay? s p' := by
  have hlt := pay?_lt hp
  unfold pay?
  by_cases e : p' = p
  · subst e
    have h0 : ¬ p' = 0 := by omega
    have h1 : p' - 1 < s.payments.length := by omega
    simp only [h0, h1, h, List.getElem?_set, ↓reduceIte]
  · by_cases h0 : p' = 0
    · subst h0; simp; omega
    · have h1 : ¬ p - 1 = p' - 1 := by omega
      simp only [h0, e, h1, h, List.getElem?_set, ↓reduceIte]

/-! ## The invariant -/

/-- Two invoices hold a common month. -/
def overlaps (v w : Invoice) : Prop := w.first ≤ v.last ∧ v.first ≤ w.last

/-- An invoice another one replaced: failed, collected by no case, holding no credit, and every
payment for it failed. -/
def Dead (s : State) (i : Nat) (v : Invoice) : Prop :=
  v.status = .failed ∧ s.openCase ≠ i ∧ v.credit = 0 ∧
    ∀ p q, pay? s p = some q → q.inv = i → q.st = .failed

/-- The credit on all invoices. -/
def creditSum (s : State) : Nat := (s.invoices.map Invoice.credit).sum

/-- What every reachable state satisfies. -/
structure MInv (P : Params) (c : Int) (s : State) : Prop where
  /-- An invoice covers finished months, and its first has something to bill. -/
  range : ∀ i v, inv? s i = some v → v.first ≤ v.last ∧ v.last < s.now ∧ P.amt v.first ≠ 0
  /-- A deferred month is finished and has something to bill. -/
  defMonth : ∀ d, s.deferred d ≠ .no → d < s.now ∧ P.amt d ≠ 0
  /-- A month not deferred was billed on no invoice as a deferral. -/
  noDef : ∀ d, s.deferred d = .no → s.defInv d = 0
  /-- A deferred month no invoice took is on no invoice. -/
  defNone : ∀ d, s.deferred d ≠ .no → s.defInv d = 0 → ∀ i v, inv? s i = some v → v.covers d = false
  /-- A deferred month an invoice took is on it ... -/
  defSome : ∀ d, s.deferred d ≠ .no → s.defInv d ≠ 0 → ∃ v, inv? s (s.defInv d) = some v ∧ v.covers d = true
  /-- ... and that invoice is the newest that holds it. -/
  defNewest : ∀ d, s.deferred d ≠ .no → ∀ i v, inv? s i = some v → v.covers d = true → i ≤ s.defInv d
  /-- Of two invoices that hold a common month, the older is dead. -/
  dead : ∀ i v j w, inv? s i = some v → inv? s j = some w → i < j → overlaps v w → Dead s i v
  /-- A payment names an invoice. -/
  payInv : ∀ p q, pay? s p = some q → ∃ v, inv? s q.inv = some v
  /-- A payment that has not failed is the one its invoice follows, if it follows one. -/
  followed : ∀ p q v, pay? s p = some q → q.st ≠ .failed → inv? s q.inv = some v → v.pay ≠ 0 →
    v.pay = p
  /-- An invoice that follows no payment has at most one. -/
  onlyPay : ∀ p q p' q' v, pay? s p = some q → pay? s p' = some q' → q.inv = q'.inv →
    inv? s q.inv = some v → v.pay = 0 → p = p'
  /-- The payment an invoice follows names it. -/
  payOf : ∀ i v, inv? s i = some v → v.pay ≠ 0 → ∃ q, pay? s v.pay = some q ∧ q.inv = i
  /-- A failed invoice's payment failed. -/
  failedPay : ∀ i v q, inv? s i = some v → v.status = .failed → pay? s v.pay = some q → q.st = .failed
  /-- The invoice a case collects has a payment and something to charge. -/
  caseInv : s.openCase ≠ 0 → ∃ v, inv? s s.openCase = some v ∧ v.pay ≠ 0 ∧ v.amount ≠ 0
  /-- An invoice with nothing to charge was paid by credit, and has no payment. -/
  zeroAmount : ∀ i v, inv? s i = some v → v.amount = 0 →
    v.status = .paid ∧ v.pay = 0 ∧ ∀ p q, pay? s p = some q → q.inv ≠ i
  /-- Credit is moved, never made or lost: the account plus all invoices hold what it started with. -/
  sum : s.credit + creditSum s = c

/-! ## What follows from it -/

/-- A dead invoice does not count. -/
theorem Dead.not_live {s : State} {i : Nat} {v : Invoice} (h : Dead s i v) : live s i v = false :=
  live_eq_false.2 ⟨h.1, h.2.1⟩

/-- Two invoices that hold the same month overlap. -/
theorem overlaps_of_covers {v w : Invoice} {m : Nat} (hv : v.covers m = true) (hw : w.covers m = true) :
    overlaps v w := by
  simp [Invoice.covers] at hv hw; exact ⟨by omega, by omega⟩

/-- Overlap is symmetric. -/
theorem overlaps_comm {v w : Invoice} : overlaps v w ↔ overlaps w v := by
  unfold overlaps; omega

/-- Two different invoices that hold a common month are not both live. -/
theorem MInv.not_both_live {P : Params} {c : Int} {s : State} (h : MInv P c s) {i j : Nat} {v w : Invoice}
    (hv : inv? s i = some v) (hw : inv? s j = some w) (hij : i ≠ j) (ho : overlaps v w)
    (hl : live s i v = true) : live s j w = false := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact absurd hl (by rw [(h.dead i v j w hv hw hlt ho).not_live]; simp)
  · exact (h.dead j w i v hw hv hlt (overlaps_comm.1 ho)).not_live

/-- An open deferral's month is on no invoice that counts. -/
theorem MInv.open_not_live {P : Params} {c : Int} {s : State} (h : MInv P c s) {d i : Nat} {v : Invoice}
    (hd : openDeferral s d = true) (hv : inv? s i = some v) (hc : v.covers d = true) :
    live s i v = false := by
  rw [openDeferral_iff] at hd
  obtain ⟨hdef, h0 | hu⟩ := hd
  · rw [h.defNone d hdef h0 i v hv] at hc; cases hc
  · obtain ⟨w, hw, hfail, hcase⟩ := uncollected_iff.1 hu
    have hne : s.defInv d ≠ 0 := by intro e; rw [e] at hw; simp [inv?] at hw
    have hle := h.defNewest d hdef i v hv hc
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨w', hw', hcw⟩ := h.defSome d hdef hne
      exact (h.dead i v _ w' hv hw' hlt (overlaps_of_covers hc hcw)).not_live
    · subst heq; rw [hv] at hw; cases hw
      exact live_eq_false.2 ⟨hfail, hcase⟩

/-- When a month is not billed, no invoice that holds it counts. -/
theorem not_live_of_existing {s : State} {k i : Nat} {v : Invoice} (hk : existing s k = false)
    (hv : inv? s i = some v) (hc : v.covers k = true) : live s i v = false := by
  cases hl : live s i v
  · rfl
  · have := existing_iff.2 ⟨i, v, hv, hc, hl⟩
    rw [hk] at this; cases this

/-- A deferred month an invoice holds: the invoice is dead, or the month was billed on it. -/
theorem MInv.dead_or_defInv {P : Params} {c : Int} {s : State} (h : MInv P c s) {d i : Nat} {v : Invoice}
    (hd : s.deferred d ≠ .no) (hv : inv? s i = some v) (hc : v.covers d = true) :
    Dead s i v ∨ s.defInv d = i := by
  have hle := h.defNewest d hd i v hv hc
  have hne : s.defInv d ≠ 0 := by
    intro e; rw [h.defNone d hd e i v hv] at hc; cases hc
  obtain ⟨w, hw, hcw⟩ := h.defSome d hd hne
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact .inl (h.dead i v _ w hv hw hlt (overlaps_of_covers hc hcw))
  · exact .inr heq.symm

/-- Every payment for a replaced invoice failed: a bill that invoices has adopted the others. -/
theorem MInv.replaced_paysFailed {P : Params} {c : Int} {s : State} (h : MInv P c s) {R : List Nat}
    (hR : ∀ i ∈ R, ∃ v, inv? s i = some v ∧ v.status = .failed) (hlost : lost s R = [])
    {i : Nat} (hi : i ∈ R) : ∀ p q, pay? s p = some q → q.inv = i → q.st = .failed := by
  intro p q hq hqi
  obtain ⟨v, hv, hf⟩ := hR i hi
  cases hst : q.st with
  | failed => rfl
  | _ =>
    exfalso
    have hnf : q.st ≠ .failed := by rw [hst]; simp
    by_cases hp0 : v.pay = 0
    · by_cases ha : v.amount = 0
      · have := (h.zeroAmount i v hv ha).1; rw [hf] at this; cases this
      · have hl : i ∈ lost s R := mem_lost.2 ⟨hi, v, hv, hp0, ha, by
          intro e; have := mem_lostPays.2 ⟨q, hq, hqi, hnf⟩; rw [e] at this; cases this⟩
        rw [hlost] at hl; cases hl
    · have e := h.followed p q v hq hnf (hqi ▸ hv) hp0
      have := h.failedPay i v q hv hf (e ▸ hq)
      exact hnf this

/-- A dead invoice stays dead when its status, case and payments stay and its credit stays or goes to zero. -/
theorem Dead.transfer {s t : State} {i : Nat} {v v' : Invoice} (h : Dead s i v)
    (hst : v'.status = v.status) (hc : v'.credit = 0 ∨ v'.credit = v.credit)
    (ho : t.openCase = s.openCase)
    (hp : ∀ p q, pay? t p = some q → q.inv = i → pay? s p = some q) : Dead t i v' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [hst]; exact h1, by rw [ho]; exact h2, ?_, fun p q hq hi => h4 p q (hp p q hq hi) hi⟩
  rcases hc with hc | hc <;> omega

/-! ## A bill that invoices -/

/-- The deferrals a bill takes are in month order. -/
theorem openDefs_sorted (s : State) (m : Nat) : (openDefs s m).Pairwise (· < ·) := by
  unfold openDefs; exact List.pairwise_lt_range.filter _

/-- The invoice's first month: `m` when it takes no deferral, else the first deferral it takes. -/
theorem headD_openDefs (s : State) (m : Nat) :
    ((openDefs s m).headD m = m ∧ openDefs s m = []) ∨
    ((openDefs s m).headD m ∈ openDefs s m ∧ ∀ d ∈ openDefs s m, (openDefs s m).headD m ≤ d) := by
  have hp := openDefs_sorted s m
  cases h : openDefs s m with
  | nil => left; simp
  | cons d0 T =>
    right
    rw [h] at hp
    refine ⟨by simp, fun d hd => ?_⟩
    simp only [List.headD_cons]
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.1 hp).1 d hd)

/-- Dropping the numbers gives back the invoices. -/
theorem numbered_map_snd (s : State) : (numbered s).map Prod.snd = s.invoices := by
  simp only [numbered, List.map_map]
  exact List.zipIdx_map_fst 0 s.invoices

/-- A sum splits into the part a filter keeps and the rest. -/
theorem sum_split {α : Type} (L : List α) (g : α → Bool) (f : α → Nat) :
    (L.map fun x => if g x then 0 else f x).sum + ((L.filter g).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => cases h : g x <;> simp [h] <;> omega

/-- An invoice a bill replaces gives its credit back. -/
def zeroR (R : List Nat) (x : Nat × Invoice) : Invoice :=
  if R.contains x.1 then { x.2 with credit := 0 } else x.2

/-- Giving credit back keeps an invoice's first month. -/
@[simp] theorem zeroR_first (R : List Nat) (x : Nat × Invoice) : (zeroR R x).first = x.2.first := by
  unfold zeroR; split <;> rfl
/-- Giving credit back keeps an invoice's last month. -/
@[simp] theorem zeroR_last (R : List Nat) (x : Nat × Invoice) : (zeroR R x).last = x.2.last := by
  unfold zeroR; split <;> rfl
/-- Giving credit back keeps an invoice's amount. -/
@[simp] theorem zeroR_amount (R : List Nat) (x : Nat × Invoice) : (zeroR R x).amount = x.2.amount := by
  unfold zeroR; split <;> rfl
/-- Giving credit back keeps an invoice's status. -/
@[simp] theorem zeroR_status (R : List Nat) (x : Nat × Invoice) : (zeroR R x).status = x.2.status := by
  unfold zeroR; split <;> rfl
/-- Giving credit back keeps an invoice's payment. -/
@[simp] theorem zeroR_pay (R : List Nat) (x : Nat × Invoice) : (zeroR R x).pay = x.2.pay := by
  unfold zeroR; split <;> rfl
/-- Giving credit back keeps the months an invoice holds. -/
@[simp] theorem zeroR_covers (R : List Nat) (x : Nat × Invoice) (k : Nat) :
    (zeroR R x).covers k = x.2.covers k := by
  simp [Invoice.covers]
/-- Giving credit back zeroes the credit of replaced invoices only. -/
theorem zeroR_credit (R : List Nat) (x : Nat × Invoice) :
    (zeroR R x).credit = if R.contains x.1 then 0 else x.2.credit := by
  unfold zeroR; split <;> rfl

/-- The credit on the invoices after a bill replaces `R`, plus what `R` held, is what they held. -/
theorem creditSum_zeroR (s : State) (m : Nat) (D : List Nat) :
    (((numbered s).map (zeroR (replaced s m D))).map Invoice.credit).sum
      + creditOf s (replaced s m D) = creditSum s := by
  let g : Nat × Invoice → Bool := fun x =>
    x.2.status = .failed && (x.2.covers m || D.any fun d => s.defInv d == x.1)
  have hR : replaced s m D = ((numbered s).filter g).map (·.1) := rfl
  have h1 : ((numbered s).map (zeroR (replaced s m D))).map Invoice.credit =
      (numbered s).map fun x => if g x then 0 else x.2.credit := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨i, v⟩ hx
    simp only [Function.comp_apply, zeroR_credit]
    have : (replaced s m D).contains i = g (i, v) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, hR, List.mem_map]
      constructor
      · rintro ⟨⟨j, w⟩, hj, rfl⟩
        have hw := mem_numbered.1 (List.mem_filter.1 hj).1
        have hv := mem_numbered.1 hx
        rw [hv] at hw; cases hw
        exact (List.mem_filter.1 hj).2
      · intro hg; exact ⟨(i, v), List.mem_filter.2 ⟨hx, hg⟩, rfl⟩
    rw [this]
  have h2 : creditOf s (replaced s m D) = (((numbered s).filter g).map fun x => x.2.credit).sum := by
    unfold creditOf; rw [hR, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨i, v⟩ hx
    simp [mem_numbered.1 (List.mem_filter.1 hx).1]
  rw [h1, h2, sum_split, creditSum, ← numbered_map_snd, List.map_map]
  rfl

/-- What the credit split comes to, as `invoice` computes it. -/
def billCredit (P : Params) (s : State) (m : Nat) (D R : List Nat) : Nat × Nat × Int :=
  applyCredit (s.credit + creditOf s R) (P.amt m + amtOf P D)

/-- What a bill that invoices does: it appends one invoice, adds at most one payment for it, and moves credit. -/
theorem invoice_shape (P : Params) (s : State) (m : Nat) (D R : List Nat) (o : Outcome) :
    ∃ st p x, (invoice P s m D R o).invoices = (numbered s).map (zeroR R) ++
        [⟨D.headD m, m, (billCredit P s m D R).2.1, (billCredit P s m D R).1, st, p⟩] ∧
      (invoice P s m D R o).payments = s.payments ++ x ∧
      (invoice P s m D R o).credit = (billCredit P s m D R).2.2 ∧
      (invoice P s m D R o).now = s.now ∧
      (invoice P s m D R o).deferred = s.deferred ∧
      (invoice P s m D R o).openCase = s.openCase ∧
      (invoice P s m D R o).defInv = (fun d => if D.contains d || (d == m && s.deferred m != Deferral.no)
        then s.invoices.length + 1 else s.defInv d) ∧
      (x = [] ∨ x = [⟨s.invoices.length + 1, .open⟩]) ∧
      (p ≠ 0 → p = s.payments.length + 1 ∧ x = [⟨s.invoices.length + 1, .open⟩]) ∧
      (st = .failed → p = 0) ∧
      ((billCredit P s m D R).2.1 = 0 → st = .paid ∧ p = 0 ∧ x = []) := by
  unfold invoice billCredit
  dsimp only
  split
  · exact ⟨.paid, 0, [], rfl, by simp, rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp⟩
  · rename_i h
    cases o
    · exact ⟨.pending, s.payments.length + 1, [⟨s.invoices.length + 1, .open⟩], rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, by simp, by simp, by simp, fun e => absurd e h⟩
    · exact ⟨.failed, 0, [], rfl, by simp, rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp,
        fun e => absurd e h⟩
    · exact ⟨.failed, 0, [⟨s.invoices.length + 1, .open⟩], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp,
        by simp, by simp, fun e => absurd e h⟩
    · exact ⟨.pending, 0, [⟨s.invoices.length + 1, .open⟩], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp,
        by simp, by simp, fun e => absurd e h⟩

/-- Invoice `j` after a bill adds `w` and changes the others by `f`. -/
theorem inv?_appendNew {s t : State} (f : Nat × Invoice → Invoice) (w : Invoice)
    (h : t.invoices = (numbered s).map f ++ [w]) (j : Nat) :
    inv? t j = if j = s.invoices.length + 1 then some w else (inv? s j).map fun v => f (j, v) := by
  unfold inv?
  by_cases e : j = s.invoices.length + 1
  · subst e
    simp only [Nat.add_one_ne_zero, ↓reduceIte, h, Nat.add_sub_cancel]
    rw [show s.invoices.length = ((numbered s).map f).length by simp [length_numbered]]
    exact List.getElem?_concat_length
  · simp only [e, ↓reduceIte]
    split
    · rfl
    · rename_i h0
      rw [h, List.getElem?_append]
      simp only [List.length_map, length_numbered]
      split
      · rw [List.getElem?_map, numbered_getElem?]
        have e' : j - 1 + 1 = j := by omega
        rw [e']; cases s.invoices[j - 1]? <;> rfl
      · have h1 : s.invoices[j - 1]? = none := List.getElem?_eq_none (by omega)
        have h2 : [w][j - 1 - s.invoices.length]? = none :=
          List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
        rw [h1, h2]; rfl

/-- Payment `p` after a bill adds `x`, none or one. -/
theorem pay?_appendNew {s t : State} {x : List Payment} {y : Payment}
    (h : t.payments = s.payments ++ x) (hx : x = [] ∨ x = [y]) (p : Nat) (q : Payment) :
    pay? t p = some q ↔ pay? s p = some q ∨ (p = s.payments.length + 1 ∧ x = [y] ∧ q = y) := by
  rcases hx with rfl | rfl
  · have : pay? t p = pay? s p := by unfold pay?; rw [h, List.append_nil]
    rw [this]; simp
  · rw [pay?_append h]
    by_cases e : p = s.payments.length + 1
    · subst e
      have : pay? s (s.payments.length + 1) = none := by
        unfold pay?; simp
      simp [this, eq_comm]
    · simp [e]

/-- A bill that invoices month `m` keeps the invariant. The new invoice holds no month of an invoice
that counts, so every invoice it overlaps is failed and collected by no case; each of those is dead
already, or one it replaces: its credit comes back, and every payment for it failed (any other
would have been adopted). -/
theorem MInv.invoiceStep {P : Params} {c : Int} {s t : State} {m : Nat} {new : Invoice}
    {x : List Payment}
    (h : MInv P c s) (hm : m < s.now) (hex : existing s m = false)
    (hlost : lost s (replaced s m (openDefs s m)) = [])
    (hpos : 0 < P.amt m + amtOf P (openDefs s m)) (hgap : gap P m (openDefs s m) = [])
    (hfirst : new.first = (openDefs s m).headD m) (hlast : new.last = m)
    (hamt : new.amount = (billCredit P s m (openDefs s m) (replaced s m (openDefs s m))).2.1)
    (hcred : new.credit = (billCredit P s m (openDefs s m) (replaced s m (openDefs s m))).1)
    (hinv : t.invoices = (numbered s).map (zeroR (replaced s m (openDefs s m))) ++ [new])
    (hpay : t.payments = s.payments ++ x)
    (hcr : t.credit = (billCredit P s m (openDefs s m) (replaced s m (openDefs s m))).2.2)
    (hnow : t.now = s.now) (hdef : t.deferred = s.deferred) (hcase : t.openCase = s.openCase)
    (hdi : t.defInv = fun d => if (openDefs s m).contains d || (d == m && s.deferred m != Deferral.no)
        then s.invoices.length + 1 else s.defInv d)
    (hx : x = [] ∨ x = [⟨s.invoices.length + 1, .open⟩])
    (hp : new.pay ≠ 0 → new.pay = s.payments.length + 1 ∧ x = [⟨s.invoices.length + 1, .open⟩])
    (hfail : new.status = .failed → new.pay = 0)
    (hzero : new.amount = 0 → new.status = .paid ∧ new.pay = 0 ∧ x = []) :
    MInv P c t := by
  -- Names for what the bill reads.
  generalize hD : openDefs s m = D at *
  generalize hR : replaced s m D = R at *
  generalize hF : D.headD m = first at *
  have hDm : ∀ d ∈ D, d < m ∧ openDeferral s d = true ∧ ∀ k, d < k → k < m → existing s k = false := by
    intro d hd; rw [← hD] at hd; exact mem_openDefs.1 hd
  have hhead : (first = m ∧ D = []) ∨ (first ∈ D ∧ ∀ d ∈ D, first ≤ d) := by
    have := headD_openDefs s m; rw [hD, hF] at this; exact this
  have hfm : first ≤ m := by
    rcases hhead with ⟨e, _⟩ | ⟨hf, _⟩
    · omega
    · exact Nat.le_of_lt (hDm _ hf).1
  have hRmem : ∀ i, i ∈ R ↔ ∃ v, inv? s i = some v ∧ v.status = .failed ∧
      (v.covers m = true ∨ ∃ d ∈ D, s.defInv d = i) := by
    intro i; rw [← hR]; exact mem_replaced
  have hRfailed : ∀ i ∈ R, ∃ v, inv? s i = some v ∧ v.status = .failed := by
    intro i hi; obtain ⟨v, hv, hf, _⟩ := (hRmem i).1 hi; exact ⟨v, hv, hf⟩
  -- Reading the new state.
  have hI := inv?_appendNew _ _ hinv
  have hold : ∀ i v, inv? s i = some v → inv? t i = some (zeroR R (i, v)) := by
    intro i v hv
    have := (inv?_lt hv).2
    rw [hI, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hv]; rfl
  have hnewI : inv? t (s.invoices.length + 1) = some new := by rw [hI]; simp
  have hcases : ∀ i v, inv? t i = some v →
      (i = s.invoices.length + 1 ∧ new = v) ∨ ∃ v0, inv? s i = some v0 ∧ v = zeroR R (i, v0) := by
    intro i v hv
    rw [hI] at hv
    split at hv
    · exact .inl ⟨by assumption, Option.some.inj hv⟩
    · cases h0 : inv? s i with
      | none => rw [h0] at hv; cases hv
      | some v0 => rw [h0] at hv; exact .inr ⟨v0, rfl, (Option.some.inj hv).symm⟩
  have hP := fun p q => pay?_appendNew (y := ⟨s.invoices.length + 1, .open⟩) hpay hx p q
  -- Payments of old invoices are old payments.
  have hPold : ∀ p q i v, pay? t p = some q → q.inv = i → inv? s i = some v → pay? s p = some q := by
    intro p q i v hq hi hv
    rcases (hP p q).1 hq with hq | ⟨_, _, rfl⟩
    · exact hq
    · have := (inv?_lt hv).2; simp at hi; omega
  -- The new invoice holds no month of an invoice that counts.
  have claimA : ∀ i v k, inv? s i = some v → first ≤ k → k ≤ m → v.covers k = true →
      live s i v = false := by
    intro i v k hv h1 h2 hc
    by_cases hk : k = m
    · subst hk; exact not_live_of_existing hex hv hc
    · rcases hhead with ⟨e, _⟩ | ⟨hf, _⟩
      · omega
      · by_cases hk' : k = first
        · subst hk'; exact h.open_not_live (hDm _ hf).2.1 hv hc
        · exact not_live_of_existing ((hDm _ hf).2.2 k (by omega) (by omega)) hv hc
  -- So each invoice it overlaps is dead already, or replaced.
  have claimB : ∀ i v, inv? s i = some v → overlaps v new →
      Dead s i v ∨ (v.status = .failed ∧ s.openCase ≠ i ∧ i ∈ R) := by
    intro i v hv ho
    unfold overlaps at ho
    rw [hfirst, hlast] at ho
    have hr := h.range i v hv
    have hc : v.covers (max v.first first) = true := by
      simp [Invoice.covers]; omega
    have hl := claimA i v _ hv (by omega) (by omega) hc
    obtain ⟨hfl, hoc⟩ := live_eq_false.1 hl
    by_cases hcm : v.covers m = true
    · exact .inr ⟨hfl, hoc, (hRmem i).2 ⟨v, hv, hfl, .inl hcm⟩⟩
    · have hlm : v.last < m := by simp [Invoice.covers] at hcm; omega
      rcases hhead with ⟨e, _⟩ | ⟨hf, hmin⟩
      · omega
      · have key : ∀ d ∈ D, v.covers d = true →
            Dead s i v ∨ (v.status = .failed ∧ s.openCase ≠ i ∧ i ∈ R) := by
          intro d hd hcd
          have hdd : s.deferred d ≠ .no := (openDeferral_iff.1 (hDm d hd).2.1).1
          rcases h.dead_or_defInv hdd hv hcd with hdead | he
          · exact .inl hdead
          · exact .inr ⟨hfl, hoc, (hRmem i).2 ⟨v, hv, hfl, .inr ⟨d, hd, he⟩⟩⟩
        by_cases hle : v.first ≤ first
        · exact key first hf (by simp [Invoice.covers]; omega)
        · have hvD : v.first ∈ D := by
            cases hmem : D.contains v.first
            · have hn : v.first ∉ D := by
                intro e; rw [List.contains_iff_mem.2 e] at hmem; cases hmem
              have := (gap_eq_nil.1 hgap) v.first (by omega) ⟨first, hf, by omega⟩ hn
              exact absurd this hr.2.2
            · exact List.contains_iff_mem.1 hmem
          exact key v.first hvD (by simp [Invoice.covers]; omega)
  have hRpays : ∀ i ∈ R, ∀ p q, pay? s p = some q → q.inv = i → q.st = .failed :=
    fun i hi => h.replaced_paysFailed hRfailed hlost hi
  -- A deferred month in the new invoice that it does not take is not open: it is on a live invoice.
  have notOpen : ∀ d, first ≤ d → d < m → d ∉ D → openDeferral s d = false := by
    intro d h1 h2 hn
    cases ho : openDeferral s d
    · rfl
    · exfalso
      rcases hhead with ⟨e, _⟩ | ⟨hf, _⟩
      · omega
      · have hd0 : first ≠ d := by intro e; subst e; exact hn hf
        apply hn
        rw [← hD]
        refine mem_openDefs.2 ⟨h2, ho, fun k hk1 hk2 => (hDm first hf).2.2 k (by omega) hk2⟩
  refine
    { range := ?_, defMonth := ?_, noDef := ?_, defNone := ?_, defSome := ?_, defNewest := ?_,
      dead := ?_, payInv := ?_, followed := ?_, onlyPay := ?_, payOf := ?_, failedPay := ?_,
      caseInv := ?_, zeroAmount := ?_, sum := ?_ }
  · intro i v hv
    rcases hcases i v hv with ⟨rfl, rfl⟩ | ⟨v0, hv0, rfl⟩
    · rw [hfirst, hlast, hnow]
      refine ⟨hfm, hm, ?_⟩
      rcases hhead with ⟨e, hDnil⟩ | ⟨hf, _⟩
      · rw [e]; rw [hDnil] at hpos; simp [amtOf] at hpos; omega
      · exact (h.defMonth _ (openDeferral_iff.1 (hDm _ hf).2.1).1).2
    · simp only [zeroR_first, zeroR_last, hnow]; exact h.range i v0 hv0
  · intro d hd; rw [hdef] at hd; rw [hnow]; exact h.defMonth d hd
  · intro d hd
    rw [hdef] at hd
    rw [hdi]; dsimp only
    have h1 : D.contains d = false := by
      cases hc : D.contains d
      · rfl
      · have := (openDeferral_iff.1 (hDm d (List.contains_iff_mem.1 hc)).2.1).1
        exact absurd hd this
    have h1' : d ∉ D := fun e => by rw [List.contains_iff_mem.2 e] at h1; cases h1
    by_cases dm : d = m
    · subst dm; simp [h1', hd, h.noDef d hd]
    · simp [h1', dm, h.noDef d hd]
  · intro d hd h0 i v hv
    rw [hdef] at hd
    rw [hdi] at h0; dsimp only at h0
    split at h0
    · omega
    · rename_i hcond
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or,
        not_and] at hcond
      have hnD : d ∉ D := fun e => hcond.1 (List.contains_iff_mem.2 e)
      have hnm : d ≠ m := fun e => hcond.2 e (e ▸ hd)
      rcases hcases i v hv with ⟨rfl, rfl⟩ | ⟨v0, hv0, rfl⟩
      · cases hcv : new.covers d
        · rfl
        · exfalso
          simp [Invoice.covers, hfirst, hlast] at hcv
          have := notOpen d hcv.1 (by omega) hnD
          rw [openDeferral_iff.2 ⟨hd, .inl h0⟩] at this; cases this
      · simp only [zeroR_covers]; exact h.defNone d hd h0 i v0 hv0
  · intro d hd hne
    rw [hdef] at hd
    rw [hdi] at hne ⊢; dsimp only at hne ⊢
    split
    · rename_i hcond
      refine ⟨new, hnewI, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      simp only [Invoice.covers, hfirst, hlast, Bool.and_eq_true, decide_eq_true_eq]
      rcases hcond with hc | ⟨rfl, _⟩
      · have hdD := List.contains_iff_mem.1 hc
        rcases hhead with ⟨_, hDnil⟩ | ⟨_, hmin⟩
        · rw [hDnil] at hdD; cases hdD
        · exact ⟨hmin d hdD, Nat.le_of_lt (hDm d hdD).1⟩
      · exact ⟨hfm, Nat.le_refl _⟩
    · rename_i hcond
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hne
      obtain ⟨v0, hv0, hc⟩ := h.defSome d hd hne
      exact ⟨_, hold _ _ hv0, by simpa using hc⟩
  · intro d hd i v hv hc
    rw [hdef] at hd
    rw [hdi]; dsimp only
    rcases hcases i v hv with ⟨rfl, rfl⟩ | ⟨v0, hv0, rfl⟩
    · split
      · exact Nat.le_refl _
      · exfalso
        rename_i hcond
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or,
          not_and] at hcond
        have hnD : d ∉ D := fun e => hcond.1 (List.contains_iff_mem.2 e)
        have hnm : d ≠ m := fun e => hcond.2 e (e ▸ hd)
        simp [Invoice.covers, hfirst, hlast] at hc
        have hno := notOpen d hc.1 (by omega) hnD
        -- Not open: on an invoice that counts, which the new invoice's months exclude.
        have hne : s.defInv d ≠ 0 := by
          intro e; rw [openDeferral_iff.2 ⟨hd, .inl e⟩] at hno; cases hno
        obtain ⟨w, hw, hcw⟩ := h.defSome d hd hne
        have hlw : live s (s.defInv d) w = true := by
          cases hl : live s (s.defInv d) w
          · obtain ⟨hf, ho⟩ := live_eq_false.1 hl
            have : uncollected s (s.defInv d) = true := uncollected_iff.2 ⟨w, hw, hf, ho⟩
            rw [openDeferral_iff.2 ⟨hd, .inr this⟩] at hno; cases hno
          · rfl
        have := claimA _ w d hw hc.1 (by omega) hcw
        rw [hlw] at this; cases this
    · have hle := h.defNewest d hd i v0 hv0 (by simpa using hc)
      have := (inv?_lt hv0).2
      split <;> omega
  · intro i v j w hv hw hij ho
    rcases hcases j w hw with ⟨rfl, rfl⟩ | ⟨w0, hw0, rfl⟩
    · rcases hcases i v hv with ⟨rfl, rfl⟩ | ⟨v0, hv0, rfl⟩
      · omega
      · have ho' : overlaps v0 new := by unfold overlaps at ho ⊢; simpa using ho
        rcases claimB i v0 hv0 ho' with hd | ⟨hf, hoc, hiR⟩
        · exact hd.transfer (by simp) (by rw [zeroR_credit]; split <;> simp) hcase
            (fun p q hq hi => hPold p q i v0 hq hi hv0)
        · refine ⟨by simpa using hf, by rw [hcase]; exact hoc, ?_, ?_⟩
          · rw [zeroR_credit, ite_eq_left_of_eq_true _ _ (eq_true (List.contains_iff_mem.2 hiR))]
          · intro p q hq hi
            exact hRpays i hiR p q (hPold p q i v0 hq hi hv0) hi
    · rcases hcases i v hv with ⟨rfl, rfl⟩ | ⟨v0, hv0, rfl⟩
      · have := (inv?_lt hw0).2; omega
      · have ho' : overlaps v0 w0 := by unfold overlaps at ho ⊢; simpa using ho
        exact (h.dead i v0 j w0 hv0 hw0 hij ho').transfer (by simp)
          (by rw [zeroR_credit]; split <;> simp) hcase (fun p q hq hi => hPold p q i v0 hq hi hv0)
  · intro p q hq
    rcases (hP p q).1 hq with hq | ⟨_, _, rfl⟩
    · obtain ⟨v, hv⟩ := h.payInv p q hq
      exact ⟨_, hold _ _ hv⟩
    · exact ⟨new, hnewI⟩
  · intro p q v hq hnf hv hp0
    rcases (hP p q).1 hq with hq' | ⟨e, hxe, rfl⟩
    · obtain ⟨v0, hv0⟩ := h.payInv p q hq'
      rw [hold _ _ hv0] at hv; cases hv
      simp only [zeroR_pay] at hp0 ⊢
      exact h.followed p q v0 hq' hnf hv0 hp0
    · rw [hnewI] at hv; cases hv
      rw [e]; exact (hp hp0).1
  · intro p q p' q' v hq hq' hii hv hp0
    rcases (hP p q).1 hq with hq1 | ⟨e, _, rfl⟩ <;> rcases (hP p' q').1 hq' with hq2 | ⟨e', _, rfl⟩
    · obtain ⟨v0, hv0⟩ := h.payInv p q hq1
      rw [hold _ _ hv0] at hv; cases hv
      exact h.onlyPay p q p' q' v0 hq1 hq2 hii hv0 (by simpa using hp0)
    · obtain ⟨v0, hv0⟩ := h.payInv p q hq1
      have := (inv?_lt hv0).2; simp at hii; omega
    · obtain ⟨v0, hv0⟩ := h.payInv p' q' hq2
      have := (inv?_lt hv0).2; simp at hii; omega
    · rw [e, e']
  · intro i v hv hp0
    rcases hcases i v hv with ⟨rfl, rfl⟩ | ⟨v0, hv0, rfl⟩
    · obtain ⟨e, hxe⟩ := hp hp0
      exact ⟨_, (hP _ _).2 (.inr ⟨e, hxe, rfl⟩), rfl⟩
    · simp only [zeroR_pay] at hp0 ⊢
      obtain ⟨q, hq, hqi⟩ := h.payOf i v0 hv0 hp0
      exact ⟨q, (hP _ _).2 (.inl hq), hqi⟩
  · intro i v q hv hf hq
    rcases hcases i v hv with ⟨rfl, rfl⟩ | ⟨v0, hv0, rfl⟩
    · rw [hfail hf] at hq; simp [pay?] at hq
    · simp only [zeroR_status, zeroR_pay] at hf hq
      rcases (hP _ _).1 hq with hq | ⟨e, _, rfl⟩
      · exact h.failedPay i v0 q hv0 hf hq
      · exfalso
        by_cases hp0 : v0.pay = 0
        · rw [hp0] at e; omega
        · obtain ⟨q', hq', _⟩ := h.payOf i v0 hv0 hp0
          have := (pay?_lt hq').2; omega
  · intro hc
    rw [hcase] at hc ⊢
    obtain ⟨v, hv, hp0, ha⟩ := h.caseInv hc
    exact ⟨_, hold _ _ hv, by simpa using hp0, by simpa using ha⟩
  · intro i v hv ha
    rcases hcases i v hv with ⟨rfl, rfl⟩ | ⟨v0, hv0, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hzero ha
      refine ⟨h1, h2, fun p q hq hi => ?_⟩
      rcases (hP p q).1 hq with hq | ⟨_, hxe, _⟩
      · obtain ⟨v1, hv1⟩ := h.payInv p q hq
        have := (inv?_lt hv1).2; omega
      · rw [h3] at hxe; cases hxe
    · simp only [zeroR_amount] at ha
      obtain ⟨h1, h2, h3⟩ := h.zeroAmount i v0 hv0 ha
      refine ⟨by simpa using h1, by simpa using h2, fun p q hq hi => ?_⟩
      rcases (hP p q).1 hq with hq | ⟨_, _, rfl⟩
      · exact h3 p q hq hi
      · have := (inv?_lt hv0).2; simp at hi; omega
  · have hcs : creditSum t = (((numbered s).map (zeroR R)).map Invoice.credit).sum + new.credit := by
      unfold creditSum; rw [hinv]; simp
    have hz := creditSum_zeroR s m D
    rw [hR] at hz
    have hcs' := (credit_step (s.credit + creditOf s R) (P.amt m + amtOf P D)).2.2.2.1
    rw [hcr, hcs, hcred]
    unfold billCredit at *
    have := h.sum
    omega

/-! ## Steps that change invoices in place -/

/-- Same months, amounts and credit. -/
def SameShape (v w : Invoice) : Prop :=
  v.first = w.first ∧ v.last = w.last ∧ v.amount = w.amount ∧ v.credit = w.credit

/-- Invoices with the same months hold the same months. -/
theorem SameShape.covers {v w : Invoice} (h : SameShape v w) (k : Nat) : v.covers k = w.covers k := by
  simp [Invoice.covers, h.1, h.2.1]

/-- Invoices with the same months overlap the same invoices. -/
theorem SameShape.overlaps_iff {v w v' w' : Invoice} (hv : SameShape v' v) (hw : SameShape w' w) :
    overlaps v' w' ↔ overlaps v w := by
  unfold BillingDeferrals.overlaps; rw [hv.1, hv.2.1, hw.1, hw.2.1]

/-- Changing invoices in place without touching credit keeps the credit they hold. -/
theorem creditSum_of_shape {s t : State} (g : Nat → Invoice → Invoice)
    (hI : ∀ j, inv? t j = (inv? s j).map (g j))
    (hg : ∀ j w, inv? s j = some w → SameShape (g j w) w) : creditSum t = creditSum s := by
  unfold creditSum
  congr 1
  apply List.ext_getElem?
  intro k
  have := hI (k + 1)
  simp only [inv?, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
  rw [List.getElem?_map, List.getElem?_map, this]
  cases hk : s.invoices[k]? with
  | none => rfl
  | some w =>
    have := hg (k + 1) w (by simp [inv?, hk])
    simp [this.2.2.2]

/-- An invoice after an in-place change came from one before it. -/
theorem inv?_back {s t : State} {g : Nat → Invoice → Invoice}
    (hI : ∀ j, inv? t j = (inv? s j).map (g j)) {i : Nat} {v : Invoice} (hv : inv? t i = some v) :
    ∃ w, inv? s i = some w ∧ v = g i w := by
  rw [hI] at hv
  cases hw : inv? s i with
  | none => rw [hw] at hv; cases hv
  | some w => rw [hw] at hv; exact ⟨w, rfl, (Option.some.inj hv).symm⟩

/-- An invoice before an in-place change is still there after it. -/
theorem inv?_fwd {s t : State} {g : Nat → Invoice → Invoice}
    (hI : ∀ j, inv? t j = (inv? s j).map (g j)) {i : Nat} {w : Invoice} (hw : inv? s i = some w) :
    inv? t i = some (g i w) := by
  rw [hI, hw]; rfl

/-- A step that changes invoices in place, keeping their months, amounts and credit, keeps the
invariant's parts about months and credit; the rest is the step's to show. -/
theorem MInv.ofShape {P : Params} {c : Int} {s t : State} (h : MInv P c s)
    (g : Nat → Invoice → Invoice)
    (hI : ∀ j, inv? t j = (inv? s j).map (g j))
    (hg : ∀ j w, inv? s j = some w → SameShape (g j w) w)
    (hnow : s.now ≤ t.now) (hdef : t.deferred = s.deferred) (hdi : t.defInv = s.defInv)
    (hcr : t.credit = s.credit)
    (hdead : ∀ i w j w', inv? s i = some w → inv? s j = some w' → i < j → overlaps w w' →
      Dead s i w → Dead t i (g i w))
    (payInv : ∀ p q, pay? t p = some q → ∃ v, inv? t q.inv = some v)
    (followed : ∀ p q v, pay? t p = some q → q.st ≠ .failed → inv? t q.inv = some v → v.pay ≠ 0 →
      v.pay = p)
    (onlyPay : ∀ p q p' q' v, pay? t p = some q → pay? t p' = some q' → q.inv = q'.inv →
      inv? t q.inv = some v → v.pay = 0 → p = p')
    (payOf : ∀ i v, inv? t i = some v → v.pay ≠ 0 → ∃ q, pay? t v.pay = some q ∧ q.inv = i)
    (failedPay : ∀ i v q, inv? t i = some v → v.status = .failed → pay? t v.pay = some q →
      q.st = .failed)
    (caseInv : t.openCase ≠ 0 → ∃ v, inv? t t.openCase = some v ∧ v.pay ≠ 0 ∧ v.amount ≠ 0)
    (zeroAmount : ∀ i v, inv? t i = some v → v.amount = 0 →
      v.status = .paid ∧ v.pay = 0 ∧ ∀ p q, pay? t p = some q → q.inv ≠ i) :
    MInv P c t where
  range := by
    intro i v hv
    obtain ⟨w, hw, rfl⟩ := inv?_back hI hv
    obtain ⟨e1, e2, _, _⟩ := hg i w hw
    have := h.range i w hw
    rw [e1, e2]; omega
  defMonth := by
    intro d hd; rw [hdef] at hd
    have := h.defMonth d hd; omega
  noDef := by intro d hd; rw [hdef] at hd; rw [hdi]; exact h.noDef d hd
  defNone := by
    intro d hd h0 i v hv
    rw [hdef] at hd; rw [hdi] at h0
    obtain ⟨w, hw, rfl⟩ := inv?_back hI hv
    rw [(hg i w hw).covers]; exact h.defNone d hd h0 i w hw
  defSome := by
    intro d hd hne
    rw [hdef] at hd; rw [hdi] at hne ⊢
    obtain ⟨w, hw, hc⟩ := h.defSome d hd hne
    exact ⟨_, inv?_fwd hI hw, by rw [(hg _ w hw).covers]; exact hc⟩
  defNewest := by
    intro d hd i v hv hc
    rw [hdef] at hd; rw [hdi]
    obtain ⟨w, hw, rfl⟩ := inv?_back hI hv
    rw [(hg i w hw).covers] at hc
    exact h.defNewest d hd i w hw hc
  dead := by
    intro i v j w hv hw hij ho
    obtain ⟨v0, hv0, rfl⟩ := inv?_back hI hv
    obtain ⟨w0, hw0, rfl⟩ := inv?_back hI hw
    have ho' := ((hg i v0 hv0).overlaps_iff (hg j w0 hw0)).1 ho
    exact hdead i v0 j w0 hv0 hw0 hij ho' (h.dead i v0 j w0 hv0 hw0 hij ho')
  payInv := payInv
  followed := followed
  onlyPay := onlyPay
  payOf := payOf
  failedPay := failedPay
  caseInv := caseInv
  zeroAmount := zeroAmount
  sum := by rw [hcr, creditSum_of_shape g hI hg]; exact h.sum

/-- Changing invoice `i` is an in-place change. -/
theorem inv?_setInv' {s t : State} {i : Nat} {v v' : Invoice} (hi : inv? s i = some v)
    (h : t.invoices = setInv s i v') (j : Nat) :
    inv? t j = (inv? s j).map (fun w => if j = i then v' else w) := by
  rw [inv?_setInv hi h]
  by_cases e : j = i
  · subst e; simp [hi]
  · simp only [e, ↓reduceIte]; cases inv? s j <;> rfl

/-! ### Time, refusals, deferrals, dunning's end -/

/-- A month passing keeps the invariant. -/
theorem MInv.tick {P : Params} {c : Int} {s : State} (h : MInv P c s) : MInv P c (tick s) :=
  { h with
    range := fun i v hv => by have := h.range i v hv; exact ⟨this.1, by simp [BillingDeferrals.tick]; omega, this.2.2⟩
    defMonth := fun d hd => by have := h.defMonth d hd; exact ⟨by simp [BillingDeferrals.tick]; omega, this.2⟩ }

/-- Ending the dunning case and changing nothing else keeps the invariant. -/
theorem MInv.closeCase {P : Params} {c : Int} {s t : State} (h : MInv P c s)
    (hinv : t.invoices = s.invoices) (hpay : t.payments = s.payments) (hnow : t.now = s.now)
    (hcr : t.credit = s.credit) (hdef : t.deferred = s.deferred) (hdi : t.defInv = s.defInv)
    (hoc : t.openCase = 0) : MInv P c t := by
  have hI : ∀ j, inv? t j = inv? s j := by intro j; unfold inv?; rw [hinv]
  have hP : ∀ p, pay? t p = pay? s p := by intro p; unfold pay?; rw [hpay]
  have hcs : creditSum t = creditSum s := by unfold creditSum; rw [hinv]
  exact {
    range := fun i v hv => by rw [hI] at hv; rw [hnow]; exact h.range i v hv
    defMonth := by rw [hdef, hnow]; exact h.defMonth
    noDef := by rw [hdef, hdi]; exact h.noDef
    defNone := by
      intro d hd h0 i v hv; rw [hdef] at hd; rw [hdi] at h0; rw [hI] at hv
      exact h.defNone d hd h0 i v hv
    defSome := by
      intro d hd hne; rw [hdef] at hd; rw [hdi] at hne ⊢; rw [hI]; exact h.defSome d hd hne
    defNewest := by
      intro d hd i v hv hc; rw [hdef] at hd; rw [hdi]; rw [hI] at hv
      exact h.defNewest d hd i v hv hc
    dead := by
      intro i v j w hv hw hij ho
      rw [hI] at hv hw
      obtain ⟨h1, _, h3, h4⟩ := h.dead i v j w hv hw hij ho
      refine ⟨h1, ?_, h3, fun p q hq => h4 p q (by rw [← hP]; exact hq)⟩
      rw [hoc]; have := (inv?_lt hv).1; omega
    payInv := by intro p q hq; rw [hP] at hq; rw [hI]; exact h.payInv p q hq
    followed := by intro p q v hq; rw [hP] at hq; rw [hI]; exact h.followed p q v hq
    onlyPay := by
      intro p q p' q' v hq hq'; rw [hP] at hq hq'; rw [hI]; exact h.onlyPay p q p' q' v hq hq'
    payOf := by intro i v hv; rw [hI] at hv; rw [hP]; exact h.payOf i v hv
    failedPay := by intro i v q hv; rw [hI] at hv; rw [hP]; exact h.failedPay i v q hv
    caseInv := by intro hc; rw [hoc] at hc; exact absurd rfl hc
    zeroAmount := by intro i v hv; rw [hI] at hv; simp only [hP]; exact h.zeroAmount i v hv
    sum := by rw [hcr, hcs]; exact h.sum }

/-- A month that is not billed and not on a failed invoice is on no invoice. -/
theorem no_invoice_covers {s : State} {m : Nat} (hex : existing s m = false)
    (hf : failedHere s m = false) : ∀ i v, inv? s i = some v → v.covers m = false := by
  intro i v hv
  cases hc : v.covers m
  · rfl
  · exfalso
    have hl := not_live_of_existing hex hv hc
    obtain ⟨hfl, _⟩ := live_eq_false.1 hl
    have := failedHere_iff.2 ⟨i, v, hv, hc, hfl⟩
    rw [hf] at this; cases this

/-- Deferring a month with usage that is finished and on no invoice keeps the invariant. -/
theorem MInv.deferAs {P : Params} {c : Int} {s : State} {m : Nat} (k : Deferral) (h : MInv P c s)
    (hm : m < s.now) (ha : P.amt m ≠ 0) (hno : s.deferred m = .no)
    (hnc : ∀ i v, inv? s i = some v → v.covers m = false) : MInv P c (deferAs s m k) :=
  { h with
    defMonth := by
      intro d hd
      simp only [BillingDeferrals.deferAs] at hd ⊢
      split at hd
      · rename_i e; subst e; exact ⟨hm, ha⟩
      · exact h.defMonth d hd
    noDef := by
      intro d hd
      simp only [BillingDeferrals.deferAs] at hd ⊢
      split at hd
      · rename_i e; subst e; exact h.noDef _ hno
      · exact h.noDef d hd
    defNone := by
      intro d hd h0 i v hv
      simp only [BillingDeferrals.deferAs] at hd h0
      by_cases e : d = m
      · subst e; exact hnc i v hv
      · rw [ite_eq_right_of_eq_false _ _ (eq_false e)] at hd; exact h.defNone d hd h0 i v hv
    defSome := by
      intro d hd hne
      simp only [BillingDeferrals.deferAs] at hd hne ⊢
      by_cases e : d = m
      · subst e; exact absurd (h.noDef _ hno) hne
      · rw [ite_eq_right_of_eq_false _ _ (eq_false e)] at hd; exact h.defSome d hd hne
    defNewest := by
      intro d hd i v hv hc
      simp only [BillingDeferrals.deferAs] at hd ⊢
      by_cases e : d = m
      · subst e; rw [hnc i v hv] at hc; cases hc
      · rw [ite_eq_right_of_eq_false _ _ (eq_false e)] at hd; exact h.defNewest d hd i v hv hc }

/-! ### Mollie settles a payment -/

/-- Mollie settling an open payment keeps the invariant. -/
theorem MInv.setPaymentStep {P : Params} {c : Int} {s : State} {p : Nat} {q : Payment} {st : PayStatus}
    (h : MInv P c s) (hq : pay? s p = some q) (ho : q.st = .open) :
    MInv P c (setPayment s p { q with st := st }) := by
  have hP := pay?_set (t := setPayment s p { q with st := st }) hq rfl
  -- A payment of the new state, read back.
  have back : ∀ p' q', pay? (setPayment s p { q with st := st }) p' = some q' →
      ∃ q0, pay? s p' = some q0 ∧ q0.inv = q'.inv ∧ (q'.st ≠ .failed → q0.st ≠ .failed) ∧
        (q0.st = .failed → q'.st = .failed) := by
    intro p' q' hq'
    rw [hP] at hq'
    split at hq'
    · rename_i e; subst e; cases hq'
      exact ⟨q, hq, rfl, fun _ => by rw [ho]; simp, fun hf => by rw [ho] at hf; cases hf⟩
    · exact ⟨q', hq', rfl, id, id⟩
  exact { h with
    dead := by
      intro i v j w hv hw hij hov
      obtain ⟨h1, h2, h3, h4⟩ := h.dead i v j w hv hw hij hov
      refine ⟨h1, h2, h3, fun p' q' hq' hi => ?_⟩
      obtain ⟨q0, hq0, hinv, _, hf⟩ := back p' q' hq'
      exact hf (h4 p' q0 hq0 (hinv.trans hi))
    payInv := by
      intro p' q' hq'
      obtain ⟨q0, hq0, hinv, _⟩ := back p' q' hq'
      rw [← hinv]; exact h.payInv p' q0 hq0
    followed := by
      intro p' q' v hq' hnf hv hp0
      obtain ⟨q0, hq0, hinv, hnf', _⟩ := back p' q' hq'
      exact h.followed p' q0 v hq0 (hnf' hnf) (hinv ▸ hv) hp0
    onlyPay := by
      intro p1 q1 p2 q2 v hq1 hq2 hii hv hp0
      obtain ⟨r1, hr1, e1, _⟩ := back p1 q1 hq1
      obtain ⟨r2, hr2, e2, _⟩ := back p2 q2 hq2
      exact h.onlyPay p1 r1 p2 r2 v hr1 hr2 (by rw [e1, e2]; exact hii) (e1 ▸ hv) hp0
    payOf := by
      intro i v hv hp0
      obtain ⟨q0, hq0, hi⟩ := h.payOf i v hv hp0
      rw [hP]
      split
      · rename_i e; rw [e] at hq0; rw [hq] at hq0; cases hq0
        exact ⟨_, rfl, hi⟩
      · exact ⟨q0, hq0, hi⟩
    failedPay := by
      intro i v q' hv hf hq'
      obtain ⟨q0, hq0, _, _, hff⟩ := back _ q' hq'
      exact hff (h.failedPay i v q0 hv hf hq0)
    zeroAmount := by
      intro i v hv ha
      obtain ⟨h1, h2, h3⟩ := h.zeroAmount i v hv ha
      refine ⟨h1, h2, fun p' q' hq' => ?_⟩
      obtain ⟨q0, hq0, hinv, _⟩ := back p' q' hq'
      rw [← hinv]; exact h3 p' q0 hq0 }

/-! ### Webhooks, and dunning settling a payment Mollie has paid -/

/-- What a webhook does: it sets the invoice's status from the payment's, and opens or ends the case. -/
theorem settle_spec (s : State) (i p : Nat) (rec : Invoice) (stored : Bool) (q : Payment)
    (hq : pay? s p = some q) :
    ∃ st oc, (settle s i p rec stored).invoices = setInv s i { rec with status := st } ∧
      (settle s i p rec stored).payments = s.payments ∧
      (settle s i p rec stored).now = s.now ∧
      (settle s i p rec stored).credit = s.credit ∧
      (settle s i p rec stored).deferred = s.deferred ∧
      (settle s i p rec stored).defInv = s.defInv ∧
      (settle s i p rec stored).openCase = oc ∧
      (st = rec.status ∨ (st = .paid ∧ q.st = .paid) ∨ (st = .failed ∧ q.st = .failed)) ∧
      (oc = s.openCase ∨ oc = 0 ∨ (oc = i ∧ st = .failed ∧ rec.amount ≠ 0)) ∧
      (q.st = .failed → rec.status = .failed → st = .failed ∧ oc = s.openCase) := by
  have hrec : { rec with status := rec.status } = rec := by cases rec; rfl
  unfold settle
  rw [hq]
  dsimp only
  split
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h1
    split
    · refine ⟨.paid, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr (.inl ⟨rfl, h1.1⟩), ?_, ?_⟩
      · split <;> simp
      · intro hf; rw [h1.1] at hf; cases hf
    · refine ⟨.paid, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr (.inl ⟨rfl, h1.1⟩), ?_, ?_⟩
      · split <;> simp
      · intro hf; rw [h1.1] at hf; cases hf
  · split
    · rename_i h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h2
      split
      · rename_i h3
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h3
        refine ⟨.failed, i, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr (.inr ⟨rfl, h2.1⟩),
          .inr (.inr ⟨rfl, rfl, h3.1.2⟩), ?_⟩
        intro _ hf; exact absurd hf h2.2
      · refine ⟨.failed, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr (.inr ⟨rfl, h2.1⟩), .inl rfl, ?_⟩
        intro _ hf; exact absurd hf h2.2
    · split
      · rename_i h1 h2 h3
        refine ⟨rec.status, 0, by rw [hrec], rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl, .inr (.inl rfl), ?_⟩
        intro hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; rw [h3.1.1] at hf; cases hf
      · exact ⟨rec.status, _, by rw [hrec], rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl, .inl rfl,
          fun _ hf => ⟨hf, rfl⟩⟩

/-- `settle` keeps the invariant when it settles the invoice its payment names. -/
theorem MInv.settleStep {P : Params} {c : Int} {s : State} {i p : Nat} {q : Payment} {v rec : Invoice}
    (stored : Bool) (h : MInv P c s) (hq : pay? s p = some q) (hqi : q.inv = i)
    (hv : inv? s i = some v) (hrec : SameShape rec v) (hrp : rec.pay = p)
    (hpv : v.pay = p ∨ v.pay = 0)
    (hrf : rec.status = .failed → q.st = .failed)
    (hnd : ∀ j w, inv? s j = some w → i < j → overlaps v w → rec = v ∧ q.st = .failed) :
    MInv P c (settle s i p rec stored) := by
  obtain ⟨st, oc, hinv, hpay, hnow, hcr, hdef, hdi, hoc, hst, hocs, hff⟩ :=
    settle_spec s i p rec stored q hq
  have hp0 : p ≠ 0 := Nat.ne_of_gt (pay?_lt hq).1
  have hi0 : i ≠ 0 := Nat.ne_of_gt (inv?_lt hv).1
  have hI := inv?_setInv' hv hinv
  have hP : ∀ p', pay? (settle s i p rec stored) p' = pay? s p' := by
    intro p'; unfold pay?; rw [hpay]
  have hamt : v.amount ≠ 0 := by
    intro ha; exact (h.zeroAmount i v hv ha).2.2 p q hq hqi
  have hg : ∀ j w, inv? s j = some w →
      SameShape ((fun j w => if j = i then { rec with status := st } else w) j w) w := by
    intro j w hw
    dsimp only
    split
    · rename_i e; subst e; rw [hv] at hw; cases hw
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  -- What the new state holds at `j`.
  have hat : ∀ j v', inv? (settle s i p rec stored) j = some v' →
      (j = i ∧ v' = { rec with status := st }) ∨ (j ≠ i ∧ inv? s j = some v') := by
    intro j v' hv'
    obtain ⟨w, hw, rfl⟩ := inv?_back hI hv'
    by_cases e : j = i
    · exact .inl ⟨e, by simp [e]⟩
    · exact .inr ⟨e, by simp [e, hw]⟩
  refine h.ofShape _ hI hg (by omega) hdef hdi hcr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j w j' w' hw hw' hjj ho hd
    obtain ⟨h1, h2, h3, h4⟩ := hd
    by_cases e : j = i
    · subst e
      rw [hv] at hw; cases hw
      obtain ⟨hrv, hqf⟩ := hnd j' w' hw' hjj ho
      obtain ⟨hstf, hocs'⟩ := hff hqf (by rw [hrv]; exact h1)
      refine ⟨by simp [hstf], by rw [hoc, hocs']; exact h2, by simp [hrv, h3], ?_⟩
      intro p' q' hq' hi'; rw [hP] at hq'; exact h4 p' q' hq' hi'
    · simp only [e, ↓reduceIte]
      refine ⟨h1, ?_, h3, fun p' q' hq' hi' => h4 p' q' (by rw [← hP]; exact hq') hi'⟩
      rw [hoc]
      rcases hocs with h' | h' | ⟨h', _⟩ <;> rw [h']
      · exact h2
      · exact fun e' => (Nat.ne_of_gt (inv?_lt hw).1) e'.symm
      · exact fun e' => e e'.symm
  · intro p' q' hq'
    rw [hP] at hq'
    obtain ⟨w, hw⟩ := h.payInv p' q' hq'
    exact ⟨_, inv?_fwd hI hw⟩
  · intro p' q' v' hq' hnf hv' hpv'
    rw [hP] at hq'
    rcases hat _ v' hv' with ⟨e, rfl⟩ | ⟨_, hv''⟩
    · show rec.pay = p'
      rw [hrp]
      rcases hpv with hpv | hpv
      · rw [← hpv]; exact h.followed p' q' v hq' hnf (e ▸ hv) (by rw [hpv]; exact hp0)
      · exact h.onlyPay p q p' q' v hq hq' (by rw [hqi, e]) (hqi ▸ hv) hpv
    · exact h.followed p' q' v' hq' hnf hv'' hpv'
  · intro p1 q1 p2 q2 v' hq1 hq2 hii hv' hp0'
    rw [hP] at hq1 hq2
    rcases hat _ v' hv' with ⟨_, rfl⟩ | ⟨_, hv''⟩
    · exact absurd (hrp.trans rfl ▸ hp0') (by simpa [hrp] using hp0)
    · exact h.onlyPay p1 q1 p2 q2 v' hq1 hq2 hii hv'' hp0'
  · intro j v' hv' hp0'
    rw [hP]
    rcases hat j v' hv' with ⟨e, rfl⟩ | ⟨_, hv''⟩
    · exact ⟨q, by simpa [hrp] using hq, hqi.trans e.symm⟩
    · exact h.payOf j v' hv'' hp0'
  · intro j v' q' hv' hf hq'
    rw [hP] at hq'
    rcases hat j v' hv' with ⟨_, rfl⟩ | ⟨_, hv''⟩
    · simp only at hf hq'
      rw [hrp, hq] at hq'; cases hq'
      rcases hst with e | ⟨e, _⟩ | ⟨_, e⟩
      · exact hrf (e ▸ hf)
      · rw [e] at hf; cases hf
      · exact e
    · exact h.failedPay j v' q' hv'' hf hq'
  · intro hc
    rw [hoc] at hc ⊢
    rcases hocs with h' | h' | ⟨h', _, ha⟩
    · subst h'
      obtain ⟨w, hw, hwp, hwa⟩ := h.caseInv hc
      refine ⟨_, inv?_fwd hI hw, ?_⟩
      split
      · rename_i e; rw [e] at hw; rw [hv] at hw; cases hw
        exact ⟨by simpa [hrp] using hp0, by simpa [hrec.2.2.1] using hwa⟩
      · exact ⟨hwp, hwa⟩
    · exact absurd h' hc
    · subst h'
      refine ⟨_, inv?_fwd hI hv, ?_⟩
      simp only [↓reduceIte]
      exact ⟨by simpa [hrp] using hp0, ha⟩
  · intro j v' hv' ha
    rcases hat j v' hv' with ⟨_, rfl⟩ | ⟨_, hv''⟩
    · simp only at ha; rw [hrec.2.2.1] at ha; exact absurd ha hamt
    · obtain ⟨h1, h2, h3⟩ := h.zeroAmount j v' hv'' ha
      exact ⟨h1, h2, fun p' q' hq' => h3 p' q' (by rw [← hP]; exact hq')⟩

/-! ### The dunning checkout -/

/-- The customer adds a payment method and Mollie has the case's invoice paid. -/
theorem MInv.customerSettlesPaidStep {P : Params} {c : Int} {s t : State} {v : Invoice}
    (h : MInv P c s) (hoc : s.openCase ≠ 0) (hv : inv? s s.openCase = some v)
    (hinv : t.invoices = setInv s s.openCase { v with status := .paid })
    (hpay : t.payments = s.payments) (hnow : t.now = s.now) (hcr : t.credit = s.credit)
    (hdef : t.deferred = s.deferred) (hdi : t.defInv = s.defInv) (hoc0 : t.openCase = 0) :
    MInv P c t := by
  have hI := inv?_setInv' hv hinv
  have hP : ∀ p', pay? t p' = pay? s p' := by intro p'; unfold pay?; rw [hpay]
  have hat : ∀ j v', inv? t j = some v' →
      (j = s.openCase ∧ v' = { v with status := .paid }) ∨ (j ≠ s.openCase ∧ inv? s j = some v') := by
    intro j v' hv'
    obtain ⟨w, hw, rfl⟩ := inv?_back hI hv'
    by_cases e : j = s.openCase
    · exact .inl ⟨e, by simp [e]⟩
    · exact .inr ⟨e, by simp [e, hw]⟩
  obtain ⟨v1, hv1, hvp, hva⟩ := h.caseInv hoc
  rw [hv] at hv1; cases hv1
  refine h.ofShape _ hI ?_ (by omega) hdef hdi hcr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j w hw
    split
    · rename_i e; rw [e, hv] at hw; cases hw; exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro j w j' w' hw hw' hjj ho hd
    obtain ⟨h1, h2, h3, h4⟩ := hd
    have e : j ≠ s.openCase := fun e => h2 e.symm
    simp only [e, ↓reduceIte]
    refine ⟨h1, ?_, h3, fun p' q' hq' hi' => h4 p' q' (by rw [← hP]; exact hq') hi'⟩
    rw [hoc0]; exact fun e' => (Nat.ne_of_gt (inv?_lt hw).1) e'.symm
  · intro p' q' hq'
    rw [hP] at hq'
    obtain ⟨w, hw⟩ := h.payInv p' q' hq'
    exact ⟨_, inv?_fwd hI hw⟩
  · intro p' q' v' hq' hnf hv' hp0
    rw [hP] at hq'
    rcases hat _ v' hv' with ⟨e, rfl⟩ | ⟨_, hv''⟩
    · exact h.followed p' q' v hq' hnf (e ▸ hv) hp0
    · exact h.followed p' q' v' hq' hnf hv'' hp0
  · intro p1 q1 p2 q2 v' hq1 hq2 hii hv' hp0
    rw [hP] at hq1 hq2
    rcases hat _ v' hv' with ⟨_, rfl⟩ | ⟨_, hv''⟩
    · exact absurd hp0 hvp
    · exact h.onlyPay p1 q1 p2 q2 v' hq1 hq2 hii hv'' hp0
  · intro j v' hv' hp0
    rw [hP]
    rcases hat j v' hv' with ⟨e, rfl⟩ | ⟨_, hv''⟩
    · obtain ⟨q, hq, hqi⟩ := h.payOf _ v hv hp0
      exact ⟨q, hq, hqi.trans e.symm⟩
    · exact h.payOf j v' hv'' hp0
  · intro j v' q' hv' hf hq'
    rw [hP] at hq'
    rcases hat j v' hv' with ⟨_, rfl⟩ | ⟨_, hv''⟩
    · simp at hf
    · exact h.failedPay j v' q' hv'' hf hq'
  · intro hc; rw [hoc0] at hc; exact absurd rfl hc
  · intro j v' hv' ha
    rcases hat j v' hv' with ⟨_, rfl⟩ | ⟨_, hv''⟩
    · exact absurd ha hva
    · obtain ⟨h1, h2, h3⟩ := h.zeroAmount j v' hv'' ha
      exact ⟨h1, h2, fun p' q' hq' => h3 p' q' (by rw [← hP]; exact hq')⟩

/-- The customer adds a payment method: a new payment for the case's invoice, whose last one
failed. -/
theorem MInv.customerPaysStep {P : Params} {c : Int} {s t : State} {v : Invoice}
    (h : MInv P c s) (hoc : s.openCase ≠ 0) (hv : inv? s s.openCase = some v)
    (hcur : curPay s = 0 ∨ (pay? s (curPay s)).map Payment.st = some .failed)
    (hinv : t.invoices = setInv s s.openCase
      { v with pay := s.payments.length + 1, status := .pending })
    (hpay : t.payments = s.payments ++ [⟨s.openCase, .open⟩]) (hnow : t.now = s.now)
    (hcr : t.credit = s.credit) (hdef : t.deferred = s.deferred) (hdi : t.defInv = s.defInv)
    (hoct : t.openCase = s.openCase) : MInv P c t := by
  have hI := inv?_setInv' hv hinv
  have hP := pay?_append hpay
  have hcp : curPay s = v.pay := by unfold curPay; rw [hv]; rfl
  obtain ⟨v1, hv1, hvp, hva⟩ := h.caseInv hoc
  rw [hv] at hv1; cases hv1
  have hback : ∀ p' q', pay? t p' = some q' →
      (p' = s.payments.length + 1 ∧ q' = ⟨s.openCase, .open⟩) ∨
      (p' ≠ s.payments.length + 1 ∧ pay? s p' = some q') := by
    intro p' q' hq'
    rw [hP] at hq'
    split at hq'
    · rename_i e; cases hq'; exact .inl ⟨e, rfl⟩
    · rename_i e; exact .inr ⟨e, hq'⟩
  have hfwd : ∀ p' q', pay? s p' = some q' → pay? t p' = some q' := by
    intro p' q' hq'
    have := (pay?_lt hq').2
    rw [hP, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact hq'
  have noOld : ∀ p' q', pay? s p' = some q' → q'.inv = s.openCase → q'.st = .failed := by
    intro p' q' hq' hi
    cases hst : q'.st with
    | failed => rfl
    | _ =>
      exfalso
      have hnf : q'.st ≠ .failed := by rw [hst]; simp
      have e := h.followed p' q' v hq' hnf (hi ▸ hv) hvp
      rw [hcp] at hcur
      rcases hcur with h0 | hf
      · exact hvp h0
      · rw [e, hq'] at hf; simp at hf; exact hnf hf
  have hat : ∀ j v', inv? t j = some v' →
      (j = s.openCase ∧ v' = { v with pay := s.payments.length + 1, status := .pending }) ∨
      (j ≠ s.openCase ∧ inv? s j = some v') := by
    intro j v' hv'
    obtain ⟨w, hw, rfl⟩ := inv?_back hI hv'
    by_cases e : j = s.openCase
    · exact .inl ⟨e, by simp [e]⟩
    · exact .inr ⟨e, by simp [e, hw]⟩
  refine h.ofShape _ hI ?_ (by omega) hdef hdi hcr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j w hw
    split
    · rename_i e; rw [e, hv] at hw; cases hw; exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro j w j' w' hw hw' hjj ho hd
    obtain ⟨h1, h2, h3, h4⟩ := hd
    have e : j ≠ s.openCase := fun e => h2 e.symm
    simp only [e, ↓reduceIte]
    refine ⟨h1, by rw [hoct]; exact h2, h3, fun p' q' hq' hi' => ?_⟩
    rcases hback p' q' hq' with ⟨_, rfl⟩ | ⟨_, hq''⟩
    · exact absurd hi'.symm e
    · exact h4 p' q' hq'' hi'
  · intro p' q' hq'
    rcases hback p' q' hq' with ⟨_, rfl⟩ | ⟨_, hq''⟩
    · exact ⟨_, inv?_fwd hI hv⟩
    · obtain ⟨w, hw⟩ := h.payInv p' q' hq''
      exact ⟨_, inv?_fwd hI hw⟩
  · intro p' q' v' hq' hnf hv' hp0
    rcases hback p' q' hq' with ⟨e, rfl⟩ | ⟨_, hq''⟩
    · rw [hI, hv] at hv'; simp at hv'; rw [← hv']; exact e.symm
    · rcases hat _ v' hv' with ⟨e, _⟩ | ⟨_, hv''⟩
      · exact absurd (noOld p' q' hq'' e) hnf
      · exact h.followed p' q' v' hq'' hnf hv'' hp0
  · intro p1 q1 p2 q2 v' hq1 hq2 hii hv' hp0
    rcases hat _ v' hv' with ⟨_, rfl⟩ | ⟨e, hv''⟩
    · simp at hp0
    · rcases hback p1 q1 hq1 with ⟨_, rfl⟩ | ⟨_, hr1⟩
      · exact absurd rfl e
      · rcases hback p2 q2 hq2 with ⟨_, rfl⟩ | ⟨_, hr2⟩
        · exact absurd hii e
        · exact h.onlyPay p1 q1 p2 q2 v' hr1 hr2 hii hv'' hp0
  · intro j v' hv' hp0
    rcases hat j v' hv' with ⟨e, rfl⟩ | ⟨_, hv''⟩
    · exact ⟨⟨s.openCase, .open⟩, by rw [hP]; simp, e.symm⟩
    · obtain ⟨q, hq, hqi⟩ := h.payOf j v' hv'' hp0
      exact ⟨q, hfwd _ _ hq, hqi⟩
  · intro j v' q' hv' hf hq'
    rcases hat j v' hv' with ⟨_, rfl⟩ | ⟨_, hv''⟩
    · simp at hf
    · rcases hback _ q' hq' with ⟨e, rfl⟩ | ⟨_, hq''⟩
      · exfalso
        by_cases hp0 : v'.pay = 0
        · omega
        · obtain ⟨q0, hq0, _⟩ := h.payOf j v' hv'' hp0
          have := (pay?_lt hq0).2; omega
      · exact h.failedPay j v' q' hv'' hf hq''
  · intro hc
    rw [hoct] at hc ⊢
    exact ⟨_, inv?_fwd hI hv, by simp, by simpa using hva⟩
  · intro j v' hv' ha
    rcases hat j v' hv' with ⟨_, rfl⟩ | ⟨e, hv''⟩
    · exact absurd ha hva
    · obtain ⟨h1, h2, h3⟩ := h.zeroAmount j v' hv'' ha
      refine ⟨h1, h2, fun p' q' hq' => ?_⟩
      rcases hback p' q' hq' with ⟨_, rfl⟩ | ⟨_, hq''⟩
      · exact fun e' => e e'.symm
      · exact h3 p' q' hq''

/-! ### Bill adopting lost payments -/

/-- A number not in a list is not contained in it. -/
theorem contains_false {L : List Nat} {j : Nat} (e : j ∉ L) : L.contains j = false := by
  cases hc : L.contains j
  · rfl
  · exact absurd (List.contains_iff_mem.1 hc) e

/-- Bill adopting Mollie's lost payments keeps the invariant. -/
theorem MInv.adoptStep {P : Params} {c : Int} {s t : State} {L : List Nat} {choose : Nat → Nat}
    (h : MInv P c s)
    (hL : ∀ i ∈ L, ∃ v, inv? s i = some v ∧ v.pay = 0 ∧ v.amount ≠ 0)
    (hch : ∀ i ∈ L, ∃ q, pay? s (choose i) = some q ∧ q.inv = i ∧ q.st ≠ .failed)
    (hinv : t.invoices = (numbered s).map fun x =>
      if L.contains x.1 then { x.2 with pay := choose x.1, status := .pending } else x.2)
    (hpay : t.payments = s.payments) (hnow : t.now = s.now) (hcr : t.credit = s.credit)
    (hdef : t.deferred = s.deferred) (hdi : t.defInv = s.defInv) (hoct : t.openCase = s.openCase) :
    MInv P c t := by
  let g : Nat → Invoice → Invoice := fun j w =>
    if L.contains j then { w with pay := choose j, status := .pending } else w
  have hI : ∀ j, inv? t j = (inv? s j).map (g j) := inv?_mapNumbered _ hinv
  have hP : ∀ p', pay? t p' = pay? s p' := by intro p'; unfold pay?; rw [hpay]
  have hat : ∀ j v', inv? t j = some v' → ∃ w, inv? s j = some w ∧
      ((j ∈ L ∧ v' = { w with pay := choose j, status := .pending }) ∨ (j ∉ L ∧ v' = w)) := by
    intro j v' hv'
    obtain ⟨w, hw, rfl⟩ := inv?_back hI hv'
    refine ⟨w, hw, ?_⟩
    by_cases e : j ∈ L
    · exact .inl ⟨e, by simp only [g, List.contains_iff_mem.2 e, ↓reduceIte]⟩
    · exact .inr ⟨e, by simp only [g, contains_false e, Bool.false_eq_true, ↓reduceIte]⟩
  have hch0 : ∀ i ∈ L, choose i ≠ 0 := by
    intro i hi; obtain ⟨q, hq, _⟩ := hch i hi; exact Nat.ne_of_gt (pay?_lt hq).1
  refine h.ofShape g hI ?_ (by omega) hdef hdi hcr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j w _
    simp only [g]
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro j w j' w' hw hw' hjj ho hd
    obtain ⟨h1, h2, h3, h4⟩ := hd
    have e : j ∉ L := by
      intro e
      obtain ⟨q, hq, hqi, hnf⟩ := hch j e
      exact hnf (h4 _ q hq hqi)
    have : g j w = w := by simp only [g, contains_false e, Bool.false_eq_true, ↓reduceIte]
    rw [this]
    exact ⟨h1, by rw [hoct]; exact h2, h3, fun p' q' hq' hi' => h4 p' q' (by rw [← hP]; exact hq') hi'⟩
  · intro p' q' hq'
    rw [hP] at hq'
    obtain ⟨w, hw⟩ := h.payInv p' q' hq'
    exact ⟨_, inv?_fwd hI hw⟩
  · intro p' q' v' hq' hnf hv' hp0
    rw [hP] at hq'
    obtain ⟨w, hw, ⟨e, rfl⟩ | ⟨_, rfl⟩⟩ := hat _ v' hv'
    · obtain ⟨w1, hw1, hwp, _⟩ := hL _ e
      rw [hw] at hw1; cases hw1
      obtain ⟨q, hq, hqi, _⟩ := hch _ e
      exact h.onlyPay _ q p' q' w hq hq' hqi (hqi ▸ hw) hwp
    · exact h.followed p' q' v' hq' hnf hw hp0
  · intro p1 q1 p2 q2 v' hq1 hq2 hii hv' hp0
    rw [hP] at hq1 hq2
    obtain ⟨w, hw, ⟨e, rfl⟩ | ⟨_, rfl⟩⟩ := hat _ v' hv'
    · exact absurd hp0 (hch0 _ e)
    · exact h.onlyPay p1 q1 p2 q2 v' hq1 hq2 hii hw hp0
  · intro j v' hv' hp0
    rw [hP]
    obtain ⟨w, hw, ⟨e, rfl⟩ | ⟨_, rfl⟩⟩ := hat _ v' hv'
    · obtain ⟨q, hq, hqi, _⟩ := hch _ e
      exact ⟨q, hq, hqi⟩
    · exact h.payOf j v' hw hp0
  · intro j v' q' hv' hf hq'
    rw [hP] at hq'
    obtain ⟨w, hw, ⟨e, rfl⟩ | ⟨_, rfl⟩⟩ := hat _ v' hv'
    · simp at hf
    · exact h.failedPay j v' q' hw hf hq'
  · intro hc
    rw [hoct] at hc ⊢
    obtain ⟨w, hw, hwp, hwa⟩ := h.caseInv hc
    refine ⟨_, inv?_fwd hI hw, ?_⟩
    simp only [g]
    split
    · rename_i e; exact ⟨hch0 _ (List.contains_iff_mem.1 e), hwa⟩
    · exact ⟨hwp, hwa⟩
  · intro j v' hv' ha
    obtain ⟨w, hw, ⟨e, rfl⟩ | ⟨_, rfl⟩⟩ := hat _ v' hv'
    · obtain ⟨w1, hw1, _, hwa⟩ := hL _ e
      rw [hw] at hw1; cases hw1
      exact absurd ha hwa
    · obtain ⟨h1, h2, h3⟩ := h.zeroAmount j v' hw ha
      exact ⟨h1, h2, fun p' q' hq' => h3 p' q' (by rw [← hP]; exact hq')⟩

/-! ## Every reachable state -/

/-- Before any billing, the invariant holds. -/
theorem minv_init (P : Params) (c : Int) : MInv P c (init c) where
  range := by intro i v hv; simp [inv?, init] at hv
  defMonth := by intro d hd; exact absurd rfl hd
  noDef := fun _ _ => rfl
  defNone := by intro d hd; exact absurd rfl hd
  defSome := by intro d hd; exact absurd rfl hd
  defNewest := by intro d hd; exact absurd rfl hd
  dead := by intro i v j w hv; simp [inv?, init] at hv
  payInv := by intro p q hq; simp [pay?, init] at hq
  followed := by intro p q v hq; simp [pay?, init] at hq
  onlyPay := by intro p q p' q' v hq; simp [pay?, init] at hq
  payOf := by intro i v hv; simp [inv?, init] at hv
  failedPay := by intro i v q hv; simp [inv?, init] at hv
  caseInv := by intro hc; exact absurd rfl hc
  zeroAmount := by intro i v hv; simp [inv?, init] at hv
  sum := by simp [creditSum, init]

/-- A small bill has usage, and its month is on no failed invoice. -/
theorem small_facts {P : Params} {s : State} {m : Nat} {D : List Nat} (h : small P s m D = true) :
    P.amt m ≠ 0 ∧ failedHere s m = false := by
  unfold small at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.2⟩

/-- When Bill defers a month, it has usage, is on no failed invoice, and no later month is billed. -/
theorem defers_facts {P : Params} {s : State} {m : Nat} {D : List Nat} (h : defers P s m D = true) :
    P.amt m ≠ 0 ∧ failedHere s m = false ∧ laterBilled s m = false := by
  unfold defers at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨(small_facts h.1.1.1).1, (small_facts h.1.1.1).2, h.2⟩

/-- Every step keeps the invariant. -/
theorem MInv.step {P : Params} {c : Int} {s t : State} (hst : Step P s t) (h : MInv P c s) :
    MInv P c t := by
  cases hst with
  | timePasses => exact h.tick
  | billAdopts m choose _ _ _ _ hch =>
    refine h.adoptStep (L := lost s (replaced s m (openDefs s m))) (choose := choose) ?_ ?_
      rfl rfl rfl rfl rfl rfl rfl
    · intro i hi; obtain ⟨_, v, hv, h1, h2, _⟩ := mem_lost.1 hi; exact ⟨v, hv, h1, h2⟩
    · intro i hi; exact mem_lostPays.1 (hch i hi)
  | billRefuses m => exact { h with }
  | billDefers m hm hex hd _ _ _ hdef =>
    obtain ⟨ha, hf, hlb⟩ := defers_facts hdef
    have hno : s.deferred m = .no := by
      rcases hd with hd | hd
      · exact hd
      · rw [hlb] at hd; cases hd
    exact h.deferAs .auto hm ha hno (no_invoice_covers hex hf)
  | billInvoices m o hm hex _ hl hpos hgap _ =>
    obtain ⟨st, p, x, hinv, hpay, hcr, hnow, hdef, hoc, hdi, hx, hp, hfail, hzero⟩ :=
      invoice_shape P s m (openDefs s m) (replaced s m (openDefs s m)) o
    exact h.invoiceStep hm hex hl hpos hgap rfl rfl rfl rfl hinv hpay hcr hnow hdef hoc hdi hx hp
      hfail hzero
  | adminDefers m hm hex hno _ _ _ hsmall _ =>
    obtain ⟨ha, hf⟩ := small_facts hsmall
    exact h.deferAs .admin hm ha hno (no_invoice_covers hex hf)
  | mollieSettles p q st hq ho _ => exact h.setPaymentStep hq ho
  | webhook p q i v stored hq _ hfind =>
    obtain ⟨hv, hvp⟩ := find?_some hfind
    have hp0 : p ≠ 0 := Nat.ne_of_gt (pay?_lt hq).1
    obtain ⟨q', hq', hqi⟩ := h.payOf i v hv (by rw [hvp]; exact hp0)
    rw [hvp, hq] at hq'; cases hq'
    exact h.settleStep stored hq hqi hv ⟨rfl, rfl, rfl, rfl⟩ hvp (.inl hvp)
      (fun hf => h.failedPay i v q hv hf (by rw [hvp]; exact hq))
      (fun j w hw hij ho => ⟨rfl, (h.dead i v j w hv hw hij ho).2.2.2 p q hq hqi⟩)
  | webhookAdopts p q v stored hq _ _ hv hv0 _ hrep =>
    refine h.settleStep stored hq rfl hv ⟨rfl, rfl, rfl, rfl⟩ rfl (.inr hv0)
      (fun hf => by simp at hf) ?_
    intro j w hw hij ho
    exfalso
    have := replacedByNewer_iff.2 ⟨v, j, w, hv, hw, hij, ho.1, ho.2⟩
    rw [hrep] at this; cases this
  | customerSettlesPaid v stored hoc _ hv _ _ =>
    exact h.customerSettlesPaidStep hoc hv rfl rfl rfl rfl rfl rfl rfl
  | customerPaysOutstanding v hoc _ hv _ hcur =>
    exact h.customerPaysStep hoc hv hcur rfl rfl rfl rfl rfl rfl rfl
  | dunningGivesUp v _ _ _ _ => exact h.closeCase rfl rfl rfl rfl rfl rfl rfl
  | dunningSeesPaid v _ _ _ => exact h.closeCase rfl rfl rfl rfl rfl rfl rfl
  | dunningSettlesPaid v stored hoc hv _ hpaid =>
    have hcp : curPay s = v.pay := by unfold curPay; rw [hv]; rfl
    obtain ⟨w, hw, hwp, _⟩ := h.caseInv hoc
    rw [hv] at hw; cases hw
    unfold paidAtMollie at hpaid
    cases hq : pay? s (curPay s) with
    | none => rw [hq] at hpaid; cases hpaid
    | some q =>
      have hq' := hq
      rw [hcp] at hq'
      obtain ⟨q', hq'', hqi⟩ := h.payOf _ v hv hwp
      rw [hq'] at hq''; cases hq''
      exact h.settleStep stored hq hqi hv ⟨rfl, rfl, rfl, rfl⟩ hcp.symm (.inl hcp.symm)
        (fun hf => h.failedPay _ v q hv hf hq')
        (fun j w hw hij ho => absurd rfl (h.dead _ v j w hv hw hij ho).2.1)

/-- The invariant holds in every reachable state. -/
theorem minv_reachable {P : Params} {c : Int} {s : State} (h : Reachable P c s) : MInv P c s := by
  induction h with
  | init => exact minv_init P c
  | step _ hst ih => exact ih.step hst

/-! ## The rules -/

/-- A list with no repeats whose elements are all equal has at most one. -/
theorem length_le_one {L : List Nat} (hn : L.Nodup) (h : ∀ a ∈ L, ∀ b ∈ L, a = b) : L.length ≤ 1 := by
  match L, hn, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: T, hn, h =>
    exfalso
    have e := h a (by simp) b (by simp)
    subst e
    simp at hn

/-- The invoice numbers are 1 to the number of invoices. -/
theorem numbered_map_fst (s : State) :
    (numbered s).map Prod.fst = List.range' 1 s.invoices.length := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map, numbered_getElem?]
  by_cases hk : k < s.invoices.length
  · rw [List.getElem?_range' hk, List.getElem?_eq_getElem hk]; simp; omega
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]; rfl

/-- The invoices on `onLive` are those that hold the month and count. -/
theorem mem_onLive {s : State} {m i : Nat} :
    i ∈ onLive s m ↔ ∃ v, inv? s i = some v ∧ v.covers m = true ∧ live s i v = true := by
  simp only [onLive, List.mem_map, List.mem_filter, Prod.exists, mem_numbered, Bool.and_eq_true]
  constructor
  · rintro ⟨j, v, ⟨hv, hc, hl⟩, rfl⟩; exact ⟨v, hv, hc, hl⟩
  · rintro ⟨v, hv, hc, hl⟩; exact ⟨i, v, ⟨hv, hc, hl⟩, rfl⟩

/-- No invoice is on `onLive` twice. -/
theorem onLive_nodup (s : State) (m : Nat) : (onLive s m).Nodup := by
  unfold onLive
  refine List.Nodup.sublist (List.filter_sublist.map _) ?_
  rw [numbered_map_fst]; exact List.nodup_range' 1

/-- A failed invoice nothing collects holds month `m`: it waits for an admin's Bill. -/
def toBillAgain (s : State) (m : Nat) : Bool :=
  (numbered s).any fun (i, v) => v.covers m && uncollected s i

/-- Every month with usage, once billed or deferred, is on exactly one invoice that counts and its
deferral is not open; or it is on none, and its deferral is open or a failed invoice nothing
collects holds it, waiting to be billed again. -/
def MonthAccounted (P : Params) (s : State) : Prop :=
  ∀ m, (s.deferred m != .no || s.invoices.any (·.covers m)) = true → P.amt m ≠ 0 →
    ((onLive s m).length = 1 ∧ openDeferral s m = false) ∨
    (onLive s m = [] ∧ (openDeferral s m = true ∨ toBillAgain s m = true))

/-- **Every month is accounted for.** In every reachable state, for any number of months, each
month with usage that was billed or deferred is on exactly one invoice that counts, or on none and
still open or waiting to be billed again. -/
theorem monthAccounted_invariant (h : Reachable P c s) : MonthAccounted P s := by
  have hi := minv_reachable h
  intro m htouch _
  by_cases hL : ∃ i v, inv? s i = some v ∧ v.covers m = true ∧ live s i v = true
  · obtain ⟨i, v, hv, hc, hl⟩ := hL
    left
    refine ⟨?_, ?_⟩
    · have hle := length_le_one (onLive_nodup s m) (by
        intro a ha b hb
        obtain ⟨va, hva, hca, hla⟩ := mem_onLive.1 ha
        obtain ⟨vb, hvb, hcb, hlb⟩ := mem_onLive.1 hb
        by_cases e : a = b
        · exact e
        · have := hi.not_both_live hva hvb e (overlaps_of_covers hca hcb) hla
          rw [hlb] at this; cases this)
      have hmem : i ∈ onLive s m := mem_onLive.2 ⟨v, hv, hc, hl⟩
      have : (onLive s m).length ≠ 0 := by
        intro e; rw [List.length_eq_zero_iff] at e; rw [e] at hmem; cases hmem
      omega
    · cases ho : openDeferral s m
      · rfl
      · have := hi.open_not_live ho hv hc; rw [hl] at this; cases this
  · right
    have hnil : onLive s m = [] := by
      cases e : onLive s m with
      | nil => rfl
      | cons a T =>
        exfalso
        have : a ∈ onLive s m := by rw [e]; simp
        obtain ⟨va, hva, hca, hla⟩ := mem_onLive.1 this
        exact hL ⟨a, va, hva, hca, hla⟩
    refine ⟨hnil, ?_⟩
    by_cases hcov : ∃ i v, inv? s i = some v ∧ v.covers m = true
    · obtain ⟨i, v, hv, hc⟩ := hcov
      right
      have hl : live s i v = false := by
        cases hl : live s i v
        · rfl
        · exact absurd ⟨i, v, hv, hc, hl⟩ hL
      obtain ⟨hf, ho⟩ := live_eq_false.1 hl
      simp only [toBillAgain, List.any_eq_true, Prod.exists, Bool.and_eq_true, mem_numbered]
      exact ⟨i, v, hv, hc, uncollected_iff.2 ⟨v, hv, hf, ho⟩⟩
    · left
      have hd : s.deferred m ≠ .no := by
        intro hd
        simp only [hd, bne_self_eq_false, Bool.false_or, List.any_eq_true] at htouch
        obtain ⟨v, hv, hc⟩ := htouch
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hv
        exact hcov ⟨k + 1, v, by rw [inv?_eq_some]; simpa using hk, hc⟩
      have h0 : s.defInv m = 0 := by
        cases e : s.defInv m with
        | zero => rfl
        | succ n =>
          exfalso
          obtain ⟨v, hv, hc⟩ := hi.defSome m hd (by rw [e]; simp)
          exact hcov ⟨_, v, hv, hc⟩
      exact openDeferral_iff.2 ⟨hd, .inl h0⟩

/-- The payments Mollie has collected for month `m`. -/
def settledPays (s : State) (m : Nat) : List Nat :=
  (List.range' 1 s.payments.length).filter fun p =>
    match pay? s p with
    | some q => q.st == .paid && ((inv? s q.inv).map (·.covers m)).getD false
    | none => false

/-- The invoices for month `m` paid by credit alone. -/
def creditPaid (s : State) (m : Nat) : List Nat :=
  (List.range' 1 s.invoices.length).filter fun i =>
    match inv? s i with
    | some v => v.covers m && v.status == .paid && v.amount == 0
    | none => false

/-- No month is paid twice: by two payments, or by a payment and credit. -/
def PaidOnce (s : State) : Prop := ∀ m, (settledPays s m).length + (creditPaid s m).length ≤ 1

/-- The paid payments for a month are those whose invoice holds it. -/
theorem mem_settledPays {s : State} {m p : Nat} :
    p ∈ settledPays s m ↔ ∃ q v, pay? s p = some q ∧ q.st = .paid ∧ inv? s q.inv = some v ∧
      v.covers m = true := by
  unfold settledPays
  rw [List.mem_filter, List.mem_range']
  constructor
  · rintro ⟨_, h⟩
    split at h
    · rename_i q hq
      cases hv : inv? s q.inv with
      | none => rw [hv] at h; simp at h
      | some v => rw [hv] at h; simp at h; exact ⟨q, v, hq, h.1, hv, h.2⟩
    · cases h
  · rintro ⟨q, v, hq, hst, hv, hc⟩
    have := pay?_lt hq
    refine ⟨⟨p - 1, by omega, by omega⟩, ?_⟩
    rw [hq]; simp [hv, hst, hc]

/-- The invoices paid by credit for a month hold it, are paid, and charge nothing. -/
theorem mem_creditPaid {s : State} {m i : Nat} :
    i ∈ creditPaid s m ↔ ∃ v, inv? s i = some v ∧ v.covers m = true ∧ v.status = .paid ∧
      v.amount = 0 := by
  unfold creditPaid
  rw [List.mem_filter, List.mem_range']
  constructor
  · rintro ⟨_, h⟩
    split at h
    · rename_i v hv; simp at h; exact ⟨v, hv, h.1.1, h.1.2, h.2⟩
    · cases h
  · rintro ⟨v, hv, hc, hst, ha⟩
    have := inv?_lt hv
    refine ⟨⟨i - 1, by omega, by omega⟩, ?_⟩
    rw [hv]; simp [hc, hst, ha]

/-- Two invoices that hold a common month and are not dead are the same. -/
theorem MInv.same_of_covers {P : Params} {c : Int} {s : State} (h : MInv P c s) {i j m : Nat}
    {v w : Invoice} (hv : inv? s i = some v) (hw : inv? s j = some w) (hcv : v.covers m = true)
    (hcw : w.covers m = true) (nv : ¬ Dead s i v) (nw : ¬ Dead s j w) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | e | hlt
  · exact absurd (h.dead i v j w hv hw hlt (overlaps_of_covers hcv hcw)) nv
  · exact e
  · exact absurd (h.dead j w i v hw hv hlt (overlaps_of_covers hcw hcv)) nw

/-- **Paid once.** In every reachable state, for any number of months, invoices and payments, no
month is paid by two payments, or by a payment and by credit. -/
theorem paidOnce_invariant (h : Reachable P c s) : PaidOnce s := by
  have hi := minv_reachable h
  intro m
  have paidND : ∀ p q i v, pay? s p = some q → q.st = .paid → q.inv = i → inv? s i = some v →
      ¬ Dead s i v := by
    intro p q i v hq hst hqi _ hd
    have := hd.2.2.2 p q hq hqi; rw [hst] at this; cases this
  have creditND : ∀ i v, inv? s i = some v → v.status = .paid → ¬ Dead s i v := by
    intro i v _ hst hd; have := hd.1; rw [hst] at this; cases this
  have hS : (settledPays s m).length ≤ 1 := by
    refine length_le_one (List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)) ?_
    intro a ha b hb
    obtain ⟨qa, va, hqa, hsa, hva, hca⟩ := mem_settledPays.1 ha
    obtain ⟨qb, vb, hqb, hsb, hvb, hcb⟩ := mem_settledPays.1 hb
    have e := hi.same_of_covers hva hvb hca hcb (paidND a qa _ va hqa hsa rfl hva)
      (paidND b qb _ vb hqb hsb rfl hvb)
    rw [← e] at hvb; rw [hva] at hvb; cases hvb
    have hnfa : qa.st ≠ .failed := by rw [hsa]; simp
    have hnfb : qb.st ≠ .failed := by rw [hsb]; simp
    by_cases hp0 : va.pay = 0
    · exact hi.onlyPay a qa b qb va hqa hqb e hva hp0
    · rw [← hi.followed a qa va hqa hnfa hva hp0]
      exact hi.followed b qb va hqb hnfb (e ▸ hva) hp0
  have hC : (creditPaid s m).length ≤ 1 := by
    refine length_le_one (List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)) ?_
    intro a ha b hb
    obtain ⟨va, hva, hca, hsa, _⟩ := mem_creditPaid.1 ha
    obtain ⟨vb, hvb, hcb, hsb, _⟩ := mem_creditPaid.1 hb
    exact hi.same_of_covers hva hvb hca hcb (creditND a va hva hsa) (creditND b vb hvb hsb)
  have hboth : settledPays s m = [] ∨ creditPaid s m = [] := by
    cases e1 : settledPays s m with
    | nil => exact .inl rfl
    | cons a T =>
      right
      cases e2 : creditPaid s m with
      | nil => rfl
      | cons b U =>
        exfalso
        have ha : a ∈ settledPays s m := by rw [e1]; simp
        have hb : b ∈ creditPaid s m := by rw [e2]; simp
        obtain ⟨qa, va, hqa, hsa, hva, hca⟩ := mem_settledPays.1 ha
        obtain ⟨vb, hvb, hcb, hsb, hab⟩ := mem_creditPaid.1 hb
        have e := hi.same_of_covers hva hvb hca hcb (paidND a qa _ va hqa hsa rfl hva)
          (creditND b vb hvb hsb)
        exact (hi.zeroAmount b vb hvb hab).2.2 a qa hqa e
  rcases hboth with e | e <;> rw [e] <;> simp <;> omega

/-- A failed invoice nothing collects, one of whose months is on an invoice that counts: its credit
should be back on the account. -/
def superseded (s : State) (i : Nat) (v : Invoice) : Bool :=
  uncollected s i && (numbered s).any fun (j, w) =>
    w.first ≤ v.last && v.first ≤ w.last && live s j w

/-- Credit is never created or lost: the account, plus what the invoices hold, except a superseded
invoice, is the credit the customer started with. -/
def CreditKept (s : State) (c : Int) : Prop :=
  s.credit + ((((numbered s).filter fun x => !superseded s x.1 x.2).map fun x => x.2.credit).sum : Nat)
    = c

/-- Leaving out elements that add zero keeps a sum. -/
theorem sum_filter_zero {α : Type} (L : List α) (g : α → Bool) (f : α → Nat)
    (h : ∀ x ∈ L, g x = true → f x = 0) :
    ((L.filter fun x => !g x).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hg : g x
    · simp [hg, ih']
    · simp [hg, ih', h x (by simp) hg]

/-- **Credit is kept.** In every reachable state, for any number of months and bills, the account's
credit plus what the invoices hold (but not superseded ones) is what the customer started with. -/
theorem creditKept_invariant (h : Reachable P c s) : CreditKept s c := by
  have hi := minv_reachable h
  unfold CreditKept
  rw [sum_filter_zero]
  · have : ((numbered s).map fun x => x.2.credit) = s.invoices.map Invoice.credit := by
      rw [← numbered_map_snd, List.map_map]; rfl
    rw [this]; exact hi.sum
  · rintro ⟨i, v⟩ hx hs
    have hv := mem_numbered.1 hx
    simp only [superseded, Bool.and_eq_true, List.any_eq_true, Prod.exists, mem_numbered,
      decide_eq_true_eq] at hs
    obtain ⟨hu, j, w, hw, ⟨h1, h2⟩, hl⟩ := hs
    obtain ⟨v', hv', hf, hoc⟩ := uncollected_iff.1 hu
    rw [hv] at hv'; cases hv'
    have hli : live s i v = false := live_eq_false.2 ⟨hf, hoc⟩
    rcases Nat.lt_trichotomy i j with hlt | e | hlt
    · exact (hi.dead i v j w hv hw hlt ⟨h1, h2⟩).2.2.1
    · subst e; rw [hv] at hw; cases hw; rw [hli] at hl; cases hl
    · have := (hi.dead j w i v hw hv hlt ⟨h2, h1⟩).not_live
      rw [this] at hl; cases hl

/-- Bill `m` can act: it is finished, on no invoice that counts, not deferred or a later month is
billed, and there is something to bill. One of Bill's four outcomes is then a step
(`canBill_step`). -/
def CanBill (P : Params) (s : State) (m : Nat) : Prop :=
  m < s.now ∧ existing s m = false ∧ (s.deferred m = .no ∨ laterBilled s m = true) ∧
    0 < P.amt m + amtOf P (openDefs s m)

/-- When Bill `m` can act, it adopts lost payments, refuses, defers or invoices. -/
theorem canBill_step {P : Params} {s : State} {m : Nat} (h : CanBill P s m) :
    (∃ choose, Step P s (adopt s (lost s (replaced s m (openDefs s m))) choose)) ∨
    Step P s (refuse P s m (openDefs s m)) ∨ Step P s (deferAs s m .auto) ∨
    ∃ o, Step P s (invoice P s m (openDefs s m) (replaced s m (openDefs s m)) o) := by
  obtain ⟨hm, hex, hd, hpos⟩ := h
  by_cases hl : lost s (replaced s m (openDefs s m)) = []
  · by_cases hg : gap P m (openDefs s m) = []
    · cases hdf : defers P s m (openDefs s m)
      · exact .inr (.inr (.inr ⟨.created, .billInvoices s m .created hm hex hd hl hpos hg hdf⟩))
      · exact .inr (.inr (.inl (.billDefers s m hm hex hd hl hpos hg hdf)))
    · exact .inr (.inl (.billRefuses s m hm hex hd hl hpos hg))
  · refine .inl ⟨fun i => (lostPays s i).headD 0, .billAdopts s m _ hm hex hd hl ?_⟩
    intro i hi
    obtain ⟨_, _, _, _, _, hne⟩ := mem_lost.1 hi
    cases e : lostPays s i with
    | nil => exact absurd e hne
    | cons a T => simp

/-- No deferred month is left with nothing to bill it: once a later month is billed, Bill of the
month itself can act. -/
def DeferralBillable (P : Params) (s : State) : Prop :=
  ∀ d, openDeferral s d = true → laterBilled s d = true → CanBill P s d

/-- **Deferrals stay billable.** In every reachable state, a deferral that is open while a later
month is billed can be billed by itself. -/
theorem deferralBillable_invariant (h : Reachable P c s) : DeferralBillable P s := by
  have hi := minv_reachable h
  intro d ho hlb
  have hd := (openDeferral_iff.1 ho).1
  obtain ⟨hdn, ha⟩ := hi.defMonth d hd
  refine ⟨hdn, ?_, .inr hlb, by omega⟩
  cases hex : existing s d
  · rfl
  · obtain ⟨i, v, hv, hc, hl⟩ := existing_iff.1 hex
    have := hi.open_not_live ho hv hc
    rw [hl] at this; cases this

/-! ## The deferral age as first worded -/

/-- No open deferral is older than the cap allows while the customer has a database: more than the
cap of finished months after it, none of which billed it. Admin deferrals included. -/
def DeferralAgeAsWorded (P : Params) (s : State) : Prop :=
  P.hasDb s.now = true → ∀ d, openDeferral s d = true → s.now - 1 - P.cap ≤ d

/-- One small month, as the TLA+ configs scale it. -/
def oneSmallMonth : Params := ⟨fun m => if m = 1 then 2 else 0, 8, 2, fun _ => true⟩

/-- **As first worded, the deferral age breaks, by design.** Bill defers a small month; billing is
an admin's click, and no later month has usage, so nothing bills it while months pass. -/
theorem deferralAgeAsWorded_breaks :
    ∃ s, Reachable oneSmallMonth 0 s ∧ ¬ DeferralAgeAsWorded oneSmallMonth s := by
  have r1 : Reachable oneSmallMonth 0 (deferAs (init 0) 1 .auto) :=
    .step .init (.billDefers _ 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
  refine ⟨tick (tick (tick (deferAs (init 0) 1 .auto))),
    .step (.step (.step r1 (.timePasses _)) (.timePasses _)) (.timePasses _), fun h => ?_⟩
  have := h rfl 1 (by decide)
  revert this; decide

end ZektorVerified.Processes.BillingDeferrals
