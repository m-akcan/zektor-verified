import ZektorVerified.Billing

/-!
# Storage growth

How a Zektor database's storage grows, what the part above its plan costs, and how large the pool
on its node is made, as the backend's `StorageGrowthService`, `InstanceScaler`,
`BackupService` and `StoragePoolService` compute them.

Units: storage in MB, of which 1024 make a GB, as the backend counts; money in cents.

The backend keeps two sizes for a database:
* `asked`: what its cluster was last asked for (`ContainerConfig.StorageMb`);
* `confirmed`: what its volume was last seen to have, which is billed (`DBStorageLimitMb`).

They differ after a grow or plan change whose wait for the volume failed: the next one finishes
it. A database is created with the two equal, and every operation keeps `confirmed ≤ asked`.
-/

namespace ZektorVerified.Storage

/-! ## Whole GB, and the charge above the plan -/

/-- `mb` in whole GB, rounded up: `(int)Math.Ceiling(mb / 1024.0)`. -/
def gbOf (mb : Nat) : Nat := (mb + 1023) / 1024

/-- GB above the plan: `Math.Max(0, sizeGb - planGb)`. -/
def abovePlanGb (sizeGb planGb : Nat) : Nat := sizeGb - planGb

/-- What storage above the plan costs a month, in cents, at €0.15 a GB: `AbovePlanMonthlyEur`. -/
def abovePlanCents (sizeGb planGb : Nat) : Nat := 15 * abovePlanGb sizeGb planGb

/-- Storage at or below the plan costs nothing, and anything above it costs something. -/
theorem abovePlan_zero_iff : abovePlanCents sizeGb planGb = 0 ↔ sizeGb ≤ planGb := by
  unfold abovePlanCents abovePlanGb; omega

/-- More storage never costs less, and a plan that includes more never charges more. -/
theorem abovePlan_mono (hs : sizeGb ≤ sizeGb') (hp : planGb' ≤ planGb) :
    abovePlanCents sizeGb planGb ≤ abovePlanCents sizeGb' planGb' := by
  unfold abovePlanCents abovePlanGb; omega

/-- More MB never round to fewer whole GB. -/
theorem gbOf_mono (h : a ≤ b) : gbOf a ≤ gbOf b := Nat.div_le_div_right (by omega)

/-! ## Storage above the plan, prorated

`BillingPricing.StorageLines` bills a stretch of `h` of the period's `H` hours with GB above the
plan on `c` copies at `aboveGb * 0.15 * (h / H) * c` (`StorageCostExact`): the plan's proration
with `abovePlanCents` as the monthly price. A line is one stretch, or a run of written-data
stretches summed; a database's storage lines are rounded once as a group and split across them
(`InvoicePlanner.AppendLines`, the group arithmetic of `Billing`), so a group of one stretch is
`ApplyVat(net, rate).Gross`. -/

/-- What a stretch of storage above the plan costs, gross, in cents: `sizeGb` against a plan of
`planGb`, on `c` copies, for `h` of the period's `H` hours, at VAT `r`. -/
def storageStretchGross (sizeGb planGb c h H r : Nat) : Nat :=
  Billing.stretchGross (abovePlanCents sizeGb planGb) c h H r

/-- What a whole month of storage above the plan costs, gross, in cents. -/
def storageMonthGross (sizeGb planGb c r : Nat) : Nat :=
  Billing.monthGross (abovePlanCents sizeGb planGb) c r

/-- **Storage above the plan is prorated like a plan.** A stretch of `h ≤ H` hours costs between
nothing and the whole month, no time costs nothing, and more hours never cost less. -/
theorem storageProration (hH : 0 < H) (hh : h ≤ H) :
    storageStretchGross sizeGb planGb c h H r ≤ storageMonthGross sizeGb planGb c r ∧
    (∀ h', h ≤ h' → storageStretchGross sizeGb planGb c h H r ≤ storageStretchGross sizeGb planGb c h' H r) ∧
    storageStretchGross sizeGb planGb c 0 H r = 0 :=
  Billing.proration hH hh

/-- The whole period costs the month: €0.15 a GB above the plan for each copy, before VAT. -/
theorem storageStretch_full (hH : 0 < H) :
    storageStretchGross sizeGb planGb c H H r = storageMonthGross sizeGb planGb c r ∧
    storageMonthGross sizeGb planGb c 0 = 15 * (sizeGb - planGb) * c :=
  ⟨Billing.stretchGross_full hH, Billing.monthGross_no_vat⟩

/-- **More GB never cost less.** For the same hours, more storage, or a plan that includes
less, never makes a stretch cheaper. -/
theorem storageStretch_mono_gb (hH : 0 < H) (hs : sizeGb ≤ sizeGb') (hp : planGb' ≤ planGb) :
    storageStretchGross sizeGb planGb c h H r ≤ storageStretchGross sizeGb' planGb' c h H r := by
  unfold storageStretchGross Billing.stretchGross
  apply Billing.roundHalfEven_mono (Nat.mul_pos hH (by decide))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (abovePlan_mono hs hp)))

/-- Storage at or below the plan costs nothing, for any stretch. -/
theorem storageStretch_atPlan (hs : sizeGb ≤ planGb) :
    storageStretchGross sizeGb planGb c h H r = 0 := by
  unfold storageStretchGross Billing.stretchGross
  rw [abovePlan_zero_iff.mpr hs, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  exact Billing.roundHalfEven_zero

/-! ## A database's storage -/

/-- A database's storage: what its cluster was asked for, and what was confirmed. -/
structure Disk where
  asked : Nat
  confirmed : Nat

/-- The invariant: nothing is confirmed that the cluster wasn't asked for. -/
def Disk.ok (d : Disk) : Prop := d.confirmed ≤ d.asked

/-- How a step that changes the volume ended. -/
inductive Outcome
  /-- The volume showed the new size. -/
  | confirmed
  /-- The cluster was asked for it, and the wait for the volume failed. -/
  | unconfirmed
  /-- It failed before anything was recorded. -/
  | failed

/-- `GrowJobAsync` to `sizeGb`: to that, or to what an unfinished grow already asked for. -/
def grow (d : Disk) (sizeGb : Nat) : Outcome → Disk
  | o =>
    let newMb := max (sizeGb * 1024) d.asked
    if newMb ≤ d.confirmed then d
    else match o with
      | .confirmed => ⟨newMb, newMb⟩
      | .unconfirmed => ⟨newMb, d.confirmed⟩
      | .failed => d

/-- What a plan change asks for (`BuildScaledConfig`): the plan's storage, or what has grown
beyond it, the larger of the two. -/
def keptMb (askedMb planMb : Nat) : Nat := max askedMb planMb

/-- A plan change to a plan including `planMb` (`ScaleAsync` with `ConfirmStorageAsync`). -/
def planChange (d : Disk) (planMb : Nat) : Outcome → Disk
  | .failed => d
  | .confirmed => ⟨keptMb d.asked planMb, keptMb d.asked planMb⟩
  | .unconfirmed =>
    if keptMb d.asked planMb ≤ d.confirmed then ⟨keptMb d.asked planMb, keptMb d.asked planMb⟩
    else ⟨keptMb d.asked planMb, d.confirmed⟩

/-- A restore into a new database, which is made as large as its source when that is larger
(`GrowRestoreTargetAsync`). -/
def restore (d : Disk) (sourceMb : Nat) : Disk :=
  if d.asked < sourceMb then ⟨sourceMb, sourceMb⟩ else d

/-- Everything that changes a database's storage. -/
inductive Op
  | grow (sizeGb : Nat) (o : Outcome)
  | planChange (planMb : Nat) (o : Outcome)
  | restore (sourceMb : Nat)

def step (d : Disk) : Op → Disk
  | .grow s o => grow d s o
  | .planChange p o => planChange d p o
  | .restore s => restore d s

def run (d : Disk) (ops : List Op) : Disk := ops.foldl step d

/-- A plan change keeps grown storage: it asks for the larger of the storage and the plan's. -/
theorem planChange_keeps_grown (d : Disk) (planMb : Nat) (o : Outcome) (h : o ≠ .failed) :
    (planChange d planMb o).asked = max d.asked planMb := by
  cases o <;> simp only [planChange, keptMb]
  · by_cases hc : max d.asked planMb ≤ d.confirmed <;> simp only [hc, ite_true, ite_false]
  · exact absurd rfl h

/-- One grow, plan change or restore, whatever its outcome, shrinks neither size and keeps
confirmed ≤ asked. -/
theorem step_grows (op : Op) (h : d.ok) :
    (step d op).ok ∧ d.asked ≤ (step d op).asked ∧ d.confirmed ≤ (step d op).confirmed := by
  unfold Disk.ok at *
  cases op with
  | grow s o =>
    simp only [step, grow]
    split
    · omega
    · cases o <;> simp only <;> omega
  | planChange p o =>
    cases o <;> simp only [step, planChange, keptMb]
    · omega
    · by_cases hc : max d.asked p ≤ d.confirmed <;> simp only [hc, ite_true, ite_false] <;> omega
    · omega
  | restore s =>
    simp only [step, restore]
    split <;> (try simp only) <;> omega

/-- Storage never shrinks: from any database that keeps the invariant, no sequence of grows,
plan changes and restores, whatever their outcome, makes what its cluster asks for or what is
confirmed smaller; and the invariant still holds. -/
theorem storage_never_shrinks (ops : List Op) (h : d.ok) :
    (run d ops).ok ∧ d.asked ≤ (run d ops).asked ∧ d.confirmed ≤ (run d ops).confirmed := by
  induction ops generalizing d with
  | nil => exact ⟨h, Nat.le_refl _, Nat.le_refl _⟩
  | cons op ops ih =>
    have ⟨h1, a1, c1⟩ := step_grows op h
    have ⟨h2, a2, c2⟩ := ih h1
    exact ⟨h2, Nat.le_trans a1 a2, Nat.le_trans c1 c2⟩

/-- On the same plan, no sequence of operations lowers the charge for storage above it. -/
theorem charge_never_falls (ops : List Op) (planGb : Nat) (h : d.ok) :
    abovePlanCents (gbOf d.confirmed) planGb ≤ abovePlanCents (gbOf (run d ops).confirmed) planGb :=
  abovePlan_mono (gbOf_mono (storage_never_shrinks ops h).2.2) (Nat.le_refl _)

/-- An operation within `limitMb`: a grow the API accepts (`sizeGb` at most `MaxSizeGb`), a plan
or a restore source no larger. -/
def Op.within (limitMb : Nat) : Op → Prop
  | .grow s _ => s * 1024 ≤ limitMb
  | .planChange p _ => p ≤ limitMb
  | .restore s => s ≤ limitMb

/-- Storage stays within the limit: a database within it stays within it through any sequence of
operations within it. -/
theorem storage_within_limit (ops : List Op) (h : d.ok) (hd : d.asked ≤ limitMb)
    (hops : ∀ op ∈ ops, op.within limitMb) :
    (run d ops).confirmed ≤ (run d ops).asked ∧ (run d ops).asked ≤ limitMb := by
  induction ops generalizing d with
  | nil => exact ⟨h, hd⟩
  | cons op ops ih =>
    apply ih (step_grows op h).1 _ (fun o ho => hops o (List.mem_cons_of_mem _ ho))
    have hw := hops op List.mem_cons_self
    unfold Disk.ok at h
    cases op with
    | grow s o =>
      simp only [Op.within] at hw
      simp only [step, grow]
      split
      · omega
      · cases o <;> simp only <;> omega
    | planChange p o =>
      simp only [Op.within] at hw
      cases o <;> simp only [step, planChange, keptMb]
      · omega
      · by_cases hc : max d.asked p ≤ d.confirmed <;> simp only [hc, ite_true, ite_false] <;> omega
      · omega
    | restore s =>
      simp only [Op.within] at hw
      simp only [step, restore]
      split <;> (try simp only) <;> omega

/-! ## The pool on a node

A node's pool backs every GB sold on it: a database's storage (what its cluster was asked for),
a branch clone's written data, and a high-availability copy like a database. -/

/-- The pool, in GB, for `mb` sold on a node (`RequiredSizeGb`): a fifth on top, rounded up to a
whole GB, then up to a step of 10 GB, and at least 10 GB. -/
def poolGb (mb : Nat) : Nat := max 10 (10 * (((6 * mb + 5119) / 5120 + 9) / 10))

/-- The pool backs everything sold, with a fifth on top: `1.2 · mb ≤ 1024 · poolGb mb`. -/
theorem poolGb_covers (mb : Nat) : 6 * mb ≤ 5120 * poolGb mb := by
  unfold poolGb; omega

/-- A pool is at least 10 GB and grows in steps of 10 GB. -/
theorem poolGb_steps (mb : Nat) : 10 ≤ poolGb mb ∧ poolGb mb % 10 = 0 := by
  unfold poolGb; omega

/-- It is the smallest such pool. -/
theorem poolGb_least (h10 : 10 ≤ g) (hstep : g % 10 = 0) (hcov : 6 * mb ≤ 5120 * g) :
    poolGb mb ≤ g := by
  unfold poolGb; omega

/-- Selling more never asks for a smaller pool. -/
theorem poolGb_mono (h : mb ≤ mb') : poolGb mb ≤ poolGb mb' := by
  unfold poolGb; omega

/-- A node: its pool volume and what is sold on it. -/
structure Node where
  volumeGb : Nat
  soldMb : Nat

/-- The pool backs what is sold, with a fifth on top. -/
def Node.backs (n : Node) : Prop := 6 * n.soldMb ≤ 5120 * n.volumeGb

/-- `EnsureRoomAsync` for `extraMb` about to be sold: the volume grows to the pool that everything
sold and the extra need, and never shrinks. -/
def ensureRoom (n : Node) (extraMb : Nat) : Node :=
  { n with volumeGb := max n.volumeGb (poolGb (n.soldMb + extraMb)) }

/-- What changes a node's sold storage. -/
inductive NodeOp
  /-- Selling `extraMb` (a new database, a grow, a larger plan, a restore, a move onto the node):
  room is made first, then the sale lands, or fails and sells nothing. -/
  | sell (extraMb : Nat) (lands : Bool)
  /-- A database leaving the node. -/
  | release (mb : Nat)

def nodeStep (n : Node) : NodeOp → Node
  | .sell e lands => if lands then { ensureRoom n e with soldMb := n.soldMb + e } else ensureRoom n e
  | .release m => { n with soldMb := n.soldMb - m }

def runNode (n : Node) (ops : List NodeOp) : Node := ops.foldl nodeStep n

/-- One sale (room made first) or release keeps the pool backing what is sold, and never shrinks
it. -/
theorem nodeStep_backs (op : NodeOp) (h : n.backs) :
    (nodeStep n op).backs ∧ n.volumeGb ≤ (nodeStep n op).volumeGb := by
  unfold Node.backs at *
  cases op with
  | sell e lands =>
    have := poolGb_covers (n.soldMb + e)
    cases lands <;> simp only [nodeStep, ensureRoom, ite_true, ite_false, Bool.false_eq_true] <;> omega
  | release m => simp only [nodeStep]; omega

/-- The pool always backs every GB sold: when every sale makes room first, a node whose pool backs
what is sold keeps backing it, with a fifth on top, through any sequence of sales and releases,
and its volume never shrinks. -/
theorem pool_backs_sold (ops : List NodeOp) (h : n.backs) :
    (runNode n ops).backs ∧ n.volumeGb ≤ (runNode n ops).volumeGb := by
  induction ops generalizing n with
  | nil => exact ⟨h, Nat.le_refl _⟩
  | cons op ops ih =>
    have ⟨h1, v1⟩ := nodeStep_backs op h
    have ⟨h2, v2⟩ := ih h1
    exact ⟨h2, Nat.le_trans v1 v2⟩

end ZektorVerified.Storage
