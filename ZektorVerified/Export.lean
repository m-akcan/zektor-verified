import ZektorVerified.Cidr
import ZektorVerified.Billing
import ZektorVerified.Storage
import ZektorVerified.IpAcl

/-!
# Functions for callers outside Lean

C entry points over the proven definitions in `ZektorVerified.Cidr`, `ZektorVerified.Billing`,
`ZektorVerified.Storage` and `ZektorVerified.IpAcl`. Only scalars cross the
boundary, so a caller needs no Lean objects and nothing is allocated. Each export is the proven
definition itself, which the `_spec` theorems state.
-/

namespace ZektorVerified.Export
open ZektorVerified.Cidr

@[export zv_normalize_v4]
def normalizeV4 (addr : UInt32) (p : UInt8) : UInt32 :=
  UInt32.ofBitVec (normalize addr.toBitVec p.toNat)

@[export zv_contains_v4]
def containsV4 (net : UInt32) (p : UInt8) (x : UInt32) : UInt8 :=
  if contains net.toBitVec p.toNat x.toBitVec then 1 else 0

/-- An IPv6 address from its high and low 64 bits. -/
def v6 (hi lo : UInt64) : BitVec 128 := hi.toBitVec ++ lo.toBitVec

@[export zv_normalize_v6_hi]
def normalizeV6Hi (hi lo : UInt64) (p : UInt8) : UInt64 :=
  UInt64.ofBitVec ((normalize (v6 hi lo) p.toNat).extractLsb' 64 64)

@[export zv_normalize_v6_lo]
def normalizeV6Lo (hi lo : UInt64) (p : UInt8) : UInt64 :=
  UInt64.ofBitVec ((normalize (v6 hi lo) p.toNat).extractLsb' 0 64)

@[export zv_contains_v6]
def containsV6 (netHi netLo : UInt64) (p : UInt8) (hi lo : UInt64) : UInt8 :=
  if contains (v6 netHi netLo) p.toNat (v6 hi lo) then 1 else 0

theorem normalizeV4_spec (a : UInt32) (p : UInt8) :
    (normalizeV4 a p).toBitVec = normalize a.toBitVec p.toNat := rfl

theorem containsV4_spec (net : UInt32) (p : UInt8) (x : UInt32) :
    containsV4 net p x = 1 ↔ contains net.toBitVec p.toNat x.toBitVec = true := by
  unfold containsV4; split <;> simp_all

/-! ## Billing

Amounts in cents, VAT rates in hundredths of a percent, a net for `ApplyVat` in millionths of a
euro. Results wrap above 2⁶⁴ cents. A list of shares crosses as a count and up to four values. -/

open ZektorVerified.Billing

/-- The first `n` (at most four) of `x0 … x3`. -/
def shares (n x0 x1 x2 x3 : UInt64) : List Nat := ([x0, x1, x2, x3].take n.toNat).map UInt64.toNat

/-- The exact nets of the first `n` (at most four) stretches of a group, `pᵢ` cents a month for
`hᵢ` hours with `c` copies, as numerators over the period's hours. -/
def stretches (c n p0 h0 p1 h1 p2 h2 p3 h3 : UInt64) : List Nat :=
  ([(p0, h0), (p1, h1), (p2, h2), (p3, h3)].take n.toNat).map (fun (p, h) => p.toNat * c.toNat * h.toNat)

@[export zv_bill_stretch_gross]
def billStretchGross (p c h H r : UInt64) : UInt64 :=
  (stretchGross p.toNat c.toNat h.toNat H.toNat r.toNat).toUInt64

/-- `AppendLines` for a group of stretches: its gross. -/
@[export zv_bill_group_gross]
def billGroupGross (r H c n p0 h0 p1 h1 p2 h2 p3 h3 : UInt64) : UInt64 :=
  (appendLines r.toNat H.toNat (stretches c n p0 h0 p1 h1 p2 h2 p3 h3) false).2.toUInt64

/-- `AppendLines` for a group of stretches: its line `i`. -/
@[export zv_bill_group_line]
def billGroupLine (r H c n p0 h0 p1 h1 p2 h2 p3 h3 i : UInt64) : UInt64 :=
  ((appendLines r.toNat H.toNat (stretches c n p0 h0 p1 h1 p2 h2 p3 h3) false).1[i.toNat]?.getD 0).toUInt64

@[export zv_bill_allocate]
def billAllocate (total n x0 x1 x2 x3 i : UInt64) : UInt64 :=
  ((allocate total.toNat (shares n x0 x1 x2 x3))[i.toNat]?.getD 0).toUInt64

/-- Line `i`'s share of `total`, floored, for checking a line where `tied` allows either. -/
@[export zv_bill_allocate_floor]
def billAllocateFloor (total n x0 x1 x2 x3 i : UInt64) : UInt64 :=
  ((floors total.toNat (shares n x0 x1 x2 x3))[i.toNat]?.getD 0).toUInt64

@[export zv_bill_allocate_tied]
def billAllocateTied (total n x0 x1 x2 x3 i : UInt64) : UInt8 :=
  if tiedAtCut total.toNat (shares n x0 x1 x2 x3) i.toNat then 1 else 0

@[export zv_bill_group_floor]
def billGroupFloor (r H c n p0 h0 p1 h1 p2 h2 p3 h3 i : UInt64) : UInt64 :=
  let xs := stretches c n p0 h0 p1 h1 p2 h2 p3 h3
  ((floors (groupGross r.toNat H.toNat xs) xs)[i.toNat]?.getD 0).toUInt64

@[export zv_bill_group_tied]
def billGroupTied (r H c n p0 h0 p1 h1 p2 h2 p3 h3 i : UInt64) : UInt8 :=
  let xs := stretches c n p0 h0 p1 h1 p2 h2 p3 h3
  if tiedAtCut (groupGross r.toNat H.toNat xs) xs i.toNat then 1 else 0

@[export zv_bill_credit_applied]
def billCreditApplied (credit : Int64) (total : UInt64) : UInt64 :=
  (applyCredit credit.toInt total.toNat).1.toUInt64

@[export zv_bill_credit_charged]
def billCreditCharged (credit : Int64) (total : UInt64) : UInt64 :=
  (applyCredit credit.toInt total.toNat).2.1.toUInt64

@[export zv_bill_credit_remaining]
def billCreditRemaining (credit : Int64) (total : UInt64) : Int64 :=
  Int64.ofInt (applyCredit credit.toInt total.toNat).2.2

@[export zv_bill_vat_gross]
def billVatGross (n r : UInt64) : UInt64 := (applyVat n.toNat r.toNat).1.toUInt64

@[export zv_bill_vat_amount]
def billVatAmount (n r : UInt64) : UInt64 := (applyVat n.toNat r.toNat).2.toUInt64

@[export zv_bill_vat_from_gross]
def billVatFromGross (g r : UInt64) : UInt64 := (vatFromGross g.toNat r.toNat).toUInt64

@[export zv_bill_prepay_applied]
def billPrepayApplied (balance vat owed : UInt64) : UInt64 :=
  (applyPrepay balance.toNat vat.toNat owed.toNat).applied.toUInt64

@[export zv_bill_prepay_vat]
def billPrepayVat (balance vat owed : UInt64) : UInt64 :=
  (applyPrepay balance.toNat vat.toNat owed.toNat).vat.toUInt64

@[export zv_bill_prepay_bonus]
def billPrepayBonus (balance vat owed : UInt64) : UInt64 :=
  (applyPrepay balance.toNat vat.toNat owed.toNat).bonus.toUInt64

@[export zv_bill_prepay_due]
def billPrepayDue (balance vat owed : UInt64) : UInt64 :=
  (applyPrepay balance.toNat vat.toNat owed.toNat).due.toUInt64

theorem billStretchGross_spec (p c h H r : UInt64) :
    billStretchGross p c h H r = (stretchGross p.toNat c.toNat h.toNat H.toNat r.toNat).toUInt64 := rfl

theorem billGroup_spec (r H c n p0 h0 p1 h1 p2 h2 p3 h3 i : UInt64) :
    billGroupGross r H c n p0 h0 p1 h1 p2 h2 p3 h3 =
      (appendLines r.toNat H.toNat (stretches c n p0 h0 p1 h1 p2 h2 p3 h3) false).2.toUInt64 ∧
    billGroupLine r H c n p0 h0 p1 h1 p2 h2 p3 h3 i =
      ((appendLines r.toNat H.toNat (stretches c n p0 h0 p1 h1 p2 h2 p3 h3) false).1[i.toNat]?.getD 0).toUInt64 :=
  ⟨rfl, rfl⟩

theorem billAllocate_spec (total n x0 x1 x2 x3 i : UInt64) :
    billAllocate total n x0 x1 x2 x3 i =
      ((allocate total.toNat (shares n x0 x1 x2 x3))[i.toNat]?.getD 0).toUInt64 := rfl

theorem billCredit_spec (credit : Int64) (total : UInt64) :
    billCreditApplied credit total = (applyCredit credit.toInt total.toNat).1.toUInt64 ∧
    billCreditCharged credit total = (applyCredit credit.toInt total.toNat).2.1.toUInt64 ∧
    billCreditRemaining credit total = Int64.ofInt (applyCredit credit.toInt total.toNat).2.2 :=
  ⟨rfl, rfl, rfl⟩

theorem billVat_spec (n r g : UInt64) :
    billVatGross n r = (applyVat n.toNat r.toNat).1.toUInt64 ∧
    billVatAmount n r = (applyVat n.toNat r.toNat).2.toUInt64 ∧
    billVatFromGross g r = (vatFromGross g.toNat r.toNat).toUInt64 := ⟨rfl, rfl, rfl⟩

theorem billPrepay_spec (b v o : UInt64) :
    billPrepayApplied b v o = (applyPrepay b.toNat v.toNat o.toNat).applied.toUInt64 ∧
    billPrepayVat b v o = (applyPrepay b.toNat v.toNat o.toNat).vat.toUInt64 ∧
    billPrepayBonus b v o = (applyPrepay b.toNat v.toNat o.toNat).bonus.toUInt64 ∧
    billPrepayDue b v o = (applyPrepay b.toNat v.toNat o.toNat).due.toUInt64 := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Storage

Storage in MB, sizes in GB, money in cents. Results wrap above 2⁶⁴. -/

open ZektorVerified.Storage

@[export zv_storage_gb]
def storageGb (mb : UInt64) : UInt64 := (gbOf mb.toNat).toUInt64

@[export zv_storage_above_plan_cents]
def storageAbovePlanCents (sizeGb planGb : UInt64) : UInt64 := (abovePlanCents sizeGb.toNat planGb.toNat).toUInt64

@[export zv_storage_kept_mb]
def storageKeptMb (askedMb planMb : UInt64) : UInt64 := (keptMb askedMb.toNat planMb.toNat).toUInt64

@[export zv_storage_pool_gb]
def storagePoolGb (mb : UInt64) : UInt64 := (poolGb mb.toNat).toUInt64

theorem storage_spec (mb s p : UInt64) :
    storageGb mb = (gbOf mb.toNat).toUInt64 ∧
    storageAbovePlanCents s p = (abovePlanCents s.toNat p.toNat).toUInt64 ∧
    storageKeptMb s p = (keptMb s.toNat p.toNat).toUInt64 ∧
    storagePoolGb mb = (poolGb mb.toNat).toUInt64 := ⟨rfl, rfl, rfl, rfl⟩

/-! ## IP rules

Up to four rules cross as a count and a scope each: 0 for the whole database, 255 for a role that
is gone, and any other `c` for the role keyed `c`. Rule `i`'s range is the number `i`, so the
published document says which rule went where. It crosses as a list of numbers, one per call:
nothing when there is no document; otherwise 1, the whole-database rules, 255, then each role's
key, its rules and 255. Past the end, 254. -/

open ZektorVerified.IpAcl

def aclScope (c : UInt8) : Scope Nat := if c = 0 then .whole else if c = 255 then .orphan else .role c.toNat

def aclRules (n s0 s1 s2 s3 : UInt8) : List (Rule Nat Nat) :=
  (([s0, s1, s2, s3].take n.toNat).zipIdx).map fun (s, i) => ⟨i, aclScope s⟩

def aclEncode : Option (Doc Nat Nat) → List Nat
  | none => []
  | some d => 1 :: d.whole ++ 255 :: d.roles.flatMap fun (k, l) => k :: l ++ [255]

@[export zv_acl_document]
def aclDocument (n s0 s1 s2 s3 k : UInt8) : UInt8 :=
  ((aclEncode (publish (aclRules n s0 s1 s2 s3)))[k.toNat]?.getD 254).toUInt8

theorem aclDocument_spec (n s0 s1 s2 s3 k : UInt8) :
    aclDocument n s0 s1 s2 s3 k =
      ((aclEncode (publish (aclRules n s0 s1 s2 s3)))[k.toNat]?.getD 254).toUInt8 := rfl

end ZektorVerified.Export
