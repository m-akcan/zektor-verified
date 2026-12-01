import ZektorVerified.Cidr

/-!
# Functions for callers outside Lean

C entry points over the proven definitions in `ZektorVerified.Cidr`. Only scalars cross the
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

end ZektorVerified.Export
