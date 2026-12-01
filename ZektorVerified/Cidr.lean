/-!
# CIDR ranges of IP rules

The IP rules of a Zektor database store an address range as its network address and prefix
length: `10.1.2.3/16` is stored as `10.1.0.0/16`. This module defines that normalisation and
range membership on `n`-bit addresses (32 for IPv4, 128 for IPv6), and proves the rules the
backend relies on.
-/

namespace ZektorVerified.Cidr

/-- The network mask of prefix length `p` on `n`-bit addresses: the first `p` bits set. -/
def mask (n p : Nat) : BitVec n := BitVec.allOnes n <<< (n - p)

/-- The network address of `a/p`: the address with its host bits cleared. -/
def normalize (a : BitVec n) (p : Nat) : BitVec n := a &&& mask n p

/-- Whether the range `net/p` contains the address `x`. -/
def contains (net : BitVec n) (p : Nat) (x : BitVec n) : Bool := x &&& mask n p == net

/-- Normalising a normalised range changes nothing. -/
theorem normalize_idempotent (a : BitVec n) (p : Nat) :
    normalize (normalize a p) p = normalize a p := by
  simp [normalize, BitVec.and_assoc]

/-- A range made from an address contains that address. -/
theorem contains_own_address (a : BitVec n) (p : Nat) :
    contains (normalize a p) p a = true := by
  simp [contains, normalize]

/-- A normalised range has no host bits set. -/
theorem host_bits_zero (a : BitVec n) (p : Nat) :
    normalize a p &&& ~~~(mask n p) = 0 := by
  rw [normalize, BitVec.and_assoc, BitVec.and_not_self]
  simp

/-- Two addresses are in the same range exactly when they normalise to the same network. -/
theorem contains_iff_same_network (a x : BitVec n) (p : Nat) :
    contains (normalize a p) p x = true ↔ normalize x p = normalize a p := by
  simp [contains, normalize]

/-- A shorter prefix keeps a subset of a longer prefix's bits. -/
theorem mask_and_mask_of_le (hpq : p ≤ q) : mask n q &&& mask n p = mask n p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [mask, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h : i < n - p <;> by_cases h' : i < n - q <;> simp_all <;> omega

/-- A wider range made from the same address contains everything the narrower one does:
an address allowed by a `/24` rule is also allowed by the `/16` around it. -/
theorem contains_of_wider (hpq : p ≤ q) (a x : BitVec n)
    (h : contains (normalize a q) q x = true) : contains (normalize a p) p x = true := by
  simp only [contains, normalize, beq_iff_eq] at *
  rw [← mask_and_mask_of_le (n := n) hpq, ← BitVec.and_assoc, h, BitVec.and_assoc]

end ZektorVerified.Cidr
