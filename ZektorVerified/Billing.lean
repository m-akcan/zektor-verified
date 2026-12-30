/-!
# Billing arithmetic

The arithmetic of a Zektor invoice, as the backend's `BillingArithmetic` and `BillingService`
compute it, in whole numbers.

Units: money in cents; a VAT rate in hundredths of a percent (`1900` is 19.00 %). An exact net
amount is a fraction, written as its numerator over a denominator the definition names.

The backend uses C# `decimal`, which rounds every division to 28 or 29 significant digits. These
definitions compute the exact fraction and round it once, where the backend rounds to cents.
Amounts agree whenever the exact value is not within about 10⁻²⁶ of a cent boundary without being
on it, which whole-number inputs of the sizes billed cannot reach. One thing differs: when lines
lose exactly equal remainders to flooring, `decimal` can order them by the digits it kept rather
than by line, so a different one of them gets the leftover cent. `apportioning` holds along every
order. The differential tests check both on random inputs.

Rounding modes, as the backend uses them:
* `Math.Round(x, 2)`: to the nearest cent, halves to the even cent (`roundHalfEven`).
* `Math.Round(x, 2, MidpointRounding.AwayFromZero)`: halves up, for amounts ≥ 0 (`roundHalfUp`).
* `Math.Floor(x * 100) / 100`: down (`/`).
-/

namespace ZektorVerified.Billing

/-! ## Rounding -/

/-- `a / b` to the nearest whole number, halves to the even one: C#'s `Math.Round(decimal)`. -/
def roundHalfEven (a b : Nat) : Nat :=
  if 2 * (a % b) < b then a / b
  else if b < 2 * (a % b) then a / b + 1
  else if a / b % 2 = 0 then a / b else a / b + 1

/-- `a / b` to the nearest whole number, halves up: `MidpointRounding.AwayFromZero` on `a ≥ 0`. -/
def roundHalfUp (a b : Nat) : Nat := (2 * a + b) / (2 * b)

/-- Rounding half to even is off by at most half: `|q·b − a| ≤ b/2`. -/
theorem roundHalfEven_close (hb : 0 < b) :
    2 * a ≤ 2 * (roundHalfEven a b * b) + b ∧ 2 * (roundHalfEven a b * b) ≤ 2 * a + b := by
  have h := Nat.div_add_mod a b
  have hr := Nat.mod_lt a hb
  unfold roundHalfEven
  generalize a / b = q at *
  generalize a % b = r at *
  rw [Nat.mul_comm b q] at h
  split
  · omega
  · split
    · rw [Nat.add_mul]; omega
    · split
      · omega
      · rw [Nat.add_mul]; omega

/-- Rounding half up is off by at most half, and never by half downwards: `−b/2 < q·b − a ≤ b/2`. -/
theorem roundHalfUp_close (hb : 0 < b) :
    2 * a < 2 * (roundHalfUp a b * b) + b ∧ 2 * (roundHalfUp a b * b) ≤ 2 * a + b := by
  unfold roundHalfUp
  have h := Nat.div_add_mod (2 * a + b) (2 * b)
  have hr := Nat.mod_lt (2 * a + b) (by omega : 0 < 2 * b)
  generalize (2 * a + b) / (2 * b) = q at *
  generalize (2 * a + b) % (2 * b) = r at *
  have e : 2 * b * q = 2 * (q * b) := by rw [Nat.mul_assoc, Nat.mul_comm b q]
  omega

/-- A larger amount never rounds to less. -/
theorem roundHalfEven_mono (hb : 0 < b) (h : a ≤ a') : roundHalfEven a b ≤ roundHalfEven a' b := by
  have hq : a / b ≤ a' / b := Nat.div_le_div_right h
  have e1 := Nat.div_add_mod a b
  have e2 := Nat.div_add_mod a' b
  have r1 := Nat.mod_lt a hb
  have r2 := Nat.mod_lt a' hb
  unfold roundHalfEven
  generalize a / b = q at *
  generalize a' / b = q' at *
  generalize a % b = r at *
  generalize a' % b = r' at *
  rcases Nat.lt_or_ge q q' with hlt | hge
  · -- a whole step apart: the first rounds to at most q + 1 ≤ q', the second to at least q'
    have : q + 1 ≤ q' := hlt
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
  · have hqq : q = q' := by omega
    subst hqq
    have hrr : r ≤ r' := by
      have : b * q + r ≤ b * q + r' := by omega
      omega
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- Scaling both parts by the same factor changes nothing. -/
theorem roundHalfEven_mul_right (hk : 0 < k) : roundHalfEven (a * k) (b * k) = roundHalfEven a b := by
  unfold roundHalfEven
  rw [Nat.mul_div_mul_right _ _ hk, Nat.mul_mod_mul_right]
  have e1 : 2 * (a % b * k) = 2 * (a % b) * k := by rw [Nat.mul_assoc]
  rw [e1]
  have l1 : 2 * (a % b) * k < b * k ↔ 2 * (a % b) < b := Nat.mul_lt_mul_right hk
  have l2 : b * k < 2 * (a % b) * k ↔ b < 2 * (a % b) := Nat.mul_lt_mul_right hk
  simp only [l1, l2]

theorem roundHalfEven_zero : roundHalfEven 0 b = 0 := by
  unfold roundHalfEven; simp

/-! ## 1. Proration

`DraftInvoiceAsync` bills a stretch of `h` of the period's `H` hours on a plan of net monthly price
`p` cents with `c` copies at `p * c * h / H` (`BillingArithmetic.Prorate`), and an instance with one
stretch is one line of `ApplyVat(net, rate).Gross` (`AllocateRounded` hands one line the whole
total). Hours are any unit, as long as `h` and `H` share it. -/

/-- What a stretch costs, gross, in cents. -/
def stretchGross (p c h H r : Nat) : Nat := roundHalfEven (p * c * h * (10000 + r)) (H * 10000)

/-- What a whole month on the plan costs, gross, in cents. -/
def monthGross (p c r : Nat) : Nat := roundHalfEven (p * c * (10000 + r)) 10000

/-- No time costs nothing. -/
theorem stretchGross_zero : stretchGross p c 0 H r = 0 := by
  simp [stretchGross, roundHalfEven_zero]

/-- The whole period costs the month. -/
theorem stretchGross_full (hH : 0 < H) : stretchGross p c H H r = monthGross p c r := by
  unfold stretchGross monthGross
  have : p * c * H * (10000 + r) = p * c * (10000 + r) * H := by
    rw [Nat.mul_assoc (p * c), Nat.mul_assoc (p * c), Nat.mul_comm H]
  rw [this, Nat.mul_comm H, roundHalfEven_mul_right hH]

/-- A longer stretch never costs less. -/
theorem stretchGross_mono (hH : 0 < H) (hh : h ≤ h') : stretchGross p c h H r ≤ stretchGross p c h' H r := by
  unfold stretchGross
  apply roundHalfEven_mono (by omega)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)

/-- **Proration.** A stretch of `h ≤ H` hours costs between nothing and the whole month, and
more hours never cost less. -/
theorem proration (hH : 0 < H) (hh : h ≤ H) :
    stretchGross p c h H r ≤ monthGross p c r ∧
    (∀ h', h ≤ h' → stretchGross p c h H r ≤ stretchGross p c h' H r) ∧
    stretchGross p c 0 H r = 0 := by
  refine ⟨?_, fun h' hh' => stretchGross_mono hH hh', stretchGross_zero⟩
  rw [← stretchGross_full (p := p) (c := c) (r := r) hH]
  exact stretchGross_mono hH hh

/-- Without VAT the whole month is the plan's price for each copy. -/
theorem monthGross_no_vat : monthGross p c 0 = p * c := by
  unfold monthGross
  rw [Nat.add_zero]
  have := roundHalfEven_mul_right (a := p * c) (b := 1) (k := 10000) (by decide)
  rw [Nat.one_mul] at this
  rw [this]
  simp [roundHalfEven, Nat.mod_one]

/-! ## 2. Apportioning

`DraftInvoiceAsync` rounds a group of lines once (an instance's plan stretches, or its storage
above the plan) and splits that gross across the lines with `AllocateRounded`: each line gets its
share of the rounded total floored to the cent, and the cents flooring lost go one each to the
lines that lost most, ties to the earlier line (LINQ's `OrderByDescending` is stable).

Shares are any whole numbers in proportion to the lines' exact nets; with a common period they
are the numerators of `price * copies * hours / periodHours`. -/

/-- Each line's share of `T` cents, floored to the cent: `Math.Floor(T * x / S * 100) / 100`. -/
def floors (T : Nat) (s : List Nat) : List Nat := s.map (fun x => T * x / s.sum)

/-- What flooring took off line `i`, as a fraction of `s.sum`. -/
def lost (T : Nat) (s : List Nat) (i : Nat) : Nat := T * s[i]! % s.sum

/-- The lines, most lost first, ties in line order (`List.mergeSort` is stable). -/
def order (T : Nat) (s : List Nat) : List Nat :=
  (List.range s.length).mergeSort (fun i j => decide (lost T s j ≤ lost T s i))

/-- Whether line `i` ties across the cut: of the lines that lost exactly what it lost, some get a
leftover cent and some don't. Which of them do is all an order decides (`apportioning` holds along
every order); the backend decides it by `decimal` precision, so its differential tests allow either. -/
def tiedAtCut (T : Nat) (s : List Nat) (i : Nat) : Bool :=
  let got := (order T s).take (T - (floors T s).sum)
  let same := (List.range s.length).filter (fun j => lost T s j == lost T s i)
  s.sum != 0 && same.any (fun j => got.contains j) && same.any (fun j => !got.contains j)

/-- The line each leftover cent goes to: `order[k % order.Count]` for `k < cents`. -/
def bumps (o : List Nat) (cents : Nat) : List Nat := (List.range cents).map (fun k => o[k % o.length]!)

/-- `floored[j] += 0.01m` -/
def addCent (l : List Nat) (j : Nat) : List Nat := l.modify j (· + 1)

/-- The floored shares plus the cents they lost, one each along `o`. `AllocateRounded` hands them
out along `order`; the theorems below hold along any order of the lines, so for any way of
breaking ties between equal remainders. -/
def distribute (o : List Nat) (T : Nat) (s : List Nat) : List Nat :=
  (bumps o (T - (floors T s).sum)).foldl addCent (floors T s)

/-- `AllocateRounded(shares, T)`, in cents. -/
def allocate (T : Nat) (s : List Nat) : List Nat :=
  match s with
  | [] => []
  | [_] => [T]
  | _ =>
    if s.sum = 0 then T :: List.replicate (s.length - 1) 0
    else distribute (order T s) T s

/-- Adding a cent to a line adds a cent to the sum. -/
theorem sum_addCent {l : List Nat} {j : Nat} (h : j < l.length) : (addCent l j).sum = l.sum + 1 := by
  induction l generalizing j with
  | nil => simp at h
  | cons a t ih =>
    cases j with
    | zero => simp [addCent, List.modify_zero_cons]; omega
    | succ j =>
      have h' : j < t.length := by simp at h; omega
      have := ih h'
      simp only [addCent] at this ⊢
      rw [List.modify_succ_cons, List.sum_cons, List.sum_cons, this]; omega

/-- Adding a cent keeps the number of lines. -/
theorem length_addCent (l : List Nat) (j : Nat) : (addCent l j).length = l.length := by
  simp [addCent]

/-- Handing out cents to existing lines adds exactly that many cents. -/
theorem sum_foldl_addCent {bs l : List Nat} (h : ∀ j ∈ bs, j < l.length) :
    (bs.foldl addCent l).sum = l.sum + bs.length := by
  induction bs generalizing l with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih (fun j hj => by rw [length_addCent]; exact h j (by simp [hj])),
      sum_addCent (h b (by simp))]
    simp; omega

/-- Handing out cents keeps the number of lines. -/
theorem length_foldl_addCent (bs l : List Nat) : (bs.foldl addCent l).length = l.length := by
  induction bs generalizing l with
  | nil => simp
  | cons b bs ih => rw [List.foldl_cons, ih, length_addCent]

/-- Each line ends up with its floor plus one cent for each time it was picked. -/
theorem getElem?_foldl_addCent (bs l : List Nat) (i : Nat) :
    (bs.foldl addCent l)[i]? = (fun a => a + bs.count i) <$> l[i]? := by
  induction bs generalizing l with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih, addCent, List.getElem?_modify, List.count_cons]
    cases l[i]? with
    | none => simp
    | some a =>
      by_cases hb : b = i
      · subst hb; simp; omega
      · simp [hb]

/-- Over a common denominator: `S·Σ⌊T·x/S⌋ + Σ(T·x mod S) = T·Σx`. -/
theorem floors_split (T S : Nat) (l : List Nat) :
    S * (l.map (fun x => T * x / S)).sum + (l.map (fun x => T * x % S)).sum = T * l.sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons]
    have := Nat.div_add_mod (T * x) S
    rw [Nat.mul_add, Nat.mul_add]
    omega

/-- What flooring loses is less than one cent per line. -/
theorem remainders_lt (T S : Nat) (hS : 0 < S) (l : List Nat) :
    (l.map (fun x => T * x % S)).sum + l.length ≤ l.length * S := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := Nat.mod_lt (T * x) hS
    omega

/-- The floored shares never add up to more than the total, and fall short of it by fewer cents
than there are lines. -/
theorem floors_sum (hS : 0 < s.sum) :
    (floors T s).sum ≤ T ∧ T < (floors T s).sum + s.length := by
  have e := floors_split T s.sum s
  have r := remainders_lt T s.sum hS s
  have hl : 0 < s.length := by cases s <;> simp_all
  unfold floors
  generalize (s.map (fun x => T * x / s.sum)).sum = F at *
  generalize (s.map (fun x => T * x % s.sum)).sum = R at *
  generalize s.sum = S at *
  constructor
  · have : S * F ≤ S * T := by rw [Nat.mul_comm S T]; omega
    exact Nat.le_of_mul_le_mul_left this hS
  · have : S * T < S * (F + s.length) := by
      rw [Nat.mul_add, Nat.mul_comm S T, Nat.mul_comm S s.length]; omega
    exact Nat.lt_of_mul_lt_mul_left this

/-- The order lists every line exactly once. -/
theorem order_perm (T : Nat) (s : List Nat) : (order T s).Perm (List.range s.length) :=
  List.mergeSort_perm _ _

/-- The order has one entry per line. -/
theorem order_length (T : Nat) (s : List Nat) : (order T s).length = s.length := by
  rw [(order_perm T s).length_eq, List.length_range]

/-- The order names no line twice. -/
theorem order_nodup (T : Nat) (s : List Nat) : (order T s).Nodup :=
  (order_perm T s).nodup_iff.mpr List.nodup_range

/-- Every leftover cent goes to an existing line. -/
theorem bumps_lt {o : List Nat} {n : Nat} (ho : o.Perm (List.range n)) (hn : 0 < n) (c : Nat) :
    ∀ j ∈ bumps o c, j < n := by
  intro j hj
  simp only [bumps, List.mem_map] at hj
  obtain ⟨k, -, rfl⟩ := hj
  have hlen : 0 < o.length := by rw [ho.length_eq, List.length_range]; exact hn
  have hk : k % o.length < o.length := Nat.mod_lt _ hlen
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hm : o[k % o.length] ∈ List.range n := ho.subset (List.getElem_mem hk)
  simpa using hm

/-- With no more cents than lines, the cents go to the first lines of the order, one each. -/
theorem bumps_eq_take (o : List Nat) (c : Nat) (h : c ≤ o.length) : bumps o c = o.take c := by
  induction c with
  | zero => simp [bumps]
  | succ c ih =>
    have hc : c < o.length := by omega
    rw [bumps, List.range_succ, List.map_append, ← bumps, ih (by omega), List.take_add_one,
      List.getElem?_eq_getElem hc]
    simp [List.getElem!_eq_getElem?_getD, Nat.mod_eq_of_lt hc, List.getElem?_eq_getElem hc]

/-- A list without repeats names each line at most once. -/
theorem count_le_one_of_nodup {l : List Nat} (h : l.Nodup) (a : Nat) : l.count a ≤ 1 := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.nodup_cons] at h
    rw [List.count_cons]
    by_cases hb : b = a
    · subst hb
      rw [List.count_eq_zero_of_not_mem h.1]; simp
    · simp [hb]; exact ih h.2

/-- One line per share. -/
theorem distribute_length (o : List Nat) (T : Nat) (s : List Nat) : (distribute o T s).length = s.length := by
  rw [distribute, length_foldl_addCent, floors, List.length_map]

/-- Along any order, the lines add up to the total, exactly. -/
theorem distribute_sum {o : List Nat} (T : Nat) (s : List Nat) (ho : o.Perm (List.range s.length))
    (hS : 0 < s.sum) : (distribute o T s).sum = T := by
  have hn : 0 < s.length := by cases s <;> simp_all
  rw [distribute, sum_foldl_addCent (fun j hj => by
        rw [floors, List.length_map]; exact bumps_lt ho hn _ j hj)]
  simp only [bumps, List.length_map, List.length_range]
  have := (floors_sum (T := T) hS).1
  omega

/-- Along any order, each line is its exact share floored to the cent, or one cent more. -/
theorem distribute_line {o : List Nat} (T : Nat) (s : List Nat) (ho : o.Perm (List.range s.length))
    (hS : 0 < s.sum) (i : Nat) (hi : i < s.length) :
    (distribute o T s)[i]? = some (T * s[i] / s.sum) ∨ (distribute o T s)[i]? = some (T * s[i] / s.sum + 1) := by
  rw [distribute, getElem?_foldl_addCent]
  have hfl : (floors T s)[i]? = some (T * s[i] / s.sum) := by
    simp only [floors]; rw [List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  rw [hfl]
  have hc : T - (floors T s).sum ≤ o.length := by
    have := floors_sum (T := T) hS
    rw [ho.length_eq, List.length_range]; omega
  rw [bumps_eq_take _ _ hc]
  generalize T - (floors T s).sum = c
  have hle : (o.take c).count i ≤ 1 :=
    Nat.le_trans ((List.take_sublist c _).count_le i) (count_le_one_of_nodup (ho.nodup_iff.mpr List.nodup_range) i)
  generalize (o.take c).count i = n at hle
  rcases n with _ | _ | n
  · left; simp
  · right; simp
  · omega

/-- `AllocateRounded` returns one line per share. -/
theorem allocate_length (T : Nat) (s : List Nat) : (allocate T s).length = s.length := by
  match s with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t =>
    simp only [allocate]
    split
    · simp
    · exact distribute_length _ _ _

/-- The lines add up to the total, exactly. -/
theorem allocate_sum (T : Nat) (s : List Nat) (hs : s ≠ []) : (allocate T s).sum = T := by
  match s with
  | [] => contradiction
  | [_] => simp [allocate]
  | a :: b :: t =>
    simp only [allocate]
    split
    · simp
    · rename_i hS
      exact distribute_sum T _ (order_perm T _) (Nat.pos_of_ne_zero hS)

/-- Each line is its exact share floored to the cent, or one cent more. -/
theorem allocate_line (T : Nat) (s : List Nat) (hS : 0 < s.sum) (i : Nat) (hi : i < s.length) :
    (allocate T s)[i]? = some (T * s[i] / s.sum) ∨ (allocate T s)[i]? = some (T * s[i] / s.sum + 1) := by
  match s, hi with
  | [x], hi =>
    have : i = 0 := by simp at hi; omega
    subst this
    left; simp [allocate]
    simp at hS
    exact (Nat.mul_div_cancel T hS).symm
  | a :: b :: t, hi =>
    have hS0 : (a :: b :: t).sum ≠ 0 := by omega
    simp only [allocate, hS0, ite_false]
    exact distribute_line T _ (order_perm T _) hS i hi

/-- Within one cent of the exact share `T·x/S`, from either side. -/
theorem within_a_cent (T x S part : Nat) (hS : 0 < S)
    (h : part = T * x / S ∨ part = T * x / S + 1) : T * x < (part + 1) * S ∧ part * S ≤ T * x + S := by
  have hd := Nat.div_add_mod (T * x) S
  have hm := Nat.mod_lt (T * x) hS
  generalize T * x = A at *
  rw [Nat.mul_comm S] at hd
  rcases h with rfl | rfl <;> simp only [Nat.add_mul, Nat.one_mul] <;> omega

/-- **Apportioning.** However ties between equal remainders are broken, the lines add up to the
rounded total exactly, there is one per share, and each is within one cent of its exact share
`T·x/S`. -/
theorem apportioning (o : List Nat) (T : Nat) (s : List Nat) (ho : o.Perm (List.range s.length))
    (hS : 0 < s.sum) :
    (distribute o T s).sum = T ∧ (distribute o T s).length = s.length ∧
    ∀ i (hi : i < s.length) (part : Nat), (distribute o T s)[i]? = some part →
      T * s[i] < (part + 1) * s.sum ∧ part * s.sum ≤ T * s[i] + s.sum := by
  refine ⟨distribute_sum T s ho hS, distribute_length o T s, fun i hi part hp => ?_⟩
  apply within_a_cent T s[i] s.sum part hS
  rcases distribute_line T s ho hS i hi with h | h <;> rw [h] at hp <;> injection hp with hp <;> omega

/-- `AllocateRounded` is `distribute` along `order`, for two lines or more with shares to go by. -/
theorem allocate_eq_distribute (T a b : Nat) (t : List Nat) (hS : 0 < (a :: b :: t).sum) :
    allocate T (a :: b :: t) = distribute (order T (a :: b :: t)) T (a :: b :: t) := by
  simp only [allocate, Nat.pos_iff_ne_zero.mp hS, ite_false]

/-- One cent, not half a cent: two cents over three equal lines are 2/3 of a cent each, so some
line gets nothing and is 2/3 of a cent below its exact share. -/
theorem allocate_not_within_half_a_cent : ∃ i < 3, (allocate 2 [1, 1, 1])[i]? = some 0 := by
  have hl := allocate_length 2 [1, 1, 1]
  have hs := allocate_sum 2 [1, 1, 1] (by simp)
  have h0 := allocate_line 2 [1, 1, 1] (by decide) 0 (by decide)
  have h1 := allocate_line 2 [1, 1, 1] (by decide) 1 (by decide)
  have h2 := allocate_line 2 [1, 1, 1] (by decide) 2 (by decide)
  generalize allocate 2 [1, 1, 1] = l at *
  match l, hl with
  | [x, y, z], _ =>
    simp at h0 h1 h2 hs
    rcases h0 with rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · rcases h1 with rfl | rfl
      · exact ⟨1, by decide, rfl⟩
      · rcases h2 with rfl | rfl
        · exact ⟨2, by decide, rfl⟩
        · omega

/-! ### The invoice -/

/-- A group's gross: `ApplyVat(Σ nets, rate).Gross` with nets `xᵢ / H` cents. -/
def groupGross (r H : Nat) (xs : List Nat) : Nat := roundHalfEven (xs.sum * (10000 + r)) (H * 10000)

/-- `AppendLines`: a group's lines and its gross. A group with no lines, or (storage) one whose
gross is nothing, adds neither. -/
def appendLines (r H : Nat) (xs : List Nat) (dropIfZero : Bool) : List Nat × Nat :=
  if xs = [] then ([], 0)
  else if dropIfZero && groupGross r H xs == 0 then ([], 0)
  else (allocate (groupGross r H xs) xs, groupGross r H xs)

/-- An invoice draft: every group's lines, and the sum of the groups' grosses as its total. -/
def draft (r H : Nat) (groups : List (List Nat × Bool)) : List Nat × Nat :=
  groups.foldl (fun acc g => (acc.1 ++ (appendLines r H g.1 g.2).1, acc.2 + (appendLines r H g.1 g.2).2)) ([], 0)

theorem appendLines_sum (r H : Nat) (xs : List Nat) (d : Bool) :
    (appendLines r H xs d).1.sum = (appendLines r H xs d).2 := by
  unfold appendLines
  split
  · rfl
  · split
    · rfl
    · rename_i h _; exact allocate_sum _ _ h

/-- **The invoice adds up.** Its lines add up exactly to its total. -/
theorem draft_sum (r H : Nat) (groups : List (List Nat × Bool)) :
    (draft r H groups).1.sum = (draft r H groups).2 := by
  unfold draft
  suffices ∀ acc : List Nat × Nat, acc.1.sum = acc.2 →
      (groups.foldl (fun acc g => (acc.1 ++ (appendLines r H g.1 g.2).1,
        acc.2 + (appendLines r H g.1 g.2).2)) acc).1.sum =
      (groups.foldl (fun acc g => (acc.1 ++ (appendLines r H g.1 g.2).1,
        acc.2 + (appendLines r H g.1 g.2).2)) acc).2 from this _ rfl
  induction groups with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    simp [List.sum_append, h, appendLines_sum]

/-- Rounding a group once costs or gives at most half a cent against its exact gross. -/
theorem groupGross_close (hH : 0 < H) (xs : List Nat) :
    2 * (xs.sum * (10000 + r)) ≤ 2 * (groupGross r H xs * (H * 10000)) + H * 10000 ∧
    2 * (groupGross r H xs * (H * 10000)) ≤ 2 * (xs.sum * (10000 + r)) + H * 10000 :=
  roundHalfEven_close (by omega)

/-- Half a cent is reached: €1.50 net at 19 % is 178.5 cents gross, billed as 178. -/
theorem groupGross_half_a_cent :
    groupGross 1900 1 [150] = 178 ∧ 2 * (150 * 11900) = 2 * (178 * 10000) + 10000 := by decide

/-! ## 3. Credit

`ProcessCustomerBilling` spends account credit on the invoice total (`BillingArithmetic.ApplyCredit`):
as much as both allow, and none when the credit is zero or less. -/

/-- Credit `credit` cents (it may be negative) on a total of `total` cents: what is applied, what is
left to charge, and the credit that remains. -/
def applyCredit (credit : Int) (total : Nat) : Nat × Nat × Int :=
  if 0 < credit then (min credit.toNat total, total - min credit.toNat total, credit - (min credit.toNat total : Nat))
  else (0, total, credit)

/-- **Credit.** With credit of zero or more, what is applied is the smaller of the credit and the
total; what is charged and what is applied add up to the total; what remains is the credit less
what was applied, and is never negative. Negative credit is left alone. -/
theorem credit_step (credit : Int) (total : Nat) :
    (0 ≤ credit → (applyCredit credit total).1 = min credit.toNat total) ∧
    (credit < 0 → (applyCredit credit total).1 = 0) ∧
    (applyCredit credit total).2.1 + (applyCredit credit total).1 = total ∧
    (applyCredit credit total).2.2 = credit - (applyCredit credit total).1 ∧
    (0 ≤ credit → 0 ≤ (applyCredit credit total).2.2) := by
  unfold applyCredit
  split <;> simp <;> omega

/-! ## 4. VAT

Two computations. `ApplyVat(net, rate)` adds VAT to a group's exact net; only its gross is used.
`VatFromGross(gross, rate)` takes the VAT back out of a line's gross for Mollie, which refuses a
line whose VAT is a cent or more off. -/

/-- `ApplyVat(net, rate)` on a net of `n` millionths of a euro: (gross, VAT) in cents. -/
def applyVat (n r : Nat) : Nat × Nat :=
  (roundHalfEven (n * (10000 + r)) 100000000, roundHalfEven (n * r) 100000000)

/-- `VatFromGross(gross, rate)`: the VAT in `g` cents gross, in cents. -/
def vatFromGross (g r : Nat) : Nat := roundHalfUp (g * r) (10000 + r)

/-- Gross and VAT are each within half a cent of their exact amounts. -/
theorem applyVat_close (n r : Nat) :
    2 * (n * (10000 + r)) ≤ 2 * ((applyVat n r).1 * 100000000) + 100000000 ∧
    2 * ((applyVat n r).1 * 100000000) ≤ 2 * (n * (10000 + r)) + 100000000 ∧
    2 * (n * r) ≤ 2 * ((applyVat n r).2 * 100000000) + 100000000 ∧
    2 * ((applyVat n r).2 * 100000000) ≤ 2 * (n * r) + 100000000 :=
  ⟨(roundHalfEven_close (by decide)).1, (roundHalfEven_close (by decide)).2,
   (roundHalfEven_close (by decide)).1, (roundHalfEven_close (by decide)).2⟩

/-- Adding whole units before rounding half to even adds them after, unless a half would round
the other way: the units are odd and the rest is exactly a half. -/
theorem roundHalfEven_add_mul (hb : 0 < b) (h : k % 2 = 0 ∨ 2 * (a % b) ≠ b) :
    roundHalfEven (k * b + a) b = k + roundHalfEven a b := by
  unfold roundHalfEven
  have e1 : (k * b + a) / b = k + a / b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_comm]
  have e2 : (k * b + a) % b = a % b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  rw [e1, e2]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- **Gross is net plus VAT** for a net of whole cents at the rates the backend bills (19 % and
0 %). -/
theorem applyVat_adds_up (k r : Nat) (hr : r = 1900 ∨ r = 0) :
    (applyVat (k * 10000) r).1 = k + (applyVat (k * 10000) r).2 := by
  unfold applyVat
  have e : k * 10000 * (10000 + r) = k * 100000000 + k * 10000 * r := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [e, roundHalfEven_add_mul (by decide)]
  rcases hr with rfl | rfl <;> omega

/-- Not at every rate: at 10 %, 5 cents net is 5.5 cents gross, rounded to 6, with 0.5 cents VAT,
rounded to 0. -/
theorem applyVat_adds_up_not_at_ten_percent : applyVat 50000 1000 = (6, 0) := by decide

/-- Nor for a net of a fraction of a cent: 0.4202 cents is 0.50004 cents gross, rounded to 1,
with VAT and net each rounding to 0. -/
theorem applyVat_adds_up_not_for_fractions :
    applyVat 4202 1900 = (1, 0) ∧ roundHalfEven 4202 10000 = 0 := by decide

/-- A line's VAT for Mollie is within half a cent of the VAT its gross contains, never off by a
cent. -/
theorem vatFromGross_close (g r : Nat) :
    2 * (g * r) < 2 * (vatFromGross g r * (10000 + r)) + (10000 + r) ∧
    2 * (vatFromGross g r * (10000 + r)) ≤ 2 * (g * r) + (10000 + r) :=
  roundHalfUp_close (by omega)

/-- **`VatFromGross` undoes `ApplyVat`** for a net of whole cents, wherever gross is net plus
VAT: taking the VAT back out of the gross gives the VAT that was added. -/
theorem vatFromGross_applyVat (k r : Nat) (h : (applyVat (k * 10000) r).1 = k + (applyVat (k * 10000) r).2) :
    vatFromGross (applyVat (k * 10000) r).1 r = (applyVat (k * 10000) r).2 := by
  rw [h]
  have hv : (applyVat (k * 10000) r).2 = roundHalfEven (k * r) 10000 := by
    unfold applyVat
    have : k * 10000 * r = k * r * 10000 := by rw [Nat.mul_assoc, Nat.mul_comm 10000, ← Nat.mul_assoc]
    rw [this, show (100000000 : Nat) = 10000 * 10000 from rfl]
    exact roundHalfEven_mul_right (by decide)
  rw [hv]
  have hc := roundHalfEven_close (a := k * r) (b := 10000) (by decide)
  generalize roundHalfEven (k * r) 10000 = v at *
  unfold vatFromGross roundHalfUp
  apply Nat.div_eq_of_lt_le
  · have e : v * (2 * (10000 + r)) = 20000 * v + 2 * (v * r) := by
      rw [Nat.mul_comm v, Nat.mul_assoc, Nat.add_mul, Nat.mul_add, Nat.mul_comm r v]; omega
    rw [e, Nat.add_mul]; omega
  · have e : (v + 1) * (2 * (10000 + r)) = 20000 * v + 2 * (v * r) + 20000 + 2 * r := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm v, Nat.mul_assoc, Nat.add_mul, Nat.mul_add,
        Nat.mul_comm r v]; omega
    have hr0 : r = 0 → k * r = 0 := fun h => by rw [h, Nat.mul_zero]
    rw [e, Nat.add_mul]; omega

/-- So at 19 % and 0 %, for any net of whole cents. -/
theorem vatFromGross_inverts_applyVat (k r : Nat) (hr : r = 1900 ∨ r = 0) :
    vatFromGross (applyVat (k * 10000) r).1 r = (applyVat (k * 10000) r).2 :=
  vatFromGross_applyVat k r (applyVat_adds_up k r hr)

/-- Rounding per line and rounding the total differ: three lines of 3 cents carry no VAT each
(0.48 cents rounds down), while their 9 cents carry 1.44, which rounds to 1. -/
theorem vatFromGross_lines_vs_total :
    vatFromGross 3 1900 + vatFromGross 3 1900 + vatFromGross 3 1900 = 0 ∧ vatFromGross 9 1900 = 1 := by
  decide

/-- Taking VAT out of a gross and putting it back on the rest need not meet: 3 cents gross carry
0 cents VAT, leaving 3 cents net, and 19 % of 3 cents is 0.57, which rounds to 1. -/
theorem rate_on_net_shown : vatFromGross 3 1900 = 0 ∧ roundHalfEven ((3 - 0) * 1900) 10000 = 1 := by
  decide

/-! ## 5. Annual prepay

A customer pays ten months ahead, and every €1 of that balance pays €1.20 of the monthly invoices
(`BillingArithmetic.ApplyPrepay`). `owed` is what a month still costs after account credit. A balance
that covers it gives ten twelfths of it, and the rest is the bonus; a smaller one is all taken, with a
fifth of it as the bonus, and what is left is charged. The VAT inside what is taken is the balance's
VAT in proportion, and all of it once the balance is used up. -/

/-- What a month takes from the prepaid balance: `applied`, the VAT inside it, the `bonus` on top, and
what is left to charge (`due`). -/
structure PrepayDraw where
  applied : Nat
  vat : Nat
  bonus : Nat
  due : Nat
  deriving DecidableEq, Repr

/-- What pays a month of `owed` in full: ten twelfths of it. -/
def prepayWhole (owed : Nat) : Nat := roundHalfUp (owed * 10) 12

/-- `BillingArithmetic.ApplyPrepay`: a month of `owed` drawn on a balance that holds `vat` of VAT. -/
def applyPrepay (balance vat owed : Nat) : PrepayDraw :=
  if balance = 0 ∨ owed = 0 then ⟨0, 0, 0, owed⟩ else
  let applied := min balance (prepayWhole owed)
  let bonus := if applied = prepayWhole owed then owed - applied else roundHalfUp applied 5
  ⟨applied, if applied = balance then vat else roundHalfUp (vat * applied) balance, bonus,
    owed - applied - bonus⟩

/-- Ten twelfths of a month are within half a cent, and never more than the month. -/
theorem prepayWhole_close (owed : Nat) :
    10 * owed < 12 * prepayWhole owed + 6 ∧ 12 * prepayWhole owed ≤ 10 * owed + 6 ∧
      prepayWhole owed ≤ owed := by
  have h := roundHalfUp_close (a := owed * 10) (b := 12) (by omega)
  unfold prepayWhole
  generalize roundHalfUp (owed * 10) 12 = q at *
  omega

/-- Rounding half up a part of `v` that is at most all of it gives at most `v`. -/
theorem roundHalfUp_part_le {v a b : Nat} (hb : 0 < b) (h : a ≤ b) : roundHalfUp (v * a) b ≤ v := by
  have hm : v * a ≤ v * b := Nat.mul_le_mul_left v h
  have hc := (roundHalfUp_close (a := v * a) hb).2
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_right (a := 2 * b)
  have e1 : roundHalfUp (v * a) b * (2 * b) = 2 * (roundHalfUp (v * a) b * b) := by
    rw [Nat.mul_left_comm]
  have e2 : (v + 1) * (2 * b) = 2 * (v * b) + 2 * b := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]
  rw [Nat.succ_eq_add_one, e1, e2]
  omega

/-- **A month drawn on a prepaid balance adds up.** What the balance gives, the bonus and what is
charged are exactly the month. No more is taken than the balance holds, nor more VAT than is in it,
and a balance that is used up has given all its VAT: over its life it deducts the VAT it charged, to
the cent. A balance of ten twelfths of the month or more leaves nothing to charge. -/
theorem prepay_step (balance vat owed : Nat) :
    let d := applyPrepay balance vat owed
    d.applied + d.bonus + d.due = owed ∧ d.applied ≤ balance ∧ d.vat ≤ vat ∧
      (0 < owed → 0 < balance → d.applied = balance → d.vat = vat) ∧
      (prepayWhole owed ≤ balance → 0 < balance → d.due = 0) := by
  have hw := prepayWhole_close owed
  have hs := roundHalfUp_close (a := balance) (b := 5) (by omega)
  simp only [applyPrepay]
  split
  · rename_i h; refine ⟨by simp, by simp, by simp, ?_, ?_⟩ <;> simp <;> omega
  · rename_i h
    rw [not_or] at h
    have hv := roundHalfUp_part_le (v := vat) (a := min balance (prepayWhole owed)) (b := balance)
      (by omega) (Nat.min_le_left _ _)
    dsimp only
    refine ⟨?_, Nat.min_le_left _ _, ?_, ?_, ?_⟩
    · by_cases hc : prepayWhole owed ≤ balance
      · rw [Nat.min_eq_right hc, ite_eq_left rfl]; omega
      · have hm : min balance (prepayWhole owed) = balance := Nat.min_eq_left (by omega)
        rw [hm, ite_eq_right (by omega)]; omega
    · split <;> simp_all
    · intro _ _ he; rw [ite_eq_left he]
    · intro hc _; rw [Nat.min_eq_right hc, ite_eq_left rfl]; omega

/-- **The bonus is a fifth of what the balance gives**, within three fifths of a cent. -/
theorem prepay_bonus (balance vat owed : Nat) :
    5 * (applyPrepay balance vat owed).bonus ≤ (applyPrepay balance vat owed).applied + 3 ∧
      (applyPrepay balance vat owed).applied ≤ 5 * (applyPrepay balance vat owed).bonus + 3 := by
  have hw := prepayWhole_close owed
  have hs := roundHalfUp_close (a := balance) (b := 5) (by omega)
  unfold applyPrepay
  split
  · simp
  · dsimp only
    by_cases hc : prepayWhole owed ≤ balance
    · rw [Nat.min_eq_right hc, ite_eq_left rfl]; omega
    · have hm : min balance (prepayWhole owed) = balance := Nat.min_eq_left (by omega)
      rw [hm, ite_eq_right (by omega)]; omega

/-- **Ten months paid ahead pay twelve.** Twelve equal months take ten months' price, give or take
six cents of rounding over the year. -/
theorem prepay_year (month : Nat) :
    12 * prepayWhole month ≤ 10 * month + 6 ∧ 10 * month ≤ 12 * prepayWhole month + 6 := by
  have := prepayWhole_close month; omega

end ZektorVerified.Billing
