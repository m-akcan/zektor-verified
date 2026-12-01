import ZektorVerified.Cidr

/-!
# IP rules at the edge

A database's IP rules reach the edge proxies as one document, stored at `acl:{instanceId}`: the
backend's `IpRestrictionService` publishes it, and the proxies evaluate it on every connection.
This module defines the document the backend publishes from the rules, and the decision the
proxies make from that document (`allowConnection` and `evaluateACL`) with each range matched as
`Cidr.contains` matches it, and proves what that decision is in terms of the rules.

A rule applies to the whole database or to one role. A role is keyed by the local part of its
username (`app` in `app.zk42`), which is what the proxy reads from a connection. `Cidr.contains`
is checked against the backend's `CidrRange.Contains` by the differential tests; here a range
never contains an address of the other family.

Definitions are generic in how a range is represented (`α`) and how a role is keyed (`κ`), so
the export can publish rule numbers to compare documents with the backend's.
-/

namespace ZektorVerified.IpAcl

/-- A client address. -/
inductive Addr
  | v4 (x : BitVec 32)
  | v6 (x : BitVec 128)

/-- A stored range: its network address and prefix length. -/
inductive Range
  | v4 (net : BitVec 32) (p : Nat)
  | v6 (net : BitVec 128) (p : Nat)

/-- Whether a range contains an address: `CidrRange.Contains`. -/
def Range.contains : Range → Addr → Bool
  | .v4 net p, .v4 x => Cidr.contains net p x
  | .v6 net p, .v6 x => Cidr.contains net p x
  | _, _ => false

/-- Whom a rule applies to. -/
inductive Scope (κ : Type)
  /-- Every connection to the database. -/
  | whole
  /-- Connections as one role, by the local part of its username. -/
  | role (key : κ)
  /-- A role rule whose role is gone, which publishing skips. -/
  | orphan

structure Rule (κ α : Type) where
  range : α
  scope : Scope κ

/-- The document at `acl:{instanceId}`: `{"instance": [...], "roles": {key: [...]}}`. -/
structure Doc (κ α : Type) where
  whole : List α
  roles : List (κ × List α)

variable {κ α : Type} [DecidableEq κ]

/-- The ranges of the rules for the whole database, in order. -/
def wholeRanges (rules : List (Rule κ α)) : List α :=
  rules.filterMap fun r => match r.scope with
    | .whole => some r.range
    | _ => none

/-- The ranges of the rules for the role keyed `k`, in order. -/
def roleRanges (k : κ) (rules : List (Rule κ α)) : List α :=
  rules.filterMap fun r => match r.scope with
    | .role k' => if k' = k then some r.range else none
    | _ => none

/-- The roles that have rules, each once, in the order of their first rule. -/
def roleKeys (rules : List (Rule κ α)) : List κ :=
  (rules.filterMap fun r => match r.scope with
    | .role k => some k
    | _ => none).eraseDups

/-- `PublishAsync`: with no rules the key is deleted (`none`); otherwise the document lists the
whole-database ranges, and each role's ranges under its key. -/
def publish (rules : List (Rule κ α)) : Option (Doc κ α) :=
  if rules.isEmpty then none
  else some ⟨wholeRanges rules, (roleKeys rules).map fun k => (k, roleRanges k rules)⟩

/-- The decision for a connection as `role` from `x`: no document, or an empty one, allows it;
otherwise the whole-database ranges, when there are any, must contain it, and so must the
role's ranges, when it has any. -/
def allowed (doc : Option (Doc κ Range)) (role : κ) (x : Addr) : Bool :=
  match doc with
  | none => true
  | some d =>
    if d.whole.isEmpty && d.roles.isEmpty then true
    else (d.whole.isEmpty || d.whole.any (·.contains x)) &&
      match d.roles.lookup role with
      | some l => l.isEmpty || l.any (·.contains x)
      | none => true

theorem lookup_map (k : κ) (keys : List κ) (f : κ → List α) :
    (keys.map fun k => (k, f k)).lookup k = if k ∈ keys then some (f k) else none := by
  induction keys with
  | nil => simp
  | cons a keys ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : k = a
    · subst h; simp
    · have : (k == a) = false := by simp [h]
      simp [this, ih, h]

theorem mem_roleKeys (k : κ) (rules : List (Rule κ α)) : k ∈ roleKeys rules ↔ roleRanges k rules ≠ [] := by
  simp only [roleKeys, List.mem_eraseDups, List.mem_filterMap, roleRanges, ne_eq,
    List.filterMap_eq_nil_iff, Classical.not_forall]
  constructor
  · rintro ⟨r, hr, hs⟩
    refine ⟨r, hr, ?_⟩
    cases h : r.scope <;> simp_all
  · rintro ⟨r, hr, hs⟩
    refine ⟨r, hr, ?_⟩
    cases h : r.scope with
    | role k' => simp_all
    | _ => simp_all

/-- Given the published document, with ranges matched as `Cidr.contains` matches them, the decision
is what the rules say: a connection as `role` from `x` is allowed exactly when the rules for the
whole database are none or one of them contains `x`, and the rules for that role are none or one
of them contains `x`. -/
theorem allowed_iff (rules : List (Rule κ Range)) (role : κ) (x : Addr) :
    allowed (publish rules) role x = true ↔
      (wholeRanges rules = [] ∨ ∃ r ∈ wholeRanges rules, r.contains x) ∧
      (roleRanges role rules = [] ∨ ∃ r ∈ roleRanges role rules, r.contains x) := by
  unfold allowed publish
  by_cases he : rules.isEmpty
  · have : rules = [] := List.isEmpty_iff.mp he
    subst this; simp [wholeRanges, roleRanges]
  · simp only [he, Bool.false_eq_true, ite_false, lookup_map, mem_roleKeys]
    have hx : ∀ (c X : Bool), (c = true → X = true) → ((if c = true then true else X) = true ↔ X = true) := by
      intro c X h; cases c <;> simp_all
    rw [hx]
    · by_cases hr : roleRanges role rules = []
      · simp [hr, List.any_eq_true, List.isEmpty_iff]
      · simp [hr, List.any_eq_true, List.isEmpty_iff]
    · intro hc
      simp only [Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff] at hc
      have hr : roleRanges role rules = [] := by
        apply Classical.byContradiction; intro h
        have := (mem_roleKeys role rules).mpr h
        rw [hc.2] at this; simp at this
      simp [hc.1, hr]

/-- With no rules, everything is allowed. -/
theorem no_rules_allow_all (role : κ) (x : Addr) :
    allowed (publish ([] : List (Rule κ Range))) role x = true := by
  simp [publish, allowed]

end ZektorVerified.IpAcl
