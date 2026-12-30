import ZektorVerified.Processes.DatabaseLifecycle

/-!
# Copies that must be cleaned before they are used

A branch, a restore into a new database and a restore over a branch are copies of another database.
Some databases hold logins and sessions of their own that no copy may keep: such a copy is cleaned, and
its route set again, before it shows Active. The backend's TLA+ model
`verification/database-lifecycle` checks two rules for it, `ActiveIsCleaned` and `ActiveIsReachable`,
for one restore at a time. Here they are proven for any number of restores one after another, with any
failures and restarts, with each restore's steps apart, next to everything else
`Processes/DatabaseLifecycle.lean` does to a database (read against backend commit `fa9e91f`).

What each step models:

* `order`: a new database. `copy` is whether its source holds such logins. A branch is a clone, so it
  starts with them; a restore's database starts empty.
* `cloneCleaned`, `provisionEnds`: creating a branch cleans it before its route is set. If that fails,
  so does the creation.
* `restoreRequests`: `RestoreRequests.RestoreBackupAsync` or `RestorePointInTimeAsync`, and the restore
  `RestoreJobs` goes on with after a new database is created.
* `restoreStarts`: `CnpgRestore.PerformCnpgRestoreAsync` writes Restoring over the status it loaded,
  unless the database is being deleted or deleted.
* `routeTaken`: a copy's route is taken away before its cluster is. That doesn't always happen: the job
  can't always tell that this is such a copy.
* `recovered`: the old cluster is deleted and the new one recovered from the backup, which may hold the
  logins.
* `cleaned`, `routed`: the copy is cleaned, then its route set.
* `restoreEnds`: Active, only over Restoring.
* `restoreFails`, `restoreDies`: any step fails, which leaves Error (only over Restoring); or the
  process dies, and Hangfire runs the job again from its start.
* `other`: everything else that happens to the database, as `Processes/DatabaseLifecycle.lean` has it.

`Guards.oneRestore` is that no restore is asked for while another over the same database is queued or
running. The TLA+ model has one restore at a time too; `activeIsCleaned_breaks_byTwoRestores` shows that
the rules need it.

Left out: a plan change's route (refused beside a restore since 3.79.7), and who may call what.
-/

namespace ZektorVerified.Processes.CopyCleaning

open DatabaseLifecycle (Status isDeleted DeletedNeverLive)

/-- How far a restore's job is. `idle` is one not asked for, or ended. -/
inductive Phase
  | idle | queued | started | recovered | cleaned | routed
  deriving DecidableEq, Repr

/-- The job has written Restoring and not ended. -/
def Phase.running : Phase → Bool
  | .idle | .queued => false
  | _ => true

/-- The guards whose effect the theorems compare. -/
structure Guards where
  /-- A copy is cleaned before it is Active. -/
  cleans : Bool
  /-- A copy's route is set again before it is Active. -/
  routes : Bool
  /-- A restore is refused while another over the same database is asked for or running. -/
  oneRestore : Bool

/-- Any number of restores over a database at once. -/
def manyAtOnce : Guards := ⟨true, true, false⟩

/-- One restore over a database at a time. -/
def oneAtATime : Guards := ⟨true, true, true⟩

/-- One database, whether it is a copy, and its restores. -/
structure State where
  /-- Its status and the jobs about it. `restoreQueued` isn't used here: `restores` replaces it. -/
  db : DatabaseLifecycle.State
  /-- It is a copy of a database whose logins no copy may keep. -/
  copy : Bool
  /-- It holds its source's logins or sessions. -/
  dirty : Bool
  /-- A restore took its route away and none has set it again. -/
  cut : Bool
  /-- The restores over it, by number. -/
  restores : Nat → Phase

/-- Not ordered. -/
def init : State := ⟨DatabaseLifecycle.init, false, false, false, fun _ => .idle⟩

/-- Restore `r` moves on to `p`. -/
def State.at (s : State) (r : Nat) (p : Phase) : Nat → Phase := fun q => if q = r then p else s.restores q

/-- The database's status changes. -/
def State.set (s : State) (x : Status) : DatabaseLifecycle.State := { s.db with status := x }

/-- A status only the steps named here take a database out of, unless it is deleted. -/
def ours : Status → Bool
  | .none | .creating | .inprogress => true
  | _ => false

/-- One step. -/
inductive Step (G : Guards) : State → State → Prop
  | order {s : State} (copy clone : Bool) : s.db.status = .none →
      Step G s { s with db := { s.db with status := .creating, prov := true }, copy := copy,
                        dirty := copy && clone }
  | cloneCleaned {s : State} : s.db.status = .creating → s.db.prov = true →
      Step G s { s with dirty := false }
  | provisionEnds {s : State} (ok : Bool) : s.db.prov = true →
      (s.db.status = .creating → ok = true → G.cleans = true → s.dirty = false) →
      Step G s { s with db := DatabaseLifecycle.provisionEnd DatabaseLifecycle.code s.db ok }
  | restoreRequests {s : State} (r : Nat) : s.restores r = .idle → s.db.status ≠ .none →
      s.db.status ≠ .maintenance → s.db.status ≠ .deleted → s.db.status ≠ .suspended →
      (G.oneRestore = true → ∀ q, s.restores q = .idle) →
      Step G s { s with restores := s.at r .queued }
  | restoreStarts {s : State} (r : Nat) : s.restores r = .queued → isDeleted s.db.status = false →
      Step G s { s with db := s.set .inprogress, restores := s.at r .started }
  | restoreRefused {s : State} (r : Nat) : s.restores r = .queued →
      Step G s { s with restores := s.at r .idle }
  | routeTaken {s : State} (r : Nat) : s.restores r = .started → s.copy = true →
      Step G s { s with cut := true }
  | recovered {s : State} (r : Nat) (holds : Bool) : s.restores r = .started →
      Step G s { s with dirty := s.copy && holds, restores := s.at r .recovered }
  | cleaned {s : State} (r : Nat) : s.restores r = .recovered →
      Step G s { s with dirty := if G.cleans then false else s.dirty, restores := s.at r .cleaned }
  | routed {s : State} (r : Nat) : s.restores r = .cleaned →
      Step G s { s with cut := if G.routes then false else s.cut, restores := s.at r .routed }
  | restoreEnds {s : State} (r : Nat) : s.restores r = .routed → s.db.status = .inprogress →
      Step G s { s with db := s.set .active, restores := s.at r .idle }
  | restoreFails {s : State} (r : Nat) : (s.restores r).running = true →
      Step G s { s with db := s.set (if s.db.status = .inprogress then .error else s.db.status),
                        restores := s.at r .idle }
  | restoreDies {s : State} (r : Nat) : (s.restores r).running = true →
      Step G s { s with restores := s.at r .queued }
  | other {s : State} {d : DatabaseLifecycle.State} : DatabaseLifecycle.Step DatabaseLifecycle.code s.db d →
      d.restoreQueued = false →
      (ours s.db.status = true → d.status = s.db.status ∨ isDeleted d.status = true) →
      Step G s { s with db := d }

/-- The states reachable from `init`. -/
inductive Reachable (G : Guards) : State → Prop
  | init : Reachable G init
  | step {s t : State} : Reachable G s → Step G s t → Reachable G t

/-! ## The rules -/

/-- An active copy is a cleaned copy (the TLA+ rule of this name). -/
def ActiveIsCleaned (s : State) : Prop := s.db.status = .active → s.dirty = false

/-- An active database has the route a restore took away (the TLA+ rule of this name). -/
def ActiveIsReachable (s : State) : Prop := s.db.status = .active → s.cut = false

/-- A status that a database is in only after it was Active, and from which it is Active again without
being cleaned: stopped for an unpaid invoice, or under maintenance. -/
def served : Status → Bool
  | .active | .suspended | .maintenance => true
  | _ => false

/-- What holds in every state `oneAtATime` reaches. -/
structure Inv (s : State) : Prop where
  clean : served s.db.status = true → s.dirty = false ∧ s.cut = false
  one : ∀ q r, s.restores q ≠ .idle → s.restores r ≠ .idle → q = r
  /-- While a restore runs, the database shows Restoring, or was deleted meanwhile. -/
  busy : ∀ r, (s.restores r).running = true →
    s.db.status = .inprogress ∨ isDeleted s.db.status = true ∨ s.db.status = .error
  cleanedIs : ∀ r, s.restores r = .cleaned ∨ s.restores r = .routed → s.dirty = false
  routedIs : ∀ r, s.restores r = .routed → s.cut = false
  creating : s.db.status = .creating ∨ s.db.status = .none → s.cut = false

theorem inv_init : Inv init := by
  constructor <;> simp [init, DatabaseLifecycle.init, served, Phase.running]

/-- Everything else that happens to a database makes it Active, Stopped or under maintenance only
from one of these, and never undoes a deletion into a status a restore wrote. -/
theorem other_status {a b : DatabaseLifecycle.State} (h : DatabaseLifecycle.Step DatabaseLifecycle.code a b)
    (ho : ours a.status = true → b.status = a.status ∨ isDeleted b.status = true) :
    (served b.status = true → served a.status = true) ∧
      ((a.status = .inprogress ∨ isDeleted a.status = true ∨ a.status = .error) →
        b.status = .inprogress ∨ isDeleted b.status = true ∨ b.status = .error) ∧
      (b.status = .creating ∨ b.status = .none → a.status = b.status) := by
  cases h with
  | order h1 => simp [h1, ours, isDeleted] at ho
  | provisionEnds ok h1 =>
    revert ho
    simp only [DatabaseLifecycle.provisionEnd, DatabaseLifecycle.code]
    cases hs : a.status <;> cases ok <;> simp [ours, isDeleted, served]
  | scaleStarts => simp
  | scaleEnds => simp
  | restoreRequests => simp
  | restoreStarts h1 =>
    revert ho
    simp only [DatabaseLifecycle.restoreStart]
    cases hs : a.status <;> simp [ours, isDeleted, served]
  | restoreEnds ok h1 => cases ok <;> simp [h1, ours, isDeleted] at ho
  | upgradeStarts h1 => simp [h1, served, isDeleted]
  | upgradeEnds h1 =>
    simp only [DatabaseLifecycle.upgradeEnd]
    cases hs : a.status <;> simp [isDeleted, served]
  | moveStarts h1 => simp [h1, served, isDeleted]
  | moveEnds ok h1 =>
    simp only [DatabaseLifecycle.moveEnd]
    cases hs : a.status <;> cases ok <;> simp [isDeleted, served]
  | suspend h1 => simp [h1, served, isDeleted]
  | resume ok h1 => cases ok <;> simp [h1, served, isDeleted]
  | deleteReads w => cases w <;> simp [DatabaseLifecycle.State.setReading]
  | deleteWrites w =>
    unfold DatabaseLifecycle.deleteWrite
    split
    · simp [served, isDeleted]
    · cases w <;> simp [DatabaseLifecycle.State.setReading]
  | teardownRuns ok =>
    simp only [DatabaseLifecycle.teardown, DatabaseLifecycle.code]
    cases hg : a.gone <;> cases hs : a.status <;> cases ok <;> simp [isDeleted, served]

/-- Provisioning's end makes a database Active only from Creating. -/
theorem provisionEnd_status (a : DatabaseLifecycle.State) (ok : Bool) :
    let b := DatabaseLifecycle.provisionEnd DatabaseLifecycle.code a ok
    (served b.status = true → served a.status = true ∨ (a.status = .creating ∧ ok = true)) ∧
      ((a.status = .inprogress ∨ isDeleted a.status = true ∨ a.status = .error) →
        b.status = .inprogress ∨ isDeleted b.status = true ∨ b.status = .error) ∧
      (b.status = .creating ∨ b.status = .none → a.status = .creating ∨ a.status = .none) := by
  simp only [DatabaseLifecycle.provisionEnd, DatabaseLifecycle.code]
  cases hs : a.status <;> cases ok <;> simp [isDeleted, served]

/-- A database that is Restoring, deleted or failed isn't in use, nor about to be created. -/
theorem busy_not {x : Status} (h : x = .inprogress ∨ isDeleted x = true ∨ x = .error) :
    served x ≠ true ∧ ¬ (x = .creating ∨ x = .none) := by
  cases x <;> simp_all [served, isDeleted]

/-- A restore that fails leaves Error over its own Restoring, and nothing else changed. -/
theorem failed_busy {x : Status} (h : x = .inprogress ∨ isDeleted x = true ∨ x = .error) :
    let y := if x = .inprogress then .error else x
    y = .inprogress ∨ isDeleted y = true ∨ y = .error := by
  cases x <;> simp_all [isDeleted]

/-- Every step of `oneAtATime` keeps `Inv`. -/
theorem Inv.step {s t : State} (h : Inv s) (hst : Step oneAtATime s t) : Inv t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  -- With restore `r` not idle, every other one is.
  have alone : ∀ r, s.restores r ≠ .idle → ∀ q, q ≠ r → s.restores q = .idle := fun r hr q hq =>
    Decidable.byContradiction fun hn => hq (h2 q r hn hr)
  -- Moving that one on keeps one at a time.
  have moved : ∀ r p, s.restores r ≠ .idle → ∀ q q', s.at r p q ≠ .idle → s.at r p q' ≠ .idle → q = q' := by
    intro r p hr q q' hq hq'
    have a := alone r hr q
    have b := alone r hr q'
    simp only [State.at] at hq hq'
    by_cases e : q = r <;> by_cases e' : q' = r <;> simp_all
  cases hst with
  | order copy clone hs =>
    have hidle : ∀ r, (s.restores r).running = false := fun r => by
      cases hr : (s.restores r).running with
      | false => rfl
      | true => have := h3 r hr; simp [hs, isDeleted] at this
    refine ⟨by simp [served], h2, ?_, ?_, h5, fun _ => h6 (.inr hs)⟩
    · intro r hr; rw [hidle r] at hr; cases hr
    · intro r hr; have := hidle r; rcases hr with hr | hr <;> (simp only at hr; rw [hr] at this; cases this)
  | cloneCleaned hs hp =>
    exact ⟨fun hv => by simp [hs, served] at hv, h2, h3, fun _ _ => rfl, h5, h6⟩
  | provisionEnds ok hp hc =>
    have hk := provisionEnd_status s.db ok
    refine ⟨fun hv => ?_, h2, fun r hr => hk.2.1 (h3 r hr), h4, h5, fun hv => h6 (hk.2.2 hv)⟩
    rcases hk.1 hv with h | ⟨h, hok⟩
    · exact h1 h
    · exact ⟨hc h hok rfl, h6 (.inl h)⟩
  | restoreRequests r hr n1 n2 n3 n4 hone =>
    have hall := hone rfl
    refine ⟨h1, ?_, ?_, ?_, ?_, h6⟩
    · intro q q' hq hq'; simp only [State.at] at hq hq'
      by_cases e : q = r <;> by_cases e' : q' = r <;> simp_all
    · intro q hq; simp only [State.at] at hq; split at hq <;> simp_all [Phase.running]
    · intro q hq; simp only [State.at] at hq; split at hq <;> simp_all
    · intro q hq; simp only [State.at] at hq; split at hq <;> simp_all
  | restoreStarts r hr hd =>
    have ha := alone r (by simp [hr])
    refine ⟨by simp [State.set, served], moved r _ (by simp [hr]), fun _ _ => .inl rfl, ?_, ?_,
      by simp [State.set]⟩
    · intro q hq; simp only [State.at] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e, ha q e] at hq
    · intro q hq; simp only [State.at] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e, ha q e] at hq
  | restoreRefused r hr =>
    have ha := alone r (by simp [hr])
    have hall : ∀ q, s.at r .idle q = .idle := fun q => by
      simp only [State.at]; split
      · rfl
      · exact ha q ‹_›
    exact ⟨h1, moved r _ (by simp [hr]), fun q hq => by simp [hall q, Phase.running] at hq,
      fun q hq => by simp [hall q] at hq, fun q hq => by simp [hall q] at hq, h6⟩
  | routeTaken r hr hc =>
    have hb := h3 r (by simp [hr, Phase.running])
    have ha := alone r (by simp [hr])
    refine ⟨?_, h2, h3, h4, ?_, ?_⟩
    · intro hv; exact absurd hv (busy_not hb).1
    · intro q hq
      by_cases e : q = r
      · simp [e, hr] at hq
      · simp [ha q e] at hq
    · intro hv; exact absurd hv (busy_not hb).2
  | recovered r holds hr =>
    have hb := h3 r (by simp [hr, Phase.running])
    have ha := alone r (by simp [hr])
    refine ⟨?_, moved r _ (by simp [hr]), ?_, ?_, ?_, h6⟩
    · intro hv; exact absurd hv (busy_not hb).1
    · intro _ _; exact hb
    · intro q hq; simp only [State.at] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e, ha q e] at hq
    · intro q hq; simp only [State.at] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e, ha q e] at hq
  | cleaned r hr =>
    have hb := h3 r (by simp [hr, Phase.running])
    have ha := alone r (by simp [hr])
    refine ⟨?_, moved r _ (by simp [hr]), fun _ _ => hb, fun _ _ => rfl, ?_, h6⟩
    · intro hv; exact ⟨rfl, (h1 hv).2⟩
    · intro q hq; simp only [State.at] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e, ha q e] at hq
  | routed r hr =>
    have hb := h3 r (by simp [hr, Phase.running])
    have hd := h4 r (.inl hr)
    exact ⟨fun _ => ⟨hd, rfl⟩, moved r _ (by simp [hr]), fun _ _ => hb, fun _ _ => hd, fun _ _ => rfl,
      fun _ => rfl⟩
  | restoreEnds r hr hs =>
    have ha := alone r (by simp [hr])
    have hall : ∀ q, s.at r .idle q = .idle := fun q => by
      simp only [State.at]; split
      · rfl
      · exact ha q ‹_›
    exact ⟨fun _ => ⟨h4 r (.inr hr), h5 r hr⟩, moved r _ (by simp [hr]),
      fun q hq => by simp [hall q, Phase.running] at hq,
      fun q hq => by simp [hall q] at hq, fun q hq => by simp [hall q] at hq, by simp [State.set]⟩
  | restoreFails r hr =>
    have hb := h3 r hr
    have hn : s.restores r ≠ .idle := by intro e; simp [e, Phase.running] at hr
    have ha := alone r hn
    have hall : ∀ q, s.at r .idle q = .idle := fun q => by
      simp only [State.at]; split
      · rfl
      · exact ha q ‹_›
    refine ⟨?_, moved r _ hn, fun q hq => by simp [hall q, Phase.running] at hq,
      fun q hq => by simp [hall q] at hq, fun q hq => by simp [hall q] at hq, ?_⟩
    · intro hv; exact absurd hv (busy_not (failed_busy hb)).1
    · intro hv; exact absurd hv (busy_not (failed_busy hb)).2
  | restoreDies r hr =>
    have hn : s.restores r ≠ .idle := by intro e; simp [e, Phase.running] at hr
    have ha := alone r hn
    refine ⟨h1, moved r _ hn, ?_, ?_, ?_, h6⟩
    · intro q hq; simp only [State.at] at hq
      by_cases e : q = r
      · simp [e, Phase.running] at hq
      · simp [e, ha q e, Phase.running] at hq
    · intro q hq; simp only [State.at] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e, ha q e] at hq
    · intro q hq; simp only [State.at] at hq
      by_cases e : q = r
      · simp [e] at hq
      · simp [e, ha q e] at hq
  | other hd hq ho =>
    have hk := other_status hd ho
    exact ⟨fun hv => h1 (hk.1 hv), h2, fun r hr => hk.2.1 (h3 r hr), h4, h5, fun hv =>
      h6 (by have := hk.2.2 hv; simp only at hv; rw [this]; exact hv)⟩

theorem inv_reachable {s : State} (h : Reachable oneAtATime s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ hst ih => exact ih.step hst

/-- **An active copy is a cleaned copy**, with one restore over it at a time: a branch, a restore into a
new database or over a branch never shows Active while it holds its source's logins or
sessions, whatever fails, dies and runs again, or is deleted meanwhile. -/
theorem activeIsCleaned_invariant {s : State} (h : Reachable oneAtATime s) : ActiveIsCleaned s :=
  fun ha => ((inv_reachable h).clean (by simp [ha, served])).1

/-- **An active copy is reachable**, with one restore over it at a time: a route that a restore took
away, also one that then died or failed, is set again before the copy shows Active. -/
theorem activeIsReachable_invariant {s : State} (h : Reachable oneAtATime s) : ActiveIsReachable s :=
  fun ha => ((inv_reachable h).clean (by simp [ha, served])).2

/-- **A deleted copy is never live again**, whatever the guards: the restores' steps keep the rule of
`Processes/DatabaseLifecycle.lean` too, any number of them at once. -/
theorem deletedNeverLive_invariant {G : Guards} {s : State} (h : Reachable G s) :
    DeletedNeverLive s.db := by
  induction h with
  | init => simp [DeletedNeverLive, init, DatabaseLifecycle.init]
  | @step s t _ hst ih =>
    cases hst with
    | order c d hs => intro hg; have := ih hg; simp [hs, isDeleted] at this
    | provisionEnds ok hp => exact DatabaseLifecycle.deletedNeverLive_step rfl rfl ih (.provisionEnds ok hp)
    | restoreStarts r hr hd => intro hg; have := ih hg; simp [hd] at this
    | restoreEnds r hr hs => intro hg; have := ih hg; simp [hs, isDeleted] at this
    | restoreFails r hr =>
      intro hg; have := ih hg
      simp only [State.set]; split
      · rename_i hs; simp [hs, isDeleted] at this
      · exact this
    | other hd => exact DatabaseLifecycle.deletedNeverLive_step rfl rfl ih hd
    | _ => exact ih

/-! ## Where the rules break -/

/-- An active copy, clean and with its route: a branch ordered, cleaned and created. -/
theorem branch_reachable (G : Guards) :
    Reachable G ⟨{ DatabaseLifecycle.init with status := .active }, true, false, false, fun _ => .idle⟩ :=
  .step (.step (.step .init (.order true true rfl)) (.cloneCleaned rfl rfl))
    (.provisionEnds true rfl (fun _ _ _ => rfl))

/-- **Two restores over the same copy at once break both rules.** The first has cleaned the copy when the second
starts: it writes Restoring over Restoring and takes the route away. The first sets the route and
writes Active. The second then recovers its backup: the copy shows Active and has its route while it
holds the logins and sessions of that backup, until the second restore cleans it. -/
theorem activeIsCleaned_breaks_byTwoRestores :
    ∃ s, Reachable manyAtOnce s ∧ ¬ ActiveIsCleaned s ∧ s.cut = false := by
  have r := branch_reachable manyAtOnce
  have r := Reachable.step r (.restoreRequests 0 rfl (by decide) (by decide) (by decide) (by decide) (by simp [manyAtOnce]))
  have r := Reachable.step r (.restoreStarts 0 rfl rfl)
  have r := Reachable.step r (.routeTaken 0 rfl rfl)
  have r := Reachable.step r (.recovered 0 true rfl)
  have r := Reachable.step r (.cleaned 0 rfl)
  have r := Reachable.step r (.restoreRequests 1 rfl (by decide) (by decide) (by decide) (by decide) (by simp [manyAtOnce]))
  have r := Reachable.step r (.restoreStarts 1 rfl rfl)
  have r := Reachable.step r (.routeTaken 1 rfl rfl)
  have r := Reachable.step r (.routed 0 rfl)
  have r := Reachable.step r (.restoreEnds 0 rfl rfl)
  have r := Reachable.step r (.recovered 1 true rfl)
  exact ⟨_, r, by simp [ActiveIsCleaned, State.set], rfl⟩

/-- **And the other rule.** The second restore takes the route away just after the first set
it, and the first writes Active: the copy shows Active and can't be reached until the second ends. -/
theorem activeIsReachable_breaks_byTwoRestores : ∃ s, Reachable manyAtOnce s ∧ ¬ ActiveIsReachable s := by
  have r := branch_reachable manyAtOnce
  have r := Reachable.step r (.restoreRequests 0 rfl (by decide) (by decide) (by decide) (by decide) (by simp [manyAtOnce]))
  have r := Reachable.step r (.restoreStarts 0 rfl rfl)
  have r := Reachable.step r (.recovered 0 true rfl)
  have r := Reachable.step r (.cleaned 0 rfl)
  have r := Reachable.step r (.routed 0 rfl)
  have r := Reachable.step r (.restoreRequests 1 rfl (by decide) (by decide) (by decide) (by decide) (by simp [manyAtOnce]))
  have r := Reachable.step r (.restoreStarts 1 rfl rfl)
  have r := Reachable.step r (.routeTaken 1 rfl rfl)
  have r := Reachable.step r (.restoreEnds 0 rfl rfl)
  exact ⟨_, r, by simp [ActiveIsReachable, State.set]⟩

/-- **Without the cleaning, a branch is Active with its source's logins** as soon as it is created. -/
theorem activeIsCleaned_breaks_withoutCleaning :
    ∃ s, Reachable { oneAtATime with cleans := false } s ∧ ¬ ActiveIsCleaned s := by
  have r := Reachable.step (G := { oneAtATime with cleans := false }) .init (.order true true rfl)
  have r := Reachable.step r (.provisionEnds true rfl (by simp))
  exact ⟨_, r, by simp [ActiveIsCleaned, DatabaseLifecycle.provisionEnd, DatabaseLifecycle.init, init]⟩

/-- **Without setting the route again, a restored copy is Active and can't be reached.** -/
theorem activeIsReachable_breaks_withoutRoute :
    ∃ s, Reachable { oneAtATime with routes := false } s ∧ ¬ ActiveIsReachable s := by
  have r := branch_reachable { oneAtATime with routes := false }
  have r := Reachable.step r (.restoreRequests 0 rfl (by decide) (by decide) (by decide) (by decide) (fun _ _ => rfl))
  have r := Reachable.step r (.restoreStarts 0 rfl rfl)
  have r := Reachable.step r (.routeTaken 0 rfl rfl)
  have r := Reachable.step r (.recovered 0 true rfl)
  have r := Reachable.step r (.cleaned 0 rfl)
  have r := Reachable.step r (.routed 0 rfl)
  have r := Reachable.step r (.restoreEnds 0 rfl rfl)
  exact ⟨_, r, by simp [ActiveIsReachable, State.set]⟩

end ZektorVerified.Processes.CopyCleaning
