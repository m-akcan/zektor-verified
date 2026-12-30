/-!
# A database's life

One database's status (`Instance.Status`) from its owner's side, as the backend's TLA+ model
`verification/database-lifecycle/DatabaseLifecycle.tla` draws it, from every place the code writes
it. TLC checked one rule over 35 states: a deleted database stays deleted (`DeletedIsFinal`).
Here the rules are proven for every run, with any number of queued teardowns; where the code
differs from the TLA+ model, the code is what is modelled (backend 3.73.4, commit `b8bbc2b`). As in
the TLA+ model, each kind of job runs at most once at a time, and a job's read-again and write is
one step (`JobStatus.TrySetAsync` is one conditional `UPDATE`); so is a teardown, which in the code
works for minutes between its read and its write. At most one customer's deletion and one
dunning's are between their read and their write at a time.

Read again against backend commit `fa9e91f` (3.81.9): the steps below are still what the code does.
What it refuses in addition since, such as a restore beside a plan change or a job that runs again
after its action ended, only takes runs away, so what is proven for every run still holds. How a
copy is cleaned before it is used is in `Processes/CopyCleaning.lean`.

The backend code each step models:

* `order`: `InstanceCreation` (an order), `InstanceBranches` (a branch), `RestoreJobs` (a restore
  into a new database). Each saves the row as Creating and queues provisioning.
* `provisionEnds`: `InstanceProvisioner`. Its last write goes through `JobStatus.TrySetAsync`: Active
  or Error only over Creating. Deleted meanwhile, `LeaveToOthersAsync` queues a teardown of what it
  deployed.
* `scaleStarts`, `scaleEnds`: a plan or settings change (`InstanceChanges`). The status stays Active.
* `restoreRequests`, `restoreStarts`, `restoreEnds`: a restore over the database. The request
  (`RestoreRequests.RestoreBackupAsync`) refuses Maintenance and, since #444, Stopped
  (`BackupChecks.EnsureNotSuspended`), and queues the job. The job
  (`CnpgRestore.PerformCnpgRestoreAsync`) refuses a database being deleted or deleted, then writes
  Restoring over the status it loaded, and Active or Error only over Restoring. The TLA+ model
  starts a restore only from Active, in one step.
* `upgradeStarts`, `upgradeEnds`: a major or minor upgrade (`MajorUpgradeService`,
  `MinorUpgradeService`): Maintenance from Active, Active again only over Maintenance; deleted
  meanwhile, a teardown is queued.
* `moveStarts`, `moveEnds`: a platform move (`StorageMoveService`, `ServerRescaleService`,
  `ServerMoveService`, `CnpgMigrationService`): the same, ending Active or Error.
* `suspend`, `resume`: dunning stops an Active database and starts it again once paid
  (`DunningService.SuspendCustomerInstances`, `ResumeInstances`), through `TrySetAsync`.
* `deleteReads`, `deleteWrites`: a deletion. The customer's (`InstanceDeletion.DeleteInstanceById`)
  reads the row, refuses Deleted and Maintenance (a database already Deleting may be deleted
  again), and then writes Deleting with one `UPDATE … WHERE id AND NOT deletion_protection`; since
  #444 also `AND status <> DELETED AND deleted_at IS NULL`. Dunning's
  (`DunningService.TerminateCustomerInstances`) loads every database not Deleting or Deleted and
  saves Deleting over whatever is there by then. Each queues a teardown. The TLA+ model makes the
  read and the write one step; the code doesn't.
* `teardownRuns`: a queued teardown (`InstanceDeletion.CompleteInstanceDeletionAsync`). It refuses
  a database that isn't Deleting, Deleted or Error unless `DeletedAt` is set. Its end writes Deleted
  and `DeletedAt` together with `JobStatus.TryMarkDeletedAsync`, or Error with `TrySetAsync`, and
  writes nothing if `DeletedAt` was already set.

`Guards` turns the code's guards on and off. `code` is the code as it is; `before444` is it
before backend #444; `fixed` adds a guard the code still lacks, dunning's save also refusing a
deleted database.
-/

namespace ZektorVerified.Processes.DatabaseLifecycle

/-- A database's status, as the dashboard shows it. `none` is a database not yet ordered;
`inprogress` is Restoring; `suspended` is Stopped (unpaid). -/
inductive Status
  | none | creating | active | error | deleting | deleted | inprogress | suspended | maintenance
  deriving DecidableEq, Repr

/-- Who deletes a database: its owner, or dunning at the end of an unpaid account. -/
inductive Who | customer | dunning
  deriving DecidableEq, Repr

/-- The guards whose effect the theorems compare. -/
structure Guards where
  /-- Provisioning's last write only over Creating (`TrySetAsync`; bug 10 before). -/
  provisionChecks : Bool
  /-- A teardown that fails leaves a database deleted before (`DeletedAt` set) as it is. -/
  teardownKeepsDeleted : Bool
  /-- The customer's deletion never writes over Deleted or a set `DeletedAt` (#444). -/
  customerWriteChecks : Bool
  /-- Dunning's deletion never writes over Deleted or a set `DeletedAt`. The code lacks it. -/
  dunningWriteChecks : Bool
  /-- A restore request refuses a Stopped database (#444). -/
  restoreRefusesStopped : Bool
  deriving DecidableEq, Repr

/-- The code as it is, since backend #444. -/
def code : Guards := ⟨true, true, true, false, true⟩

/-- The code before backend #444. -/
def before444 : Guards := ⟨true, true, false, false, false⟩

/-- The code with dunning's save checked as the customer's deletion is. -/
def fixed : Guards := ⟨true, true, true, true, true⟩

/-- One database and the jobs and requests about it. -/
structure State where
  status : Status
  /-- A provisioning job is running. -/
  prov : Bool
  /-- An upgrade's job is running. -/
  upgrade : Bool
  /-- A platform move is running. -/
  move : Bool
  /-- A plan or settings change is running. -/
  scaling : Bool
  /-- `DeletedAt` is set: a teardown deleted it. -/
  gone : Bool
  /-- Queued teardowns not yet run. -/
  teardowns : Nat
  /-- A restore over it is requested and its job queued. -/
  restoreQueued : Bool
  /-- A customer's deletion is between its read and its write. -/
  custRead : Bool
  /-- Dunning's deletion is between its load and its save. -/
  dunRead : Bool
  deriving DecidableEq, Repr

/-- Not ordered, nothing running. -/
def init : State := ⟨.none, false, false, false, false, false, 0, false, false, false⟩

/-- Being deleted or deleted (`JobStatus.IsDeleted`). -/
def isDeleted (s : Status) : Bool := s == .deleting || s == .deleted

/-- Whether a deletion of this kind may start from a status. -/
def mayDelete : Who → Status → Bool
  | .customer, s => s != .none && s != .maintenance && s != .deleted
  | .dunning, s => s != .none && s != .deleting && s != .deleted

/-- Provisioning ends, `ok` or failing. -/
def provisionEnd (G : Guards) (s : State) (ok : Bool) : State :=
  { s with
    status := if s.status == .creating || !G.provisionChecks then (if ok then .active else .error)
      else s.status
    prov := false
    teardowns := if G.provisionChecks && isDeleted s.status then s.teardowns + 1 else s.teardowns }

/-- An upgrade ends. -/
def upgradeEnd (s : State) : State :=
  { s with
    status := if s.status == .maintenance then .active else s.status
    upgrade := false
    teardowns := if isDeleted s.status then s.teardowns + 1 else s.teardowns }

/-- A move ends, `ok` or failing. -/
def moveEnd (s : State) (ok : Bool) : State :=
  { s with
    status := if s.status == .maintenance then (if ok then .active else .error) else s.status
    move := false
    teardowns := if isDeleted s.status then s.teardowns + 1 else s.teardowns }

/-- Whether a deletion's write is checked against a finished teardown. -/
def Guards.writeChecks (G : Guards) : Who → Bool
  | .customer => G.customerWriteChecks
  | .dunning => G.dunningWriteChecks

/-- Whether a deletion by `w` is between its read and its write. -/
def State.reading (s : State) : Who → Bool
  | .customer => s.custRead
  | .dunning => s.dunRead

/-- Mark a deletion by `w` as between its read and its write, or not. -/
def State.setReading (s : State) (w : Who) (b : Bool) : State :=
  match w with
  | .customer => { s with custRead := b }
  | .dunning => { s with dunRead := b }

/-- A deletion's write by `w`. -/
def deleteWrite (G : Guards) (s : State) (w : Who) : State :=
  if !G.writeChecks w || (s.status != .deleted && !s.gone) then
    { s.setReading w false with status := .deleting, teardowns := s.teardowns + 1 }
  else s.setReading w false

/-- A restore's job starts: it refuses a database being deleted or deleted, and otherwise writes
Restoring over the status it loaded. -/
def restoreStart (s : State) : State :=
  if isDeleted s.status then { s with restoreQueued := false }
  else { s with status := .inprogress, restoreQueued := false }

/-- A queued teardown runs, `ok` or failing. -/
def teardown (G : Guards) (s : State) (ok : Bool) : State :=
  let t := { s with teardowns := s.teardowns - 1 }
  if !s.gone && !(s.status == .deleting || s.status == .deleted || s.status == .error) then t
  else if s.gone then (if !ok && !G.teardownKeepsDeleted then { t with status := .error } else t)
  else if ok then { t with status := .deleted, gone := true }
  else { t with status := .error }

/-- One step: a request, or a job's start or end. -/
inductive Step (G : Guards) : State → State → Prop
  | order {s : State} : s.status = .none → Step G s { s with status := .creating, prov := true }
  | provisionEnds {s : State} (ok : Bool) : s.prov = true → Step G s (provisionEnd G s ok)
  | scaleStarts {s : State} : s.status = .active → s.scaling = false →
      Step G s { s with scaling := true }
  | scaleEnds {s : State} : s.scaling = true → Step G s { s with scaling := false }
  | restoreRequests {s : State} : s.status ≠ .none → s.status ≠ .maintenance →
      s.status ≠ .deleted → (G.restoreRefusesStopped = true → s.status ≠ .suspended) →
      s.restoreQueued = false → Step G s { s with restoreQueued := true }
  | restoreStarts {s : State} : s.restoreQueued = true → Step G s (restoreStart s)
  | restoreEnds {s : State} (ok : Bool) : s.status = .inprogress →
      Step G s { s with status := if ok then .active else .error }
  | upgradeStarts {s : State} : s.status = .active → s.upgrade = false → s.scaling = false →
      s.move = false → Step G s { s with status := .maintenance, upgrade := true }
  | upgradeEnds {s : State} : s.upgrade = true → Step G s (upgradeEnd s)
  | moveStarts {s : State} : s.status = .active → s.move = false → s.upgrade = false →
      Step G s { s with status := .maintenance, move := true }
  | moveEnds {s : State} (ok : Bool) : s.move = true → Step G s (moveEnd s ok)
  | suspend {s : State} : s.status = .active → Step G s { s with status := .suspended }
  | resume {s : State} (ok : Bool) : s.status = .suspended →
      Step G s { s with status := if ok then .active else .error }
  | deleteReads {s : State} (w : Who) : s.reading w = false → mayDelete w s.status = true →
      Step G s (s.setReading w true)
  | deleteWrites {s : State} (w : Who) : s.reading w = true → Step G s (deleteWrite G s w)
  | teardownRuns {s : State} (ok : Bool) : 0 < s.teardowns → Step G s (teardown G s ok)

/-- The states reachable from `init`. -/
inductive Reachable (G : Guards) : State → Prop
  | init : Reachable G init
  | step {s t : State} : Reachable G s → Step G s t → Reachable G t

/-! ## The rules -/

/-- A deleted database stays deleted: once `DeletedAt` is set, the status is Deleted. -/
def DeletedIsFinal (s : State) : Prop := s.gone = true → s.status = .deleted

/-- A deleted database is never live again: once `DeletedAt` is set, it shows Deleted or Deleting. -/
def DeletedNeverLive (s : State) : Prop := s.gone = true → isDeleted s.status = true

/-- A database being deleted has a teardown queued that will move it on. -/
def DeletingHasATeardown (s : State) : Prop := s.status = .deleting → 0 < s.teardowns

/-- A database in Maintenance has the job running that put it there, which ends it. -/
def MaintenanceHasAJob (s : State) : Prop := s.status = .maintenance → s.upgrade = true ∨ s.move = true

/-! ## With every deletion's write checked -/

/-- What holds in every reachable state of `fixed`. -/
structure Inv (s : State) : Prop where
  final : DeletedIsFinal s
  tear : DeletingHasATeardown s

/-- `Inv` holds before anything is ordered. -/
theorem inv_init : Inv init :=
  ⟨by simp [DeletedIsFinal, init], by simp [DeletingHasATeardown, init]⟩

/-- Every step of `fixed` keeps `Inv`. -/
theorem Inv.step {s t : State} (h : Inv s) (hst : Step fixed s t) : Inv t := by
  obtain ⟨hf, ht⟩ := h
  unfold DeletedIsFinal at hf
  unfold DeletingHasATeardown at ht
  cases hst with
  | order h1 => exact ⟨by simp_all [DeletedIsFinal], by simp [DeletingHasATeardown]⟩
  | provisionEnds ok h1 =>
    refine ⟨?_, ?_⟩ <;>
    simp only [DeletedIsFinal, DeletingHasATeardown, provisionEnd, fixed] <;>
    cases hs : s.status <;> cases ok <;> simp_all [isDeleted]
  | scaleStarts => exact ⟨hf, ht⟩
  | scaleEnds => exact ⟨hf, ht⟩
  | restoreRequests => exact ⟨hf, ht⟩
  | restoreStarts h1 =>
    refine ⟨?_, ?_⟩ <;>
    simp only [DeletedIsFinal, DeletingHasATeardown, restoreStart] <;>
    cases hs : s.status <;> simp_all [isDeleted]
  | restoreEnds ok h1 =>
    refine ⟨?_, by cases ok <;> simp [DeletingHasATeardown]⟩
    intro hg; have := hf hg; simp_all
  | upgradeStarts h1 =>
    refine ⟨?_, by simp [DeletingHasATeardown]⟩
    intro hg; have := hf hg; simp_all
  | upgradeEnds h1 =>
    refine ⟨?_, ?_⟩ <;>
    simp only [DeletedIsFinal, DeletingHasATeardown, upgradeEnd] <;>
    cases hs : s.status <;> simp_all [isDeleted]
  | moveStarts h1 =>
    refine ⟨?_, by simp [DeletingHasATeardown]⟩
    intro hg; have := hf hg; simp_all
  | moveEnds ok h1 =>
    refine ⟨?_, ?_⟩ <;>
    simp only [DeletedIsFinal, DeletingHasATeardown, moveEnd] <;>
    cases hs : s.status <;> cases ok <;> simp_all [isDeleted]
  | suspend h1 =>
    refine ⟨?_, by simp [DeletingHasATeardown]⟩
    intro hg; have := hf hg; simp_all
  | resume ok h1 =>
    refine ⟨?_, by cases ok <;> simp [DeletingHasATeardown]⟩
    intro hg; have := hf hg; simp_all
  | deleteReads w h1 h2 => cases w <;> exact ⟨hf, ht⟩
  | deleteWrites w h1 =>
    have hw : fixed.writeChecks w = true := by cases w <;> rfl
    refine ⟨?_, ?_⟩ <;>
    simp only [DeletedIsFinal, DeletingHasATeardown, deleteWrite, hw] <;>
    cases w <;> cases hg : s.gone <;> cases hs : s.status <;> simp_all [State.setReading]
  | teardownRuns ok h1 =>
    refine ⟨?_, ?_⟩ <;>
    simp only [DeletedIsFinal, DeletingHasATeardown, teardown, fixed] <;>
    cases hg : s.gone <;> cases hs : s.status <;> cases ok <;> simp_all

/-- `Inv` holds in every state `fixed` reaches. -/
theorem inv_reachable {s : State} (h : Reachable fixed s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ hst ih => exact ih.step hst

/-- **A deleted database stays deleted**, once neither deletion writes over a finished teardown:
the customer's since #444, and dunning's too (`fixed`). Every job's last write goes over only the
status it started from or set itself; a job that finds its database deleted queues a teardown,
which writes nothing once `DeletedAt` is set. In the code, only dunning's save can still write
Deleting over Deleted (`deletedIsFinal_breaks_byDunning`). -/
theorem deletedIsFinal_invariant {s : State} (h : Reachable fixed s) : DeletedIsFinal s :=
  (inv_reachable h).final

/-- **A database being deleted always has a teardown on its way**, with every deletion's write
checked: every Deleting is written together with a queued teardown, and every teardown that finds
it Deleting moves it on, to Deleted or Error. -/
theorem deletingHasATeardown_invariant {s : State} (h : Reachable fixed s) :
    DeletingHasATeardown s :=
  (inv_reachable h).tear

/-- The code and `fixed` differ only in dunning's save: a run in which dunning deletes nothing is a
run of both, so the two rules above hold for it in the code. -/
theorem code_eq : code = { fixed with dunningWriteChecks := false } := rfl

/-! ## The code: a deleted database is never live again -/

/-- Every step keeps `DeletedNeverLive`, whatever the deletions check, as long as provisioning and
the teardown keep their guards: with `DeletedAt` set, only a deletion's write changes the status,
and it writes Deleting. -/
theorem deletedNeverLive_step {G : Guards} (hp : G.provisionChecks = true)
    (hk : G.teardownKeepsDeleted = true) {s t : State} (h : DeletedNeverLive s) (hst : Step G s t) :
    DeletedNeverLive t := by
  unfold DeletedNeverLive at h ⊢
  cases hst with
  | order h1 => intro hg; have := h hg; simp_all [isDeleted]
  | provisionEnds ok h1 =>
    simp only [provisionEnd, hp]
    cases hs : s.status <;> cases ok <;> simp_all [isDeleted]
  | scaleStarts => exact h
  | scaleEnds => exact h
  | restoreRequests => exact h
  | restoreStarts h1 =>
    simp only [restoreStart]
    cases hs : s.status <;> simp_all [isDeleted]
  | restoreEnds ok h1 => intro hg; have := h hg; simp_all [isDeleted]
  | upgradeStarts h1 => intro hg; have := h hg; simp_all [isDeleted]
  | upgradeEnds h1 =>
    simp only [upgradeEnd]
    cases hs : s.status <;> simp_all [isDeleted]
  | moveStarts h1 => intro hg; have := h hg; simp_all [isDeleted]
  | moveEnds ok h1 =>
    simp only [moveEnd]
    cases hs : s.status <;> cases ok <;> simp_all [isDeleted]
  | suspend h1 => intro hg; have := h hg; simp_all [isDeleted]
  | resume ok h1 => intro hg; have := h hg; simp_all [isDeleted]
  | deleteReads w => cases w <;> exact h
  | deleteWrites w h1 =>
    unfold deleteWrite; split
    · simp [isDeleted]
    · cases w <;> exact h
  | teardownRuns ok h1 =>
    simp only [teardown, hk]
    cases hg : s.gone <;> cases hs : s.status <;> cases ok <;> simp_all [isDeleted]

/-- **A deleted database is never live again, in the code as it is** (and before #444). Once a
teardown has set `DeletedAt`, the database shows Deleted, or at worst Deleting again
(`deletedIsFinal_breaks_byDunning`); no job's end, restore, upgrade, move or resume makes it
Creating, Active, Error, Restoring, Stopped or Maintenance. -/
theorem deletedNeverLive_invariant {s : State} (h : Reachable code s) : DeletedNeverLive s := by
  induction h with
  | init => simp [DeletedNeverLive, init]
  | step _ hst ih => exact deletedNeverLive_step rfl rfl ih hst

/-! ## Maintenance always has its job -/

/-- What holds in every reachable state, whatever the guards. -/
structure MInv (s : State) : Prop where
  one : ¬ (s.upgrade = true ∧ s.move = true)
  held : MaintenanceHasAJob s

/-- Every step keeps `MInv`, whatever the guards. -/
theorem MInv.step {G : Guards} {s t : State} (h : MInv s) (hst : Step G s t) : MInv t := by
  obtain ⟨h1, h2⟩ := h
  unfold MaintenanceHasAJob at h2
  cases hst with
  | order => exact ⟨h1, by simp_all [MaintenanceHasAJob]⟩
  | provisionEnds ok =>
    refine ⟨by simpa [provisionEnd] using h1, ?_⟩
    simp only [MaintenanceHasAJob, provisionEnd]
    cases hs : s.status <;> cases ok <;> cases G.provisionChecks <;> simp_all
  | scaleStarts => exact ⟨h1, h2⟩
  | scaleEnds => exact ⟨h1, h2⟩
  | restoreRequests => exact ⟨h1, h2⟩
  | restoreStarts =>
    refine ⟨by unfold restoreStart; split <;> simpa using h1, ?_⟩
    simp only [MaintenanceHasAJob, restoreStart]
    cases hs : s.status <;> simp_all [isDeleted]
  | restoreEnds ok => exact ⟨h1, by cases ok <;> simp [MaintenanceHasAJob]⟩
  | upgradeStarts _ _ _ hm => exact ⟨by simp [hm], by simp [MaintenanceHasAJob]⟩
  | upgradeEnds hu =>
    refine ⟨by simp [upgradeEnd], ?_⟩
    simp only [MaintenanceHasAJob, upgradeEnd]
    cases hs : s.status <;> simp_all
  | moveStarts _ _ hu => exact ⟨by simp [hu], by simp [MaintenanceHasAJob]⟩
  | moveEnds ok hm =>
    refine ⟨by simp [moveEnd], ?_⟩
    simp only [MaintenanceHasAJob, moveEnd]
    cases hs : s.status <;> cases ok <;> simp_all
  | suspend => exact ⟨h1, by simp [MaintenanceHasAJob]⟩
  | resume ok => exact ⟨h1, by cases ok <;> simp [MaintenanceHasAJob]⟩
  | deleteReads w => cases w <;> exact ⟨h1, h2⟩
  | deleteWrites w =>
    unfold deleteWrite
    split
    · cases w <;> exact ⟨h1, by simp [MaintenanceHasAJob]⟩
    · cases w <;> exact ⟨h1, h2⟩
  | teardownRuns ok =>
    refine ⟨by unfold teardown; split <;> (try split) <;> (try split) <;> simpa using h1, ?_⟩
    simp only [MaintenanceHasAJob, teardown]
    cases hg : s.gone <;> cases hs : s.status <;> cases ok <;> cases G.teardownKeepsDeleted <;>
      simp_all

/-- **Maintenance always has its job.** Whatever the guards, a database in Maintenance has the
upgrade or the move running that put it there, and that job's end takes it out: no database is
left in Maintenance with nothing to end it. At most one of the two runs at a time. -/
theorem maintenanceHasAJob_invariant {G : Guards} {s : State} (h : Reachable G s) :
    MaintenanceHasAJob s := by
  have : MInv s := by
    induction h with
    | init => exact ⟨by simp [init], by simp [MaintenanceHasAJob, init]⟩
    | step _ hst ih => exact ih.step hst
  exact this.held

/-! ## Where the code breaks the rules -/

/-- **Dunning's save can still undo a deletion (the code).** Dunning loads a database to delete it
at the end of an unpaid account. Before it saves, the customer deletes the same database and its
teardown writes Deleted. Dunning's save then writes Deleting over Deleted: it sets the status on
what it loaded and checks nothing. Seven steps; the window is between dunning's load and its save,
which the customer's deletion and its whole teardown must fit into. -/
theorem deletedIsFinal_breaks_byDunning : ∃ s, Reachable code s ∧ ¬ DeletedIsFinal s := by
  have r7 : Reachable code ⟨.deleting, false, false, false, false, true, 1, false, false, false⟩ :=
    .step (.step (.step (.step (.step (.step (.step .init (.order rfl)) (.provisionEnds true rfl))
      (.deleteReads .dunning rfl rfl)) (.deleteReads .customer rfl rfl))
      (.deleteWrites .customer rfl)) (.teardownRuns true (by decide))) (.deleteWrites .dunning rfl)
  exact ⟨_, r7, by simp [DeletedIsFinal]⟩

/-- **The database then stays Deleting with nothing to move it on (the code).** After the run of
`deletedIsFinal_breaks_byDunning`, dunning's teardown runs, sees `DeletedAt` set and writes
nothing: the database shows Deleting with no teardown left. -/
theorem deletingHasATeardown_breaks_byDunning :
    ∃ s, Reachable code s ∧ ¬ DeletingHasATeardown s := by
  have r7 : Reachable code ⟨.deleting, false, false, false, false, true, 1, false, false, false⟩ :=
    .step (.step (.step (.step (.step (.step (.step .init (.order rfl)) (.provisionEnds true rfl))
      (.deleteReads .dunning rfl rfl)) (.deleteReads .customer rfl rfl))
      (.deleteWrites .customer rfl)) (.teardownRuns true (by decide))) (.deleteWrites .dunning rfl)
  have r8 : Reachable code ⟨.deleting, false, false, false, false, true, 0, false, false, false⟩ :=
    .step r7 (.teardownRuns true (by decide))
  exact ⟨_, r8, by simp [DeletingHasATeardown]⟩

/-- **Before #444, a second deletion could undo a deletion.** The customer deletes the database
and its teardown starts. The customer deletes it again, which the code allows while it is
Deleting, and that request reads Deleting just before the teardown writes Deleted. The request
then wrote Deleting over Deleted: its `UPDATE` checked only deletion protection. Seven steps.
Since #444 the `UPDATE` also requires a status other than Deleted and no `DeletedAt`. -/
theorem deletedIsFinal_breaks_before444 : ∃ s, Reachable before444 s ∧ ¬ DeletedIsFinal s := by
  have r7 : Reachable before444
      ⟨.deleting, false, false, false, false, true, 1, false, false, false⟩ :=
    .step (.step (.step (.step (.step (.step (.step .init (.order rfl)) (.provisionEnds true rfl))
      (.deleteReads .customer rfl rfl)) (.deleteWrites .customer rfl))
      (.deleteReads .customer rfl rfl)) (.teardownRuns true (by decide))) (.deleteWrites .customer rfl)
  exact ⟨_, r7, by simp [DeletedIsFinal]⟩

/-- **Before #444, the database then stayed Deleting with nothing to move it on.** After the run
of `deletedIsFinal_breaks_before444`, the second request's own teardown runs, sees `DeletedAt`
set and writes nothing. -/
theorem deletingHasATeardown_breaks_before444 :
    ∃ s, Reachable before444 s ∧ ¬ DeletingHasATeardown s := by
  have r7 : Reachable before444
      ⟨.deleting, false, false, false, false, true, 1, false, false, false⟩ :=
    .step (.step (.step (.step (.step (.step (.step .init (.order rfl)) (.provisionEnds true rfl))
      (.deleteReads .customer rfl rfl)) (.deleteWrites .customer rfl))
      (.deleteReads .customer rfl rfl)) (.teardownRuns true (by decide))) (.deleteWrites .customer rfl)
  have r8 : Reachable before444
      ⟨.deleting, false, false, false, false, true, 0, false, false, false⟩ :=
    .step r7 (.teardownRuns true (by decide))
  exact ⟨_, r8, by simp [DeletingHasATeardown]⟩

/-- **Without provisioning's check, a deletion is undone (bug 10).** Order, delete while it is
created, the teardown finishes, and provisioning then writes Active over Deleted. Five steps; with
the check (`code`, `fixed`) provisioning writes only over Creating. -/
theorem deletedIsFinal_breaks_withoutProvisionCheck :
    ∃ s, Reachable { fixed with provisionChecks := false } s ∧ ¬ DeletedIsFinal s := by
  have r5 : Reachable { fixed with provisionChecks := false }
      ⟨.active, false, false, false, false, true, 0, false, false, false⟩ :=
    .step (.step (.step (.step (.step .init (.order rfl)) (.deleteReads .customer rfl rfl))
      (.deleteWrites .customer rfl)) (.teardownRuns true (by decide))) (.provisionEnds true rfl)
  exact ⟨_, r5, by simp [DeletedIsFinal]⟩

/-- **Without the teardown's guard, a deletion is undone.** Order, delete while it is created,
provisioning fails and queues a second teardown, the first one deletes it, and the second fails
and writes Error over Deleted. Six steps; with the guard (`code`, `fixed`) a teardown writes
nothing once `DeletedAt` is set. -/
theorem deletedIsFinal_breaks_withoutTeardownGuard :
    ∃ s, Reachable { fixed with teardownKeepsDeleted := false } s ∧ ¬ DeletedIsFinal s := by
  have r6 : Reachable { fixed with teardownKeepsDeleted := false }
      ⟨.error, false, false, false, false, true, 0, false, false, false⟩ :=
    .step (.step (.step (.step (.step (.step .init (.order rfl)) (.deleteReads .customer rfl rfl))
      (.deleteWrites .customer rfl)) (.provisionEnds false rfl)) (.teardownRuns true (by decide)))
      (.teardownRuns false (by decide))
  exact ⟨_, r6, by simp [DeletedIsFinal]⟩

/-- **Before #444, a stopped database ran again without paying.** Dunning stops an unpaid
database. Its owner restores a backup over it, which no request refused while it was Stopped: the
restore writes Restoring over Stopped and Active at its end. Only `resume`, once paid, is meant
to take it out of Stopped. -/
theorem stoppedRestoredWithoutPaying_before444 :
    ∃ s t u v, Reachable before444 s ∧ s.status = .suspended ∧ Step before444 s t ∧
      Step before444 t u ∧ Step before444 u v ∧
      t.status = .suspended ∧ u.status = .inprogress ∧ v.status = .active := by
  have r3 : Reachable before444
      ⟨.suspended, false, false, false, false, false, 0, false, false, false⟩ :=
    .step (.step (.step .init (.order rfl)) (.provisionEnds true rfl)) (.suspend rfl)
  exact ⟨_, _, _, _, r3, rfl, .restoreRequests (by decide) (by decide) (by decide)
    (by intro h; cases h) rfl, .restoreStarts rfl, .restoreEnds true rfl, rfl, rfl, rfl⟩

/-- **In the code, a restore is never requested over a Stopped database.** A step that queues a
restore over a database that is Stopped is never a request: since #444 the request refuses. -/
theorem restoreRequest_refusesStopped {s t : State} (hst : Step code s t)
    (hs : s.status = .suspended) (hq : s.restoreQueued = false) : t.restoreQueued = false := by
  cases hst with
  | restoreRequests _ _ _ h4 => exact absurd hs (h4 rfl)
  | restoreStarts h1 => simp [hq] at h1
  | provisionEnds ok => simp [provisionEnd, hq]
  | upgradeEnds => simp [upgradeEnd, hq]
  | moveEnds ok => simp [moveEnd, hq]
  | deleteReads w => cases w <;> simp [State.setReading, hq]
  | deleteWrites w =>
    unfold deleteWrite; split <;> cases w <;> simp [State.setReading, hq]
  | teardownRuns ok =>
    unfold teardown; split <;> (try split) <;> (try split) <;> simp [hq]
  | _ => simp_all

/-- **A restore requested before the stop still runs (the code).** The owner asks for a restore
while the database is Active; before its job runs, dunning stops the database. The job refuses
only a database being deleted or deleted, so it writes Restoring over Stopped, and Active at its
end. The window is the restore's time in the queue. -/
theorem stoppedRestoredWithoutPaying_queued :
    ∃ s t u, Reachable code s ∧ s.status = .suspended ∧ Step code s t ∧ Step code t u ∧
      t.status = .inprogress ∧ u.status = .active := by
  have r4 : Reachable code ⟨.suspended, false, false, false, false, false, 0, true, false, false⟩ :=
    .step (.step (.step (.step .init (.order rfl)) (.provisionEnds true rfl))
      (.restoreRequests (by decide) (by decide) (by decide) (fun _ => by decide) rfl)) (.suspend rfl)
  exact ⟨_, _, _, r4, rfl, .restoreStarts rfl, .restoreEnds true rfl, rfl, rfl⟩

end ZektorVerified.Processes.DatabaseLifecycle
