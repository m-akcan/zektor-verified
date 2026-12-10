/-!
# Major upgrade (PostgreSQL 16/17 → 18)

One single-copy PostgreSQL database moved from 16/17 to 18 in place, as the backend's TLA+ model
`verification/major-upgrade/MajorUpgrade.tla` describes it (`Services/MajorUpgradeService.cs`).
There are two layers, kept apart:
* what Zektor has on record: the instance's image and archive, its status, the `instance_upgrade`
  rows;
* what the Cluster really has: its manifest's image and archive, the version of its data, and
  CNPG's phase.

"Old" is 16/17 with the archive `postgres-{id}`; "new" is 18 with `postgres-{id}-pg18`
(`CnpgArchive.AfterUpgrade`).

TLC checks at most two customer requests and one backend restart. Here there are any number of
requests, and the backend may restart any number of times, at any step of the job (Hangfire runs
`RunAsync` again from the top, with the same id).

The backend code each step models (line numbers from commit `61ea5f3`):

* `customerAsks`: `StartAsync` → `PlanAsync` (`:117-122`, `:700-`): on 16/17, no running or stuck
  upgrade, the database ACTIVE.
* `startRefused`, `startSaved`: the check just before the save, the row and MAINTENANCE in one save,
  and `ux_instance_upgrade_open` over running and stuck rows (`:133-170`).
* `checkEnded`, `checkRollingBack`, `checkSeesNew`, `checkSeesOld`, `checkCantRead`: the start of
  `RunAsync` (`:185-248`). A row no longer Running ends the run. A row with an error saved by
  `RollBackAsync` goes on rolling back. Otherwise `ClusterImageAsync` reads the manifest: the new
  image is put on record and the run waits; the old one starts from the backup; anything else
  throws before `applied` is set, so the upgrade is stuck.
* `backupBefore`, `backupBeforeFails`: `BackupAsync(pg, "before")`; its failure is caught with
  `applied` false: RolledBack and ACTIVE (`:299-325`).
* `applyDeploys`, `applyFails`, `applyLandsWithError`, `applySaved`: `ApplyAsync` (`:519-533`)
  deploys image and archive in one manifest, then records them; a throw after `applied` is true is
  stuck (`:329-342`).
* `waitSeesDone`, `waitSeesFailed`, `waitTimesOut`: `WaitAsync` and the timeout (`:250-267`).
* `finishWithBackup`, `finishBackupFails`: the backup after (its failure only notifies), then
  Succeeded and ACTIVE in one save (`:271-293`). Reporting after that save is best effort
  (`ReportAsync`), so the TLA+ model's `FinishThenThrows` is the same step.
* `rollbackDeploys`, `rollbackDeployFails`, `rollbackSaved`, `rollbackDone`, `rollbackTimesOut`:
  `RollBackAsync` (`:591-612`): the error saved first, the old image and archive deployed and
  recorded, then 900 s for the cluster. `RollbackDoneThenThrows` is `rollbackDone`, as above.
* `jobEnds`, `processRestarts`: the end of a run, and a restart that runs it again.
* `pgUpgradeSucceeds`, `pgUpgradeFails`: CNPG's major-upgrade job.
* `scheduledBackup`: the nightly backup (ACTIVE only), recorded in the archive on record.
* `otherChange`: a scale, settings or storage change: refused in MAINTENANCE, deploys the record.
* `thirtyDaysPass`, `deleteMarks`, `deleteBacksOff`, `deleteStarts`, `deleteEnds`:
  `DeleteExpiredArchivesAsync` (`:377-456`) and `BackupService.DeleteArchiveAsync`.
* `restoreRequested`, `restoreMarks`, `restoreReads`, `restoreRefused`, `restoreEnds`: a backup from
  before the upgrade restored into a new database (`EnsureRestorableAcrossUpgradeAsync`,
  `RestoreJobs.MarkRestoringAsync`).
* `adminResolves`, `adminRepairs`: `ResolveStuckAsync` (`:346-375`) and the admin's own kubectl.
-/

namespace ZektorVerified.Processes.MajorUpgrade

/-- Overwrite one entry of a map indexed by `Nat`. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun k => if k = i then v else f k

/-- Reading the entry just written gives the value written. -/
@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by
  simp [upd]

/-- Reading another entry after a write gives the old value. -/
theorem upd_other {α : Type} (f : Nat → α) {i k : Nat} (v : α) (h : k ≠ i) : upd f i v k = f k := by
  simp [upd, h]

/-- A version: 16/17 and its archive `postgres-{id}`, or 18 and `postgres-{id}-pg18`. -/
inductive Ver
  | old
  | new
  deriving DecidableEq, Repr

/-- An `instance_upgrade` row; `absent` before the customer's request is saved. -/
inductive Row
  | absent
  | running
  | succeeded
  | rolledBack
  | stuck
  deriving DecidableEq, Repr

/-- Rows the index `ux_instance_upgrade_open` allows one of. -/
def Row.busy : Row → Bool
  | .running => true
  | .stuck => true
  | _ => false

/-- Where a request, and its job, is. -/
inductive Pc
  | idle
  | planned
  | refused
  | check
  | backup
  | apply
  | save
  | wait
  | finish
  | rbApply
  | rbSave
  | rbWait
  | close
  | done
  deriving DecidableEq, Repr

/-- The job's steps that act on the database: not its start (it only reads) and not after its
last save (it only reports). -/
def Pc.acting : Pc → Bool
  | .backup | .apply | .save | .wait | .finish | .rbApply | .rbSave | .rbWait => true
  | _ => false

/-- The job's steps: those that act, its start, and after its last save. -/
def Pc.isJob (p : Pc) : Bool := p.acting || p == .check || p == .close

/-- CNPG's phase of the cluster. -/
inductive Phase
  | up
  | upgrading
  | failed
  deriving DecidableEq, Repr

/-- The instance's status: ACTIVE or MAINTENANCE. -/
inductive Status
  | active
  | maintenance
  deriving DecidableEq, Repr

/-- The daily delete of the old archive. -/
inductive Del
  | idle
  | marked
  | deleting
  deriving DecidableEq, Repr

/-- A restore of a backup from before the upgrade. -/
inductive Rst
  | idle
  | queued
  | marked
  | reading
  deriving DecidableEq, Repr

/-- A backup: the archive its row names (built from the record), the archive Barman wrote it to
(the manifest's), and the version it holds. -/
structure Backup where
  onRecord : Ver
  into : Ver
  ver : Ver
  deriving DecidableEq, Repr

/-- The record and the cluster. -/
structure Db where
  /-- The manifest's image. -/
  img : Ver
  /-- The manifest's archive. -/
  arch : Ver
  /-- The version of the data directory. -/
  data : Ver
  /-- CNPG's phase. -/
  phase : Phase
  /-- The image on record. -/
  recImg : Ver
  /-- The archive on record. -/
  recArch : Ver
  deriving DecidableEq, Repr

/-- A primary that serves: the cluster is up and its image reads its data. -/
def Primary (d : Db) : Prop := d.phase = .up ∧ d.img = d.data

/-- The phase after deploying a manifest with image and archive `v`. The same manifest changes
nothing; 18 over 16/17 data starts `pg_upgrade`; anything else starts the image on its data
(a rollback starts 16/17 on its untouched data: `pg_upgrade --link` changes nothing until it
succeeds). -/
def deployPhase (d : Db) (v : Ver) : Phase :=
  if v = d.img ∧ v = d.arch then d.phase
  else if v = .new ∧ d.data = .old then .upgrading else .up

/-- A new manifest, image and archive together (`ApplyAsync`, and every render of the record). -/
def deployed (d : Db) (v : Ver) : Db :=
  { d with img := v, arch := v, phase := deployPhase d v }

/-- The parameters: whether the unique index on open rows is there. -/
structure Params where
  uniqueIndex : Bool

/-- The state: any number of requests and their rows, the record and the cluster, the backups,
the delete of the old archive, and one restore. -/
structure State where
  st : Nat → Row
  pc : Nat → Pc
  /-- The row's error saved by `RollBackAsync` before it deploys the old image. -/
  mark : Nat → Bool
  /-- 30 days have passed since the upgrade succeeded. -/
  expired : Nat → Bool
  /-- The row whose outcome was saved last. -/
  last : Option Nat
  status : Status
  db : Db
  backups : List Backup
  oldDeleted : Bool
  delPhase : Del
  restore : Rst
  /-- `OldArchiveDeletedAt` set: restores of the old archive are refused. -/
  oldMarked : Bool

/-- Before any request: 16/17 on record and running, one backup in its archive. -/
def init : State where
  st := fun _ => .absent
  pc := fun _ => .idle
  mark := fun _ => false
  expired := fun _ => false
  last := none
  status := .active
  db := ⟨.old, .old, .old, .up, .old, .old⟩
  backups := [⟨.old, .old, .old⟩]
  oldDeleted := false
  delPhase := .idle
  restore := .idle
  oldMarked := false

/-- A backup: Barman writes it where the manifest says, of the version the cluster runs; the row's
path is built from the archive on record. -/
def takeBackup (s : State) : State :=
  { s with backups := ⟨s.db.recArch, s.db.arch, s.db.data⟩ :: s.backups }

/-- A run saves its outcome `x` and goes on only to report. -/
def finish (s : State) (r : Nat) (x : Row) : State :=
  { s with st := upd s.st r x, pc := upd s.pc r .close, last := some r }

/-- `PlanAsync`: on 16/17, ACTIVE, and no running or stuck upgrade. -/
def PlanOk (s : State) : Prop :=
  s.db.recImg = .old ∧ s.status = .active ∧ ∀ q, (s.st q).busy = false

/-- One step of the system. -/
inductive Step (P : Params) : State → State → Prop
  | customerAsks {s : State} (r : Nat) : s.pc r = .idle → PlanOk s →
      Step P s { s with pc := upd s.pc r .planned }
  | startRefused {s : State} (r : Nat) : s.pc r = .planned → P.uniqueIndex = true →
      (∃ q, (s.st q).busy = true) → Step P s { s with pc := upd s.pc r .refused }
  | startSaved {s : State} (r : Nat) : s.pc r = .planned →
      (P.uniqueIndex = true → ∀ q, (s.st q).busy = false) →
      Step P s { s with
        st := upd s.st r .running
        pc := upd s.pc r .check
        status := .maintenance }
  | checkEnded {s : State} (r : Nat) : s.pc r = .check → s.st r ≠ .running →
      Step P s { s with pc := upd s.pc r .done }
  | checkRollingBack {s : State} (r : Nat) : s.pc r = .check → s.st r = .running →
      s.mark r = true → Step P s { s with pc := upd s.pc r .rbApply }
  | checkSeesNew {s : State} (r : Nat) : s.pc r = .check → s.st r = .running →
      s.mark r = false → s.db.img = .new →
      Step P s { s with
        db := { s.db with recImg := s.db.img, recArch := s.db.arch }
        pc := upd s.pc r .wait }
  | checkSeesOld {s : State} (r : Nat) : s.pc r = .check → s.st r = .running →
      s.mark r = false → s.db.img = .old → Step P s { s with pc := upd s.pc r .backup }
  | checkCantRead {s : State} (r : Nat) : s.pc r = .check → s.st r = .running →
      s.mark r = false → Step P s (finish s r .stuck)
  | backupBefore {s : State} (r : Nat) : s.pc r = .backup → Primary s.db →
      Step P s { takeBackup s with pc := upd s.pc r .apply }
  | backupBeforeFails {s : State} (r : Nat) : s.pc r = .backup →
      Step P s { finish s r .rolledBack with status := .active }
  | applyDeploys {s : State} (r : Nat) : s.pc r = .apply →
      Step P s { s with db := deployed s.db .new, pc := upd s.pc r .save }
  | applyFails {s : State} (r : Nat) : s.pc r = .apply → Step P s (finish s r .stuck)
  | applyLandsWithError {s : State} (r : Nat) : s.pc r = .apply →
      Step P s { finish s r .stuck with db := deployed s.db .new }
  | applySaved {s : State} (r : Nat) : s.pc r = .save →
      Step P s { s with
        db := { s.db with recImg := .new, recArch := .new }
        pc := upd s.pc r .wait }
  | waitSeesDone {s : State} (r : Nat) : s.pc r = .wait → Primary s.db → s.db.data = .new →
      Step P s { s with pc := upd s.pc r .finish }
  | waitSeesFailed {s : State} (r : Nat) : s.pc r = .wait → s.db.phase = .failed →
      Step P s { s with pc := upd s.pc r .rbApply, mark := upd s.mark r true }
  | waitTimesOut {s : State} (r : Nat) : s.pc r = .wait → Step P s (finish s r .stuck)
  | finishWithBackup {s : State} (r : Nat) : s.pc r = .finish → Primary s.db →
      Step P s { finish (takeBackup s) r .succeeded with status := .active }
  | finishBackupFails {s : State} (r : Nat) : s.pc r = .finish →
      Step P s { finish s r .succeeded with status := .active }
  | rollbackDeploys {s : State} (r : Nat) : s.pc r = .rbApply →
      Step P s { s with db := deployed s.db .old, pc := upd s.pc r .rbSave }
  | rollbackDeployFails {s : State} (r : Nat) : s.pc r = .rbApply → Step P s (finish s r .stuck)
  | rollbackSaved {s : State} (r : Nat) : s.pc r = .rbSave →
      Step P s { s with
        db := { s.db with recImg := .old, recArch := .old }
        pc := upd s.pc r .rbWait }
  | rollbackDone {s : State} (r : Nat) : s.pc r = .rbWait → Primary s.db →
      Step P s { finish s r .rolledBack with status := .active }
  | rollbackTimesOut {s : State} (r : Nat) : s.pc r = .rbWait → Step P s (finish s r .stuck)
  | jobEnds {s : State} (r : Nat) : s.pc r = .close → Step P s { s with pc := upd s.pc r .done }
  | processRestarts {s : State} (r : Nat) : (s.pc r).isJob = true →
      Step P s { s with pc := upd s.pc r .check }
  | pgUpgradeSucceeds {s : State} : s.db.phase = .upgrading →
      Step P s { s with db := { s.db with data := .new, phase := .up } }
  | pgUpgradeFails {s : State} : s.db.phase = .upgrading →
      Step P s { s with db := { s.db with phase := .failed } }
  | scheduledBackup {s : State} : s.status = .active → Primary s.db → Step P s (takeBackup s)
  | otherChange {s : State} : s.status = .active →
      Step P s { s with db := deployed s.db s.db.recImg }
  | thirtyDaysPass {s : State} (r : Nat) : s.st r = .succeeded → s.expired r = false →
      Step P s { s with expired := upd s.expired r true }
  | deleteMarks {s : State} : s.delPhase = .idle → s.oldMarked = false →
      (∃ r, s.st r = .succeeded ∧ s.expired r = true) → s.db.recArch ≠ .old →
      (∃ b ∈ s.backups, b.onRecord = .new) →
      Step P s { s with oldMarked := true, delPhase := .marked }
  | deleteBacksOff {s : State} : s.delPhase = .marked →
      (s.restore = .marked ∨ s.restore = .reading) →
      Step P s { s with oldMarked := false, delPhase := .idle }
  | deleteStarts {s : State} : s.delPhase = .marked → s.restore ≠ .marked →
      s.restore ≠ .reading → Step P s { s with delPhase := .deleting }
  | deleteEnds {s : State} : s.delPhase = .deleting →
      Step P s { s with oldDeleted := true, delPhase := .idle }
  | restoreRequested {s : State} : s.restore = .idle → s.status = .active →
      s.oldMarked = false → (∃ r, s.st r = .succeeded) → (∃ b ∈ s.backups, b.onRecord = .old) →
      Step P s { s with restore := .queued }
  | restoreMarks {s : State} : s.restore = .queued → Step P s { s with restore := .marked }
  | restoreReads {s : State} : s.restore = .marked → s.oldMarked = false →
      Step P s { s with restore := .reading }
  | restoreRefused {s : State} : s.restore = .marked → s.oldMarked = true →
      Step P s { s with restore := .idle }
  | restoreEnds {s : State} : s.restore = .reading → Step P s { s with restore := .idle }
  | adminResolves {s : State} (r : Nat) : s.st r = .stuck → Primary s.db →
      Step P s { s with
        st := upd s.st r (if s.db.data = .new then .succeeded else .rolledBack)
        last := some r
        db := { s.db with recImg := s.db.data, recArch := s.db.data }
        status := .active }
  | adminRepairs {s : State} : (∃ r, s.st r = .stuck) → s.db.phase ≠ .upgrading →
      ¬ Primary s.db → Step P s { s with db := deployed s.db s.db.data }

/-- The states reachable from `init`. -/
inductive Reachable (P : Params) : State → Prop
  | init : Reachable P init
  | step {s t : State} : Reachable P s → Step P s t → Reachable P t

/-! ## The rules, as the TLA+ model states them -/

/-- No data loss: the archive from before the upgrade goes only once the new archive holds a
backup of 18. -/
def OldKeptUntilVerified (s : State) : Prop :=
  s.oldDeleted = true → ∃ b ∈ s.backups, b.into = .new ∧ b.ver = .new

/-- A working primary, except in maintenance: the announced window, or a stuck upgrade the
customer and the admin were told about. -/
def PrimaryOrWindow (s : State) : Prop := ¬ Primary s.db → s.status = .maintenance

/-- An upgrade the customer is told rolled back left 16/17 running, and on record. -/
def FailedLeavesOld (s : State) : Prop :=
  ∀ r, s.last = some r → s.st r = .rolledBack → (∀ q, (s.pc q).isJob = false) →
    s.db.data = .old ∧ s.db.img = .old ∧ s.db.recImg = .old

/-- Backups and WAL never mix archives: the running version writes only into its own archive,
and every backup is recorded in the archive it went to, which holds its version. -/
def ArchivesDontMix (s : State) : Prop :=
  (Primary s.db → s.db.arch = s.db.data) ∧
    ∀ b ∈ s.backups, b.onRecord = b.into ∧ b.into = b.ver

/-- A second upgrade never acts while one acts. -/
def OneAtATime (s : State) : Prop :=
  ∀ r q, (s.pc r).acting = true → (s.pc q).acting = true → r = q

/-- Outside maintenance the record is what the cluster has. -/
def RecordMatchesCluster (s : State) : Prop :=
  s.status = .active → s.db.recImg = s.db.img ∧ s.db.recArch = s.db.arch

/-- A restore of a backup from before the upgrade never reads an archive being deleted or gone. -/
def RestoreReadsKeptArchive (s : State) : Prop :=
  s.restore = .reading → s.oldDeleted = false ∧ s.delPhase ≠ .deleting

/-- A stuck upgrade leaves the database in maintenance, as the customer and the admin are told. -/
def StuckHeld (s : State) : Prop := (∃ r, s.st r = .stuck) → s.status = .maintenance


/-! ## One invariant for all of them -/

/-- The cluster is consistent: image and archive go together, on record and in the manifest;
16/17 runs on its own data; 18 over 16/17 data is upgrading or failed, and 18 that is up has 18's
data. -/
def DbOk (d : Db) : Prop :=
  d.arch = d.img ∧ d.recArch = d.recImg ∧
    (d.img = .old → d.data = .old ∧ d.phase = .up) ∧
    (d.img = .new → (d.phase = .upgrading ∧ d.data = .old) ∨ (d.phase = .up ∧ d.data = .new) ∨
      (d.phase = .failed ∧ d.data = .old))

/-- The record is the cluster's manifest. -/
def RecOk (d : Db) : Prop := d.recImg = d.img ∧ d.recArch = d.arch

/-- 16/17 runs, and is on record. -/
def AllOld (d : Db) : Prop := d.data = .old ∧ d.img = .old ∧ d.recImg = .old

/-- What the running job may find, by its step (`p`) and whether a rollback is under way (`m`).
* Before the deploy: 16/17, on record.
* Deployed: 18 in the manifest; on record once saved; up with 18's data at the finish.
* Rolling back: 18 failed, on record; then 16/17 deployed; then on record. -/
def Sit (p : Pc) (m : Bool) (d : Db) : Prop :=
  match p with
  | .check => (m = false ∧ ((d.img = .old ∧ d.recImg = .old) ∨ d.img = .new)) ∨
      (m = true ∧ ((d.img = .new ∧ d.recImg = .new ∧ d.phase = .failed) ∨ d.img = .old))
  | .backup => m = false ∧ d.img = .old ∧ d.recImg = .old
  | .apply => m = false ∧ d.img = .old ∧ d.recImg = .old
  | .save => m = false ∧ d.img = .new
  | .wait => m = false ∧ d.img = .new ∧ d.recImg = .new
  | .finish => m = false ∧ d.img = .new ∧ d.recImg = .new ∧ d.phase = .up ∧ d.data = .new
  | .rbApply => m = true ∧ ((d.img = .new ∧ d.recImg = .new ∧ d.phase = .failed) ∨ d.img = .old)
  | .rbSave => m = true ∧ d.img = .old
  | .rbWait => m = true ∧ d.img = .old ∧ d.recImg = .old
  | _ => True

/-- One request: not yet saved until it starts; acting only while running; running means acting
or at the job's start, in a situation `Sit` allows. -/
def RowOk (x : Row) (p : Pc) (m : Bool) (d : Db) : Prop :=
  ((p = .idle ∨ p = .planned) → x = .absent ∧ m = false) ∧
    (p.acting = true → x = .running) ∧
    (x = .running → (p.acting = true ∨ p = .check) ∧ Sit p m d)

/-- The invariant behind every rule, with the unique index. -/
structure Inv (s : State) : Prop where
  db : DbOk s.db
  rows : ∀ r, RowOk (s.st r) (s.pc r) (s.mark r) s.db
  one : ∀ r q, (s.st r).busy = true → (s.st q).busy = true → r = q
  act : s.status = .active → Primary s.db ∧ RecOk s.db ∧ ∀ r, (s.st r).busy = false
  maint : s.status = .maintenance → ∃ r, (s.st r).busy = true
  stuckLast : ∀ r, s.st r = .stuck → s.last = some r
  failed : ∀ r, s.last = some r → s.st r = .rolledBack → (∀ q, s.st q ≠ .running) → AllOld s.db
  backups : ∀ b ∈ s.backups, b.onRecord = b.into ∧ b.into = b.ver
  delIff : s.oldMarked = true ↔ (s.delPhase ≠ .idle ∨ s.oldDeleted = true)
  delDone : s.oldDeleted = true → s.delPhase = .idle
  delBackup : (s.delPhase ≠ .idle ∨ s.oldDeleted = true) →
    ∃ b ∈ s.backups, b.into = .new ∧ b.ver = .new
  reading : s.restore = .reading → s.oldDeleted = false ∧ s.delPhase ≠ .deleting

/-- The invariant holds at the start. -/
theorem inv_init : Inv init where
  db := by simp [DbOk, init]
  rows := fun _ => by simp [RowOk, init, Pc.acting]
  one := fun _ _ h => by simp [init, Row.busy] at h
  act := fun _ => by simp [Primary, RecOk, init, Row.busy]
  maint := fun h => by simp [init] at h
  stuckLast := fun _ h => by simp [init] at h
  failed := fun _ h => by simp [init] at h
  backups := by simp [init]
  delIff := by simp [init]
  delDone := by simp [init]
  delBackup := by simp [init]
  reading := by simp [init]

/-- A row that isn't running doesn't depend on the cluster. -/
theorem RowOk.other {x : Row} {p : Pc} {m : Bool} {d d' : Db} (h : RowOk x p m d)
    (hx : x ≠ .running) : RowOk x p m d' :=
  ⟨h.1, h.2.1, fun hr => absurd hr hx⟩

/-- A running row: acting or at its start, in a situation `Sit` allows. -/
theorem RowOk.run {p : Pc} {m : Bool} {d : Db} (hp : p.acting = true ∨ p = .check)
    (hs : Sit p m d) : RowOk .running p m d := by
  refine ⟨fun hi => ?_, fun _ => rfl, fun _ => ⟨hp, hs⟩⟩
  rcases hi with rfl | rfl <;> simp [Pc.acting] at hp

/-- Deploying 18, or anything over 16/17's data, keeps the cluster consistent. -/
theorem DbOk.deployed {d : Db} (h : DbOk d) {v : Ver} (hv : v = .new ∨ d.data = .old) :
    DbOk (deployed d v) := by
  obtain ⟨a, b, c, e⟩ := h
  rcases d with ⟨i, ar, da, ph, ri, ra⟩
  simp only at a b c e hv
  subst a
  cases v <;> cases ar <;> cases da <;> cases ph <;>
    simp_all [DbOk, MajorUpgrade.deployed, deployPhase]

/-- Deploying the manifest the cluster has changes nothing. -/
theorem deployed_same {d : Db} (h : DbOk d) : deployed d d.img = d := by
  rcases d with ⟨i, ar, da, ph, ri, ra⟩
  obtain ⟨a, -⟩ := h
  simp only at a
  subst a
  simp [MajorUpgrade.deployed, deployPhase]

/-- The rows after a step that changes only row `r`, given the new row is fine; others keep
theirs, whatever the cluster, as long as none of them runs. -/
theorem rows_of {s : State} (h : Inv s) {r : Nat} {st' : Nat → Row} {pc' : Nat → Pc}
    {mk' : Nat → Bool} {d : Db} (hst : ∀ q, q ≠ r → st' q = s.st q)
    (hpc : ∀ q, q ≠ r → pc' q = s.pc q) (hmk : ∀ q, q ≠ r → mk' q = s.mark q)
    (hd : d = s.db ∨ ∀ q, q ≠ r → s.st q ≠ .running) (hnew : RowOk (st' r) (pc' r) (mk' r) d) :
    ∀ q, RowOk (st' q) (pc' q) (mk' q) d := by
  intro q
  by_cases hq : q = r
  · subst hq; exact hnew
  · rw [hst q hq, hpc q hq, hmk q hq]
    rcases hd with rfl | hd
    · exact h.rows q
    · exact (h.rows q).other (hd q hq)

/-- No other row runs beside a running one. -/
theorem Inv.others {s : State} (h : Inv s) {r : Nat} (hr : (s.st r).busy = true) :
    ∀ q, q ≠ r → (s.st q).busy = false := by
  intro q hq
  cases hb : (s.st q).busy
  · rfl
  · exact absurd (h.one q r hb hr) hq

/-- No other row runs beside a running one. -/
theorem Inv.notRunning {s : State} (h : Inv s) {r : Nat} (hr : (s.st r).busy = true) :
    ∀ q, q ≠ r → s.st q ≠ .running := by
  intro q hq hrun
  have := h.others hr q hq
  simp [hrun, Row.busy] at this

/-- A running job's database is in maintenance. -/
theorem Inv.maintenance {s : State} (h : Inv s) {r : Nat} (hr : s.st r = .running) :
    s.status = .maintenance := by
  cases hs : s.status
  · have := (h.act hs).2.2 r; simp [hr, Row.busy] at this
  · rfl

/-- A step of the running job that saves no outcome. -/
theorem step_run {s : State} (h : Inv s) {r : Nat} (hr : s.st r = .running) {p : Pc}
    {mk : Nat → Bool} {d : Db} {bs : List Backup} (hmk : ∀ q, q ≠ r → mk q = s.mark q)
    (hd : DbOk d) (hnew : RowOk .running p (mk r) d)
    (hbs : ∀ b ∈ bs, b.onRecord = b.into ∧ b.into = b.ver) (hsub : ∀ b ∈ s.backups, b ∈ bs) :
    Inv { s with pc := upd s.pc r p, mark := mk, db := d, backups := bs } := by
  have hbusy : (s.st r).busy = true := by simp [hr, Row.busy]
  exact {
    db := hd
    rows := rows_of h (st' := s.st) (fun _ _ => rfl) (fun q hq => upd_other _ _ hq) hmk
      (.inr (h.notRunning hbusy)) (by simpa [hr] using hnew)
    one := h.one
    act := fun ha => absurd ((h.act ha).2.2 r) (by simp [hbusy])
    maint := h.maint
    stuckLast := h.stuckLast
    failed := fun _ _ _ hn => absurd hr (hn r)
    backups := hbs
    delIff := h.delIff
    delDone := h.delDone
    delBackup := fun hp => by
      obtain ⟨b, hb, h1⟩ := h.delBackup hp; exact ⟨b, hsub b hb, h1⟩
    reading := h.reading }

/-- A step of the running job that saves its outcome `x`. -/
theorem step_finish {s : State} (h : Inv s) {r : Nat} (hr : s.st r = .running) {x : Row} {d : Db}
    {bs : List Backup} {stat : Status} (hx : x ≠ .running) (hd : DbOk d)
    (hstat : stat = .active → Primary d ∧ RecOk d ∧ x.busy = false)
    (hmaint : stat = .maintenance → x.busy = true)
    (hfail : x = .rolledBack → AllOld d)
    (hbs : ∀ b ∈ bs, b.onRecord = b.into ∧ b.into = b.ver) (hsub : ∀ b ∈ s.backups, b ∈ bs) :
    Inv { s with
      st := upd s.st r x
      pc := upd s.pc r .close
      last := some r
      db := d
      backups := bs
      status := stat } := by
  have hbusy : (s.st r).busy = true := by simp [hr, Row.busy]
  have oth := h.others hbusy
  exact {
    db := hd
    rows := rows_of h (mk' := s.mark) (fun q hq => upd_other _ _ hq) (fun q hq => upd_other _ _ hq)
      (fun _ _ => rfl) (.inr (h.notRunning hbusy))
      (by simp only [upd_same]; exact ⟨fun hp => by rcases hp with h1 | h1 <;> simp at h1,
        fun hp => by simp [Pc.acting] at hp, fun hr' => absurd hr' hx⟩)
    one := fun a b ha hb => by
      dsimp only at ha hb
      by_cases har : a = r
      · by_cases hbr : b = r
        · rw [har, hbr]
        · subst har; simp only [upd_same] at ha; rw [upd_other _ _ hbr] at hb
          simp [oth b hbr] at hb
      · rw [upd_other _ _ har] at ha; simp [oth a har] at ha
    act := fun ha => by
      obtain ⟨p1, p2, p3⟩ := hstat ha
      refine ⟨p1, p2, fun q => ?_⟩
      dsimp only
      by_cases hq : q = r
      · subst hq; simpa using p3
      · rw [upd_other _ _ hq]; exact oth q hq
    maint := fun hm => ⟨r, by simpa using hmaint hm⟩
    stuckLast := fun q hq => by
      dsimp only at hq ⊢
      by_cases hqr : q = r
      · rw [hqr]
      · rw [upd_other _ _ hqr] at hq
        have := oth q hqr; simp [hq, Row.busy] at this
    failed := fun q hl hq _ => by
      simp only [Option.some.injEq] at hl; subst hl
      simp only [upd_same] at hq; exact hfail hq
    backups := hbs
    delIff := h.delIff
    delDone := h.delDone
    delBackup := fun hp => by
      obtain ⟨b, hb, h1⟩ := h.delBackup hp; exact ⟨b, hsub b hb, h1⟩
    reading := h.reading }

/-- A step that moves a request that isn't running. -/
theorem step_pc {s : State} (h : Inv s) {r : Nat} {p : Pc} (hr : s.st r ≠ .running)
    (h1 : (p = .idle ∨ p = .planned) → s.st r = .absent ∧ s.mark r = false)
    (h2 : p.acting = false) : Inv { s with pc := upd s.pc r p } :=
  { h with
    rows := rows_of h (st' := s.st) (mk' := s.mark) (fun _ _ => rfl)
      (fun q hq => upd_other _ _ hq) (fun _ _ => rfl) (.inl rfl)
      (by simp only [upd_same]; exact ⟨h1, fun hp => by simp [h2] at hp, fun hr' => absurd hr' hr⟩) }

/-- Situations at a step allow a restart's start. -/
theorem Sit.toCheck {p : Pc} {m : Bool} {d : Db} (hp : p.acting = true ∨ p = .check)
    (hs : Sit p m d) : Sit .check m d := by
  cases p <;> simp [Pc.acting] at hp <;> simp only [Sit] at hs ⊢ <;> cases m <;> simp_all

/-- `pg_upgrade` moving on keeps the running job's situation. -/
theorem Sit.pg {p : Pc} {m : Bool} {d : Db} (hph : d.phase = .upgrading) (hs : Sit p m d)
    (d' : Db) (hi : d'.img = d.img) (hr : d'.recImg = d.recImg) : Sit p m d' := by
  cases p <;> simp only [Sit] at hs ⊢ <;> cases m <;> simp_all


/-- Every step keeps `Inv`, with the unique index. -/
theorem Inv.step {P : Params} (hP : P.uniqueIndex = true) {s t : State} (h : Inv s)
    (hst : Step P s t) : Inv t := by
  have keep : ∀ {r : Nat} {p : Pc}, s.pc r = p → p.acting = true → s.st r = .running ∧
      Sit p (s.mark r) s.db := by
    intro r p hpc hp
    have hr := (h.rows r).2.1 (by rw [hpc]; exact hp)
    have hs := ((h.rows r).2.2 hr).2
    rw [hpc] at hs
    exact ⟨hr, hs⟩
  have stuckStat : ∀ {r : Nat} {d : Db}, s.st r = .running → s.status = .active →
      Primary d ∧ RecOk d ∧ Row.stuck.busy = false := by
    intro r d hr ha
    have := h.maintenance hr; rw [ha] at this; cases this
  obtain ⟨da, db, dc, de⟩ := h.db
  cases hst with
  | customerAsks r hidle _ =>
    have h1 := (h.rows r).1 (.inl hidle)
    exact step_pc h (by rw [h1.1]; simp) (fun _ => h1) rfl
  | startRefused r hpl _ _ =>
    have h1 := (h.rows r).1 (.inr hpl)
    exact step_pc h (by rw [h1.1]; simp) (fun hp => by rcases hp with hp | hp <;> cases hp) rfl
  | startSaved r hpl hfree =>
    have hall := hfree hP
    obtain ⟨_, hmk⟩ := (h.rows r).1 (.inr hpl)
    have hact : s.status = .active := by
      cases hs : s.status
      · rfl
      · obtain ⟨q, hq⟩ := h.maint hs; simp [hall q] at hq
    obtain ⟨_, hrec, -⟩ := h.act hact
    have hsit : Sit .check (s.mark r) s.db := by
      simp only [Sit, hmk]
      left
      refine ⟨trivial, ?_⟩
      cases hi : s.db.img
      · exact .inl ⟨rfl, hrec.1.trans hi⟩
      · exact .inr rfl
    exact {
      db := h.db
      rows := rows_of h (mk' := s.mark) (fun q hq => upd_other _ _ hq)
        (fun q hq => upd_other _ _ hq) (fun _ _ => rfl) (.inl rfl)
        (by simp only [upd_same]; exact RowOk.run (.inr rfl) hsit)
      one := fun a b ha hb => by
        dsimp only at ha hb
        by_cases har : a = r <;> by_cases hbr : b = r
        · rw [har, hbr]
        · rw [upd_other _ _ hbr] at hb; simp [hall b] at hb
        · rw [upd_other _ _ har] at ha; simp [hall a] at ha
        · rw [upd_other _ _ har] at ha; simp [hall a] at ha
      act := fun ha => by simp at ha
      maint := fun _ => ⟨r, by simp [Row.busy]⟩
      stuckLast := fun q hq => by
        dsimp only at hq ⊢
        by_cases hqr : q = r
        · subst hqr; simp at hq
        · rw [upd_other _ _ hqr] at hq; have := hall q; simp [hq, Row.busy] at this
      failed := fun _ _ _ hn => absurd (upd_same s.st r .running) (hn r)
      backups := h.backups
      delIff := h.delIff
      delDone := h.delDone
      delBackup := h.delBackup
      reading := h.reading }
  | checkEnded r _ hnr =>
    exact step_pc h hnr (fun hp => by rcases hp with hp | hp <;> cases hp) rfl
  | checkRollingBack r hpc hr hm =>
    have hs := ((h.rows r).2.2 hr).2
    rw [hpc] at hs
    simp only [Sit, hm] at hs
    exact step_run h hr (p := .rbApply) (mk := s.mark) (fun _ _ => rfl) h.db
      (RowOk.run (.inl rfl) (by simp only [Sit, hm]; simpa using hs)) h.backups (fun _ hb => hb)
  | checkSeesNew r hpc hr hm hi =>
    have hs := ((h.rows r).2.2 hr).2
    rw [hpc] at hs
    exact step_run h hr (p := .wait) (mk := s.mark) (fun _ _ => rfl) ⟨da, da, dc, de⟩
      (RowOk.run (.inl rfl) (by simp only [Sit, hm]; exact ⟨trivial, hi, hi⟩)) h.backups
      (fun _ hb => hb)
  | checkSeesOld r hpc hr hm hi =>
    have hs := ((h.rows r).2.2 hr).2
    rw [hpc] at hs
    simp only [Sit, hm, hi] at hs
    have hrec : s.db.recImg = .old := by simpa using hs
    exact step_run h hr (p := .backup) (mk := s.mark) (fun _ _ => rfl) h.db
      (RowOk.run (.inl rfl) (by simp only [Sit, hm]; exact ⟨trivial, hi, hrec⟩)) h.backups
      (fun _ hb => hb)
  | checkCantRead r _ hr _ =>
    exact step_finish h hr (x := .stuck) (d := s.db) (bs := s.backups) (stat := s.status)
      (by simp) h.db (stuckStat hr) (fun _ => rfl) (fun hx => by cases hx) h.backups
      (fun _ hb => hb)
  | backupBefore r hpc _ =>
    obtain ⟨hr, hm, hi, hrec⟩ := keep hpc rfl
    have hd := (dc hi).1
    exact step_run h hr (p := .apply) (mk := s.mark) (fun _ _ => rfl) h.db
      (RowOk.run (.inl rfl) (by simp only [Sit]; exact ⟨hm, hi, hrec⟩))
      (fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · simp [db, hrec, da, hi, hd]
        · exact h.backups b hb)
      (fun _ hb => List.mem_cons_of_mem _ hb)
  | backupBeforeFails r hpc =>
    obtain ⟨hr, _, hi, hrec⟩ := keep hpc rfl
    obtain ⟨hd, hph⟩ := dc hi
    exact step_finish h hr (x := .rolledBack) (d := s.db) (bs := s.backups) (stat := .active)
      (by simp) h.db
      (fun _ => ⟨⟨hph, hi.trans hd.symm⟩, ⟨hrec.trans hi.symm, by rw [db, da, hrec, hi]⟩, rfl⟩)
      (fun hm => by cases hm) (fun _ => ⟨hd, hi, hrec⟩) h.backups (fun _ hb => hb)
  | applyDeploys r hpc =>
    obtain ⟨hr, hm, _, _⟩ := keep hpc rfl
    exact step_run h hr (p := .save) (mk := s.mark) (fun _ _ => rfl) (h.db.deployed (.inl rfl))
      (RowOk.run (.inl rfl) (by simp only [Sit]; exact ⟨hm, rfl⟩)) h.backups (fun _ hb => hb)
  | applyFails r hpc =>
    obtain ⟨hr, -⟩ := keep hpc rfl
    exact step_finish h hr (x := .stuck) (d := s.db) (bs := s.backups) (stat := s.status)
      (by simp) h.db (stuckStat hr) (fun _ => rfl) (fun hx => by cases hx) h.backups
      (fun _ hb => hb)
  | applyLandsWithError r hpc =>
    obtain ⟨hr, -⟩ := keep hpc rfl
    exact step_finish h hr (x := .stuck) (d := deployed s.db .new) (bs := s.backups)
      (stat := s.status) (by simp) (h.db.deployed (.inl rfl)) (stuckStat hr) (fun _ => rfl)
      (fun hx => by cases hx) h.backups (fun _ hb => hb)
  | applySaved r hpc =>
    obtain ⟨hr, hm, hi⟩ := keep hpc rfl
    exact step_run h hr (p := .wait) (mk := s.mark) (fun _ _ => rfl) ⟨da, rfl, dc, de⟩
      (RowOk.run (.inl rfl) (by simp [Sit, hm, hi])) h.backups
      (fun _ hb => hb)
  | waitSeesDone r hpc hpri hdn =>
    obtain ⟨hr, hm, hi, hrec⟩ := keep hpc rfl
    exact step_run h hr (p := .finish) (mk := s.mark) (fun _ _ => rfl) h.db
      (RowOk.run (.inl rfl) (by simp only [Sit]; exact ⟨hm, hi, hrec, hpri.1, hdn⟩)) h.backups
      (fun _ hb => hb)
  | waitSeesFailed r hpc hph =>
    obtain ⟨hr, _, hi, hrec⟩ := keep hpc rfl
    have hnew : RowOk .running .rbApply (upd s.mark r true r) s.db := by
      simp only [upd_same]
      exact RowOk.run (.inl rfl) (by simp [Sit, hi, hrec, hph])
    exact step_run h hr (p := .rbApply) (mk := upd s.mark r true)
      (fun q hq => upd_other _ _ hq) h.db hnew h.backups (fun _ hb => hb)
  | waitTimesOut r hpc =>
    obtain ⟨hr, -⟩ := keep hpc rfl
    exact step_finish h hr (x := .stuck) (d := s.db) (bs := s.backups) (stat := s.status)
      (by simp) h.db (stuckStat hr) (fun _ => rfl) (fun hx => by cases hx) h.backups
      (fun _ hb => hb)
  | finishWithBackup r hpc hpri =>
    obtain ⟨hr, _, hi, hrec, _, hdn⟩ := keep hpc rfl
    exact step_finish h hr (x := .succeeded) (d := s.db)
      (bs := ⟨s.db.recArch, s.db.arch, s.db.data⟩ :: s.backups) (stat := .active)
      (by simp) h.db
      (fun _ => ⟨hpri, ⟨hrec.trans hi.symm, by rw [db, da, hrec, hi]⟩, rfl⟩)
      (fun hm => by cases hm) (fun hx => by cases hx)
      (fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · simp [db, hrec, da, hi, hdn]
        · exact h.backups b hb)
      (fun _ hb => List.mem_cons_of_mem _ hb)
  | finishBackupFails r hpc =>
    obtain ⟨hr, _, hi, hrec, hph, hdn⟩ := keep hpc rfl
    exact step_finish h hr (x := .succeeded) (d := s.db) (bs := s.backups) (stat := .active)
      (by simp) h.db
      (fun _ => ⟨⟨hph, hi.trans hdn.symm⟩, ⟨hrec.trans hi.symm, by rw [db, da, hrec, hi]⟩, rfl⟩)
      (fun hm => by cases hm) (fun hx => by cases hx) h.backups (fun _ hb => hb)
  | rollbackDeploys r hpc =>
    obtain ⟨hr, hm, hs⟩ := keep hpc rfl
    have hd : s.db.data = .old := by
      rcases hs with ⟨hi, _, hph⟩ | hi
      · rcases de hi with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h2
        · rw [hph] at h1; cases h1
        · exact h2
      · exact (dc hi).1
    exact step_run h hr (p := .rbSave) (mk := s.mark) (fun _ _ => rfl) (h.db.deployed (.inr hd))
      (RowOk.run (.inl rfl) (by simp only [Sit]; exact ⟨hm, rfl⟩)) h.backups (fun _ hb => hb)
  | rollbackDeployFails r hpc =>
    obtain ⟨hr, -⟩ := keep hpc rfl
    exact step_finish h hr (x := .stuck) (d := s.db) (bs := s.backups) (stat := s.status)
      (by simp) h.db (stuckStat hr) (fun _ => rfl) (fun hx => by cases hx) h.backups
      (fun _ hb => hb)
  | rollbackSaved r hpc =>
    obtain ⟨hr, hm, hi⟩ := keep hpc rfl
    exact step_run h hr (p := .rbWait) (mk := s.mark) (fun _ _ => rfl) ⟨da, rfl, dc, de⟩
      (RowOk.run (.inl rfl) (by simp [Sit, hm, hi])) h.backups
      (fun _ hb => hb)
  | rollbackDone r hpc hpri =>
    obtain ⟨hr, _, hi, hrec⟩ := keep hpc rfl
    exact step_finish h hr (x := .rolledBack) (d := s.db) (bs := s.backups) (stat := .active)
      (by simp) h.db
      (fun _ => ⟨hpri, ⟨hrec.trans hi.symm, by rw [db, da, hrec, hi]⟩, rfl⟩)
      (fun hm => by cases hm) (fun _ => ⟨(dc hi).1, hi, hrec⟩) h.backups (fun _ hb => hb)
  | rollbackTimesOut r hpc =>
    obtain ⟨hr, -⟩ := keep hpc rfl
    exact step_finish h hr (x := .stuck) (d := s.db) (bs := s.backups) (stat := s.status)
      (by simp) h.db (stuckStat hr) (fun _ => rfl) (fun hx => by cases hx) h.backups
      (fun _ hb => hb)
  | jobEnds r hcl =>
    have hnr : s.st r ≠ .running := fun hr => by
      have := ((h.rows r).2.2 hr).1; simp [hcl, Pc.acting] at this
    exact step_pc h hnr (fun hp => by rcases hp with hp | hp <;> cases hp) rfl
  | processRestarts r hj =>
    by_cases hr : s.st r = .running
    · obtain ⟨hp, hs⟩ := (h.rows r).2.2 hr
      exact step_run h hr (p := .check) (mk := s.mark) (fun _ _ => rfl) h.db
        (RowOk.run (.inr rfl) (Sit.toCheck hp hs)) h.backups (fun _ hb => hb)
    · exact step_pc h hr (fun hp => by rcases hp with hp | hp <;> cases hp) rfl
  | pgUpgradeSucceeds hph =>
    have hi : s.db.img = .new := by
      cases hi : s.db.img
      · rw [(dc hi).2] at hph; cases hph
      · rfl
    have hd : s.db.data = .old := by
      rcases de hi with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp_all
    exact { h with
      db := ⟨da, db, fun h1 => by simp_all, fun _ => .inr (.inl ⟨rfl, rfl⟩)⟩
      rows := fun q => by
        by_cases hq : s.st q = .running
        · have hrow := h.rows q
          exact ⟨hrow.1, hrow.2.1, fun hr => ⟨(hrow.2.2 hr).1, Sit.pg hph (hrow.2.2 hr).2 _ rfl rfl⟩⟩
        · exact (h.rows q).other hq
      act := fun ha => by have := (h.act ha).1.1; rw [hph] at this; cases this
      failed := fun r hl hrb hn => by
        have := (h.failed r hl hrb hn).2.1; rw [hi] at this; cases this }
  | pgUpgradeFails hph =>
    have hi : s.db.img = .new := by
      cases hi : s.db.img
      · rw [(dc hi).2] at hph; cases hph
      · rfl
    have hd : s.db.data = .old := by
      rcases de hi with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp_all
    exact { h with
      db := ⟨da, db, fun h1 => by simp_all, fun _ => .inr (.inr ⟨rfl, hd⟩)⟩
      rows := fun q => by
        by_cases hq : s.st q = .running
        · have hrow := h.rows q
          exact ⟨hrow.1, hrow.2.1, fun hr => ⟨(hrow.2.2 hr).1, Sit.pg hph (hrow.2.2 hr).2 _ rfl rfl⟩⟩
        · exact (h.rows q).other hq
      act := fun ha => by have := (h.act ha).1.1; rw [hph] at this; cases this
      failed := fun r hl hrb hn => by
        have := (h.failed r hl hrb hn).2.1; rw [hi] at this; cases this }
  | scheduledBackup hact hpri =>
    obtain ⟨-, hrec, -⟩ := h.act hact
    exact { h with
      backups := fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨hrec.2, da.trans hpri.2⟩
        · exact h.backups b hb
      delBackup := fun hp => by
        obtain ⟨b, hb, h1⟩ := h.delBackup hp; exact ⟨b, List.mem_cons_of_mem _ hb, h1⟩ }
  | otherChange hact =>
    have he : deployed s.db s.db.recImg = s.db := by
      rw [(h.act hact).2.1.1]; exact deployed_same h.db
    rw [he]; exact h
  | thirtyDaysPass r _ _ =>
    exact { db := h.db, rows := h.rows, one := h.one, act := h.act, maint := h.maint,
            stuckLast := h.stuckLast, failed := h.failed, backups := h.backups,
            delIff := h.delIff, delDone := h.delDone, delBackup := h.delBackup,
            reading := h.reading }
  | deleteMarks _ hnm _ _ hb =>
    obtain ⟨b, hb, hbn⟩ := hb
    have hod : s.oldDeleted = false := by
      cases hd : s.oldDeleted
      · rfl
      · have := h.delIff.mpr (.inr hd); rw [hnm] at this; cases this
    exact { h with
      delIff := by simp
      delDone := fun hd => by simp [hod] at hd
      delBackup := fun _ => by
        obtain ⟨h1, h2⟩ := h.backups b hb
        exact ⟨b, hb, h1 ▸ hbn, h2 ▸ h1 ▸ hbn⟩
      reading := fun _ => ⟨hod, by simp⟩ }
  | deleteBacksOff hm _ =>
    have hod : s.oldDeleted = false := by
      cases hd : s.oldDeleted
      · rfl
      · have := h.delDone hd; rw [hm] at this; cases this
    exact { h with
      delIff := by simp [hod]
      delDone := fun _ => rfl
      delBackup := fun hp => by simp [hod] at hp
      reading := fun _ => ⟨hod, by simp⟩ }
  | deleteStarts hm _ hnr =>
    have hom : s.oldMarked = true := h.delIff.mpr (.inl (by simp [hm]))
    have hod : s.oldDeleted = false := by
      cases hd : s.oldDeleted
      · rfl
      · have := h.delDone hd; rw [hm] at this; cases this
    exact { h with
      delIff := by simp [hom]
      delDone := fun hd => by simp [hod] at hd
      delBackup := fun _ => h.delBackup (.inl (by simp [hm]))
      reading := fun hr => absurd hr hnr }
  | deleteEnds hdel =>
    have hom : s.oldMarked = true := h.delIff.mpr (.inl (by simp [hdel]))
    exact { h with
      delIff := by simp [hom]
      delDone := fun _ => rfl
      delBackup := fun _ => h.delBackup (.inl (by simp [hdel]))
      reading := fun hr => by have := (h.reading hr).2; simp [hdel] at this }
  | restoreRequested =>
    exact { h with reading := fun hr => by simp at hr }
  | restoreMarks _ =>
    exact { h with reading := fun hr => by simp at hr }
  | restoreReads _ hnm =>
    have h1 : ¬ (s.delPhase ≠ .idle ∨ s.oldDeleted = true) := fun hp => by
      have := h.delIff.mpr hp; rw [hnm] at this; cases this
    exact { h with
      reading := fun _ => ⟨by simpa using (not_or.mp h1).2, by
        have := (not_or.mp h1).1; simp at this; simp [this]⟩ }
  | restoreRefused _ _ =>
    exact { h with reading := fun hr => by simp at hr }
  | restoreEnds _ =>
    exact { h with reading := fun hr => by simp at hr }
  | adminResolves r hst hpri =>
    have hbusy : (s.st r).busy = true := by simp [hst, Row.busy]
    have oth := h.others hbusy
    have norun : ∀ q, q ≠ r → s.st q ≠ .running := h.notRunning hbusy
    have hy : (if s.db.data = .new then Row.succeeded else Row.rolledBack).busy = false := by
      by_cases hd : s.db.data = .new <;> simp [hd, Row.busy]
    exact {
      db := ⟨da, rfl, dc, de⟩
      rows := rows_of h (pc' := s.pc) (mk' := s.mark) (fun q hq => upd_other _ _ hq)
        (fun _ _ => rfl) (fun _ _ => rfl) (.inr norun)
        (by
          simp only [upd_same]
          refine ⟨fun hp => ?_, fun hp => ?_, fun hy' => ?_⟩
          · have := ((h.rows r).1 hp).1; rw [hst] at this; cases this
          · have := (h.rows r).2.1 hp; rw [hst] at this; cases this
          · by_cases hd : s.db.data = .new <;> simp [hd] at hy')
      one := fun a b ha hb => by
        dsimp only at ha hb
        by_cases har : a = r
        · subst har; simp [hy] at ha
        · rw [upd_other _ _ har] at ha; simp [oth a har] at ha
      act := fun _ => by
        refine ⟨hpri, ⟨hpri.2.symm, by simp [da, hpri.2]⟩, fun q => ?_⟩
        dsimp only
        by_cases hq : q = r
        · subst hq; simpa using hy
        · rw [upd_other _ _ hq]; exact oth q hq
      maint := fun hm => by simp at hm
      stuckLast := fun q hq => by
        dsimp only at hq ⊢
        by_cases hqr : q = r
        · subst hqr; revert hq; simp only [upd_same]; split <;> simp
        · rw [upd_other _ _ hqr] at hq; have := oth q hqr; simp [hq, Row.busy] at this
      failed := fun q hl hrb _ => by
        dsimp only at hl hrb
        simp only [Option.some.injEq] at hl; subst hl
        simp only [upd_same] at hrb
        have hd : s.db.data = .old := by
          cases hd : s.db.data
          · rfl
          · simp [hd] at hrb
        exact ⟨hd, hpri.2.trans hd, hd⟩
      backups := h.backups
      delIff := h.delIff
      delDone := h.delDone
      delBackup := h.delBackup
      reading := h.reading }
  | adminRepairs hq _ _ =>
    obtain ⟨q, hq⟩ := hq
    have hbusy : (s.st q).busy = true := by simp [hq, Row.busy]
    have norun : ∀ r, s.st r ≠ .running := fun r hr => by
      by_cases hrq : r = q
      · subst hrq; rw [hq] at hr; cases hr
      · exact h.notRunning hbusy r hrq hr
    exact { h with
      db := h.db.deployed (by cases hd : s.db.data <;> simp)
      rows := fun r => (h.rows r).other (norun r)
      act := fun ha => by have := (h.act ha).2.2 q; rw [hbusy] at this; cases this
      failed := fun r hl hrb _ => by
        have h1 := h.stuckLast q hq
        rw [hl, Option.some.injEq] at h1; subst h1
        have : s.st r = .rolledBack := hrb
        rw [hq] at this; cases this }


/-- `Inv` holds in every reachable state, with the unique index. -/
theorem inv_reachable {P : Params} (hP : P.uniqueIndex = true) {s : State} (h : Reachable P s) :
    Inv s := by
  induction h with
  | init => exact inv_init
  | step _ hst ih => exact ih.step hP hst

/-! ## The rules, for any number of requests and restarts -/

/-- **The old archive is kept until 18 is verified.** It is deleted only once the new archive
holds a backup of 18: the daily delete looks for one before it saves its mark. -/
theorem oldKeptUntilVerified_invariant {P : Params} (hP : P.uniqueIndex = true) {s : State}
    (h : Reachable P s) : OldKeptUntilVerified s :=
  fun hd => (inv_reachable hP h).delBackup (.inr hd)

/-- **A primary, or the window.** Without a primary serving, the database is in maintenance:
the upgrade's own window, or a stuck upgrade the customer and the admin were told about. -/
theorem primaryOrWindow_invariant {P : Params} (hP : P.uniqueIndex = true) {s : State}
    (h : Reachable P s) : PrimaryOrWindow s := by
  intro hnp
  cases hs : s.status
  · exact absurd ((inv_reachable hP h).act hs).1 hnp
  · rfl

/-- **Rolled back means 16/17.** When the last outcome saved is "rolled back" and no job is left,
16/17 runs on its own data and is on record. -/
theorem failedLeavesOld_invariant {P : Params} (hP : P.uniqueIndex = true) {s : State}
    (h : Reachable P s) : FailedLeavesOld s := by
  have I := inv_reachable hP h
  intro r hl hrb hj
  refine I.failed r hl hrb (fun q hq => ?_)
  have := (I.rows q).2.2 hq
  have hjq := hj q
  rcases this.1 with ha | hc
  · simp [Pc.isJob, ha] at hjq
  · simp [Pc.isJob, hc] at hjq

/-- **Archives don't mix.** A primary writes into its own version's archive, and every backup is
recorded in the archive it went to, which holds its version. -/
theorem archivesDontMix_invariant {P : Params} (hP : P.uniqueIndex = true) {s : State}
    (h : Reachable P s) : ArchivesDontMix s := by
  have I := inv_reachable hP h
  exact ⟨fun hp => I.db.1.trans hp.2, I.backups⟩

/-- **One upgrade at a time.** However many requests and restarts, at most one job acts on the
database: the index on running and stuck rows lets one in, and a re-run of a row that ended
returns at once. -/
theorem oneAtATime_invariant {P : Params} (hP : P.uniqueIndex = true) {s : State}
    (h : Reachable P s) : OneAtATime s := by
  have I := inv_reachable hP h
  intro r q hr hq
  have h1 := (I.rows r).2.1 hr
  have h2 := (I.rows q).2.1 hq
  exact I.one r q (by simp [h1, Row.busy]) (by simp [h2, Row.busy])

/-- **The record is the cluster's.** Outside maintenance the image and archive on record are the
manifest's, so every later change deploys what runs. -/
theorem recordMatchesCluster_invariant {P : Params} (hP : P.uniqueIndex = true) {s : State}
    (h : Reachable P s) : RecordMatchesCluster s :=
  fun ha => ((inv_reachable hP h).act ha).2.1

/-- **A restore reads a kept archive.** A restore of a backup from before the upgrade never reads
an archive being deleted or gone: the restore marks its backup, then checks the delete's mark; the
delete saves its mark, then backs off from a marked restore. -/
theorem restoreReadsKeptArchive_invariant {P : Params} (hP : P.uniqueIndex = true) {s : State}
    (h : Reachable P s) : RestoreReadsKeptArchive s :=
  (inv_reachable hP h).reading

/-- **Stuck holds maintenance.** A stuck upgrade leaves the database in maintenance, as the
customer and the admin are told. -/
theorem stuckHeld_invariant {P : Params} (hP : P.uniqueIndex = true) {s : State}
    (h : Reachable P s) : StuckHeld s := by
  rintro ⟨r, hr⟩
  have I := inv_reachable hP h
  cases hs : s.status
  · have := (I.act hs).2.2 r; simp [hr, Row.busy] at this
  · rfl

/-! ## Where a rule breaks -/

/-- **Without the unique index, two upgrades run at once.** Two requests both pass `PlanAsync`,
both save a running row, and both jobs find the old image and go on to their backup: two jobs
about to deploy manifests to one cluster. Six steps; `ux_instance_upgrade_open` refuses the
second save. -/
theorem oneAtATime_breaks_withoutIndex :
    ∃ s, Reachable ⟨false⟩ s ∧ ¬ OneAtATime s := by
  have plan : PlanOk init := ⟨rfl, rfl, fun _ => rfl⟩
  have r1 := Reachable.step (P := ⟨false⟩) .init (.customerAsks 0 rfl plan)
  have r2 := Reachable.step r1 (.customerAsks 1 rfl plan)
  have r3 := Reachable.step r2 (.startSaved 0 rfl (fun h => by cases h))
  have r4 := Reachable.step r3 (.startSaved 1 rfl (fun h => by cases h))
  have r5 := Reachable.step r4 (.checkSeesOld 0 rfl rfl rfl rfl)
  have r6 := Reachable.step r5 (.checkSeesOld 1 rfl rfl rfl rfl)
  exact ⟨_, r6, fun h => absurd (h 0 1 rfl rfl) (by decide)⟩

end ZektorVerified.Processes.MajorUpgrade
