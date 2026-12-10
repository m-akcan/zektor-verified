/-!
# Storage moves

One Postgres database moved by an admin onto the storage class its node gives new volumes, inside
its own CNPG cluster: from `local-path` onto the node's ZFS pool, or from the pool's plain dataset
into its encrypted one (`StorageMoveService`, `Services/StorageMove/*`, backend 3.73.4, commit
`b8bbc2b`). There is no TLA+ model of it; this one is read from the code and
`docs/ops/storage-pool-move.md`.

It keeps what Zektor has on record apart from what runs:
* on record: the status, the class (`PoolClasses.Recorded`: `OnZfsPool` and the stored class), the
  move's plan row (`InstanceStorageMove`), and the actions (`Action`, one per move or recovery);
* what runs: the cluster's storage class (`spec.storage.storageClass`), its two copies (the old
  instance and the new one, each with its class; the old one's volume and its reclaim policy), which
  of them is the primary and whether a switchover has settled, and whether the node's encryption
  is ready (`PoolClasses.ForNodeAsync`).

The steps, named after the runbook's:
* `reqCheck`, `reqCreate`: `MoveRequests.EnqueueMoveAsync`. It refuses while a move's action is
  Running, then creates the action and queues the job; the two are separate reads and writes.
* `recRequest`: `EnqueueRecoveryAsync`: only when the database's last move action failed, it is
  under maintenance and no move runs. Its reads and its write are one step here.
* `mvResume`, `mvPlan`, `mvRefuse`, `jobDrop`: `MoveJobs.MoveJobAsync`, under its Hangfire lock:
  an action no longer Running is dropped; one with progress resumes at `reconcile`; otherwise
  `MovePlanner.PlanAsync` (its checks 1, 2, 5 and 6 below, the rest abstracted: a plan may always be
  refused), the plan row, then S1.
* `rcIdle`, `rcStart`: `RecoverJobAsync`, under its own lock.
* `s1…` to `s11…`: `MoveSteps`. S2 (the pool grows) and S10 (snapshot section, manifest file)
  change nothing modelled. S9 waits for the old primary to rejoin, sets one instance and has the
  operator remove the other, or removes the old one by hand while it isn't the primary.
* `finish`, `s13`, `done`: `MoveOutcome.FinishAsync`: Active, the old plaintext dataset discarded
  (`DiscardOldDatasetAsync`, S13, after a move off the plain pool into the encrypted one), the
  post-move backup, the action finished.
* `recStuck`, `recForward`, `recBack`: `MoveOutcome.ReconcileAsync`, after any failure, a run cut
  off by a restart, or a recovery: from the live cluster and the latest plan row it rolls back,
  rolls forward or is stuck.
* `rbScale…`, `rbClass`, `rbPv`, `rbStatus`: `RollBackAsync`.
* `stale`: `MoveSupport.CloseStaleActionsAsync`. `cut`, `s1cut`: a restart; Hangfire runs the job
  again.
* `failover`: CNPG promotes the other copy while both run. `encFlip`: the node's encryption key
  becomes ready or stops being. `manualRemove`: the admin removes a released volume a finished
  move left. `otherCheck`, `otherHold`, `otherEnd`: another change taking the database into
  maintenance (a minor upgrade: its checks, then its hold and action in one transaction), and
  ending it.

Every step that can fail can fail with or without its effect.
-/

namespace ZektorVerified.Processes.StorageMove

/-- Overwrite one entry of a map indexed by `Nat`. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun k => if k = i then v else f k

/-- Reading the entry just written gives the value written. -/
@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by
  simp [upd]

/-- Reading another entry after a write gives the old value. -/
theorem upd_other {α : Type} (f : Nat → α) {i k : Nat} (v : α) (h : k ≠ i) : upd f i v k = f k := by
  simp [upd, h]

/-- A storage class: the node's own disk, the pool's plain dataset, the pool's encrypted one. -/
inductive Cls
  | loc
  | plain
  | enc
  deriving DecidableEq, Repr

/-- What an action is: a move, or a recovery. Both are `InstanceStoragePoolMove` actions. -/
inductive Kind
  | move
  | recover
  deriving DecidableEq, Repr

/-- An action's status. -/
inductive ASt
  | running
  | success
  | failure
  deriving DecidableEq, Repr

/-- One action and its Hangfire job. -/
structure Act where
  kind : Kind
  st : ASt
  /-- Its progress is above 0: a run of its job got to S1. -/
  progressed : Bool
  /-- Its job is queued, not yet started. -/
  queued : Bool
  deriving DecidableEq, Repr

/-- The old instance's volume: bound to its claim, released (its claim deleted, kept by Retain),
or gone. -/
inductive Pv
  | bound
  | released
  | gone
  deriving DecidableEq, Repr

/-- The new instance: none, joining, or ready and streaming. -/
inductive NewSt
  | none
  | joining
  | ready
  deriving DecidableEq, Repr

/-- The database's status, as far as the move cares. -/
inductive St
  | active
  | maintenance
  deriving DecidableEq, Repr

/-- Where a job's run is: the next step it takes. -/
inductive Pc
  | s1 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s11 | finish | s13 | done
  | reconcile | rbScale | rbClass | rbPv | rbStatus
  deriving DecidableEq, Repr

/-- A job's run. -/
structure Body where
  pc : Pc
  /-- Its action. -/
  act : Nat
  /-- Rolling forward: a failure from here is stuck. -/
  fwd : Bool
  /-- A recovery: a rollback is its success. -/
  recov : Bool
  /-- The class it moves from (unknown for a recovery with neither a plan row nor a change on
  record). -/
  frm : Option Cls
  /-- The class it moves to. -/
  to : Cls
  /-- Which copy stays: the new instance (a move), or what is primary when a recovery rolls
  forward. -/
  keepNew : Bool
  deriving DecidableEq, Repr

/-- The two job locks: the move job's and the recovery job's. -/
inductive Slot
  | mv
  | rc
  deriving DecidableEq, Repr

/-- What can be changed about the code, for the theorems to compare. -/
structure Guards where
  /-- A rollback or a finish ends maintenance only if this move put the database in it. The
  code ends it whenever the status is maintenance. -/
  ownMaintenance : Bool
  deriving DecidableEq, Repr

/-- The code as it is. -/
def code : Guards := ⟨false⟩

/-- The code with a move ending only the maintenance it started. -/
def fixed : Guards := ⟨true⟩

/-- The cluster, and its class on record. -/
structure View where
  /-- The class on record. -/
  recCls : Cls
  /-- The cluster's storage class. -/
  spec : Cls
  oldCls : Cls
  oldPod : Bool
  oldPv : Pv
  /-- The old volume's reclaim policy is Retain. -/
  retain : Bool
  newSt : NewSt
  newCls : Cls
  /-- The new instance is the primary. -/
  primNew : Bool
  /-- The current primary is the target primary. -/
  settled : Bool
  /-- The latest plan row: from and to. -/
  row : Option (Cls × Cls)
  /-- The database was ever on record as encrypted. -/
  everEnc : Bool
  /-- S11's checks passed with the new instance as the primary, since the last finish. -/
  checked : Bool
  deriving DecidableEq, Repr

/-- The state. -/
structure State where
  status : St
  v : View
  /-- The node's encryption is ready: new pooled volumes are encrypted. -/
  nodeEnc : Bool
  acts : Nat → Act
  nActs : Nat
  /-- Move requests between their check and their create. -/
  pend : Nat
  mv : Option Body
  rc : Option Body
  /-- Another change checked and will take the database. -/
  otherPend : Bool
  /-- Another change holds the database in maintenance. -/
  other : Bool
  /-- This move put the database in maintenance. -/
  held : Bool
  /-- A finished move left the old volume released, for the admin to remove (the runbook's
  manual removal after seven days). -/
  leftover : Bool

/-- The class of the primary's volume. -/
def View.primCls (v : View) : Cls := if v.primNew then v.newCls else v.oldCls

/-- One instance, settled, on its class on record, its volume's policy Delete: what checks 5 and
6 ask of the cluster. -/
def View.clean (v : View) : Prop :=
  v.primNew = false ∧ v.settled = true ∧ v.oldPod = true ∧ v.oldPv = .bound ∧ v.retain = false ∧
    v.newSt = .none ∧ v.oldCls = v.recCls ∧ v.spec = v.recCls

/-- The class the latest plan row moves to; with no row, the plain pool (`ReconcileAsync`'s
fallback, `PoolClasses.UnrecordedMoveTarget`). -/
def View.rowTo (v : View) : Cls :=
  match v.row with
  | some p => p.2
  | none => .plain

/-- The class `ReconcileAsync` moves from: the plan row's, or, with none, the class on record if
it isn't the target. -/
def View.rowFrom (v : View) : Option Cls :=
  match v.row with
  | some p => some p.1
  | none => if v.recCls = .plain then none else some v.recCls

/-- S9: the copy that doesn't stay is removed, its claim deleted. -/
def View.removeOther (v : View) (keepNew : Bool) : View :=
  if keepNew then
    { v with
      oldPod := false
      oldPv := if v.oldPv = .bound then (if v.retain then .released else .gone) else v.oldPv }
  else { v with newSt := .none }

/-- The checks of S11: one copy, settled, the one that stays primary, on the class moved to. -/
def View.verified (v : View) (x : Body) : Prop :=
  v.settled = true ∧ v.primNew = x.keepNew ∧
    (x.keepNew = true → v.oldPod = false ∧ v.oldPv ≠ .bound ∧ v.newSt = .ready ∧ v.newCls = x.to) ∧
    (x.keepNew = false → v.newSt = .none ∧ v.oldPod = true ∧ v.oldPv = .bound ∧ v.oldCls = x.to)

/-- After a finish the copy that stayed is the cluster's one instance. -/
def View.settle (v : View) (keepNew : Bool) : View :=
  if keepNew then
    { v with oldCls := v.newCls, oldPod := true, oldPv := .bound, retain := false,
             newSt := .none, primNew := false, checked := false }
  else v

/-- The class the node gives new pooled volumes (`PoolClasses.ForNodeAsync`). -/
def State.target (s : State) : Cls := if s.nodeEnc then .enc else .plain

/-- The run in a slot. -/
def State.body (s : State) : Slot → Option Body
  | .mv => s.mv
  | .rc => s.rc

/-- Replace the run in a slot. -/
def State.setBody (s : State) (b : Slot) (o : Option Body) : State :=
  match b with
  | .mv => { s with mv := o }
  | .rc => { s with rc := o }

/-- No action is Running (`RunningMoveAsync` finds none). -/
def State.noneRunning (s : State) : Prop := ∀ k, k < s.nActs → (s.acts k).st ≠ .running

/-- The database's last move action failed. -/
def State.lastFailed (s : State) : Prop := 0 < s.nActs ∧ (s.acts (s.nActs - 1)).st = .failure

/-- The plan passes for action `j`: active, nothing else running, the cluster clean, somewhere to
go, and never from the encrypted dataset to plaintext (checks 1, 2, 5, 6). -/
def State.planOk (s : State) (j : Nat) : Prop :=
  s.status = .active ∧ s.other = false ∧ (∀ k, k < s.nActs → k ≠ j → (s.acts k).st ≠ .running) ∧
    s.v.clean ∧ s.v.recCls ≠ s.target ∧ ¬ (s.v.recCls = .enc ∧ s.target ≠ .enc)

/-- Set one action's status. -/
def State.setSt (s : State) (j : Nat) (a : ASt) : State :=
  { s with acts := upd s.acts j { s.acts j with st := a } }

/-- A run ends, its action with `a`. -/
def State.endRun (s : State) (b : Slot) (x : Body) (a : ASt) : State :=
  (s.setBody b none).setSt x.act a

/-- A run moves on to `p`. -/
def State.goto (s : State) (b : Slot) (x : Body) (p : Pc) : State :=
  s.setBody b (some { x with pc := p })

/-- A step of a run failed: rolling forward it is stuck, otherwise it reconciles. -/
def State.failed (s : State) (b : Slot) (x : Body) : State :=
  if x.fwd then s.endRun b x .failure else s.goto b x .reconcile

/-- Replace the cluster. -/
def State.setV (s : State) (w : View) : State := { s with v := w }

/-- Mark a run's action as having progress (S1's 10 %). -/
def State.progress (s : State) (j : Nat) : State :=
  { s with acts := upd s.acts j { s.acts j with progressed := true } }

/-- Take a queued job off the queue. -/
def State.dequeue (s : State) (j : Nat) : State :=
  { s with acts := upd s.acts j { s.acts j with queued := false } }

/-- Put an action's job back on the queue. -/
def State.requeue (s : State) (j : Nat) : State :=
  { s with acts := upd s.acts j { s.acts j with queued := true } }

/-- A new action, Running, its job queued. -/
def State.newAct (s : State) (k : Kind) : State :=
  { s with acts := upd s.acts s.nActs ⟨k, .running, false, true⟩, nActs := s.nActs + 1 }

/-- The status a finish or a rollback leaves: Active over maintenance, with `ownMaintenance`
only over the maintenance this move started. -/
def endStatus (G : Guards) (s : State) : St :=
  if s.status = .maintenance ∧ (G.ownMaintenance = true → s.held = true) then .active else s.status

/-- The status a finish or a rollback leaves, and its hold let go. -/
def State.release (s : State) (G : Guards) : State :=
  { s with status := endStatus G s, held := if endStatus G s = .active then false else s.held }

/-- The initial state: one database on `c`, active, settled, no move ever run. -/
def init (c : Cls) (enc : Bool) : State where
  status := .active
  v := { recCls := c, spec := c, oldCls := c, oldPod := true, oldPv := .bound, retain := false,
         newSt := .none, newCls := c, primNew := false, settled := true, row := none,
         everEnc := c == .enc, checked := false }
  nodeEnc := enc
  acts := fun _ => ⟨.move, .success, false, false⟩
  nActs := 0
  pend := 0
  mv := none
  rc := none
  otherPend := false
  other := false
  held := false
  leftover := false

/-- One step of the system. -/
inductive Step (G : Guards) : State → State → Prop
  /- Requests and jobs. -/
  | reqCheck {s : State} : s.noneRunning → Step G s { s with pend := s.pend + 1 }
  | reqCreate {s : State} : 0 < s.pend → Step G s { s.newAct .move with pend := s.pend - 1 }
  | recRequest {s : State} : s.lastFailed → s.status = .maintenance → s.noneRunning →
      Step G s (s.newAct .recover)
  | stale {s : State} (j : Nat) : j < s.nActs → (s.acts j).st = .running →
      (∀ b x, s.body b = some x → x.act ≠ j) → Step G s (s.setSt j .failure)
  | jobDrop {s : State} (j : Nat) : (s.acts j).st ≠ .running → Step G s (s.dequeue j)
  | mvResume {s : State} (j : Nat) : s.mv = none → j < s.nActs → (s.acts j).kind = .move →
      (s.acts j).queued = true → (s.acts j).st = .running → (s.acts j).progressed = true →
      Step G s { s.dequeue j with mv := some ⟨.reconcile, j, false, false, none, .plain, false⟩ }
  | mvPlan {s : State} (j : Nat) : s.mv = none → j < s.nActs → (s.acts j).kind = .move →
      (s.acts j).queued = true → (s.acts j).st = .running → (s.acts j).progressed = false →
      s.planOk j →
      Step G s { s.dequeue j with
        mv := some ⟨.s1, j, false, false, some s.v.recCls, s.target, true⟩
        v := { s.v with row := some (s.v.recCls, s.target) } }
  | mvRefuse {s : State} (j : Nat) : s.mv = none → (s.acts j).kind = .move →
      (s.acts j).queued = true → (s.acts j).st = .running → (s.acts j).progressed = false →
      Step G s ((s.dequeue j).setSt j .failure)
  | rcIdle {s : State} (j : Nat) : s.rc = none → (s.acts j).kind = .recover →
      (s.acts j).queued = true → (s.acts j).st = .running → s.status ≠ .maintenance →
      Step G s ((s.dequeue j).setSt j .success)
  | rcStart {s : State} (j : Nat) : s.rc = none → j < s.nActs → (s.acts j).kind = .recover →
      (s.acts j).queued = true → (s.acts j).st = .running → s.status = .maintenance →
      Step G s { s.dequeue j with rc := some ⟨.reconcile, j, false, true, none, .plain, false⟩ }
  | cut {s : State} (b : Slot) (x : Body) : s.body b = some x →
      Step G s ((s.setBody b none).requeue x.act)
  /- A restart between S1's progress and its hold: resumed, the run reconciles. -/
  | s1cut {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s1 →
      Step G s (((s.progress x.act).setBody b none).requeue x.act)
  /- S1: into maintenance from Active only, then nothing else may be running on it. -/
  | s1ok {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s1 →
      s.status = .active → s.other = false →
      Step G s { (s.progress x.act).goto b x .s3 with status := .maintenance, held := true }
  | s1busy {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s1 →
      s.status = .active → s.other = true →
      Step G s { (s.progress x.act).goto b x .reconcile with status := .maintenance, held := true }
  | s1refused {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s1 →
      s.status ≠ .active → Step G s ((s.progress x.act).goto b x .reconcile)
  /- S3: the old volume to Retain. -/
  | s3 {s : State} (b : Slot) (x : Body) (ok applied : Bool) : s.body b = some x → x.pc = .s3 →
      Step G s (let t := s.setV { s.v with retain := s.v.retain || ok || applied }
        if ok then t.goto b x .s4 else t.failed b x)
  /- S4: the cluster's class to the new one. -/
  | s4 {s : State} (b : Slot) (x : Body) (ok applied : Bool) : s.body b = some x → x.pc = .s4 →
      Step G s (let t := s.setV { s.v with spec := if ok || applied then x.to else s.v.spec }
        if ok then t.goto b x .s5 else t.failed b x)
  /- S5: the replica joins on the cluster's class; into the encrypted dataset, ZFS says so. -/
  | s5ok {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s5 →
      (x.to = .enc → s.v.spec = .enc) →
      Step G s ((s.setV { s.v with newSt := .ready, newCls := s.v.spec }).goto b x .s6)
  | s5fail {s : State} (b : Slot) (x : Body) (n : NewSt) : s.body b = some x → x.pc = .s5 →
      Step G s ((s.setV { s.v with newSt := n, newCls := s.v.spec }).failed b x)
  /- S6: the archive flushed; the status still maintenance. -/
  | s6ok {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s6 →
      s.status = .maintenance → Step G s (s.goto b x .s7)
  | s6fail {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s6 →
      Step G s (s.failed b x)
  /- S7: catch-up and the switchover. A failure may leave it done, not done, or unsettled. -/
  | s7ok {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s7 →
      s.v.newSt = .ready →
      Step G s ((s.setV { s.v with primNew := true, settled := true }).goto b x .s8)
  | s7fail {s : State} (b : Slot) (x : Body) (pn sd : Bool) : s.body b = some x → x.pc = .s7 →
      (pn = true → s.v.newSt = .ready) → (pn = false → s.v.oldPod = true ∧ s.v.oldPv = .bound) →
      Step G s ((s.setV { s.v with primNew := pn, settled := sd }).failed b x)
  /- S8: the class on record. -/
  | s8 {s : State} (b : Slot) (x : Body) (ok applied : Bool) : s.body b = some x → x.pc = .s8 →
      Step G s (let t := if ok || applied then
          s.setV { s.v with recCls := x.to, everEnc := s.v.everEnc || x.to == .enc } else s
        if ok then t.goto b x .s9 else t.failed b x)
  /- S9: the copy that doesn't stay goes, by the operator or by hand, never the primary. -/
  | s9ok {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s9 →
      s.v.primNew = x.keepNew → Step G s ((s.setV (s.v.removeOther x.keepNew)).goto b x .s11)
  /- S9 after the old instance became the primary again: of the two, the operator removes the
  new one; the old one is the primary, so it isn't removed by hand, and S9 throws. -/
  | s9dropNew {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s9 →
      x.keepNew = true → s.v.primNew = false →
      Step G s ((s.setV { s.v with newSt := .none }).failed b x)
  | s9fail {s : State} (b : Slot) (x : Body) (applied : Bool) : s.body b = some x → x.pc = .s9 →
      Step G s ((if applied && s.v.primNew == x.keepNew then s.setV (s.v.removeOther x.keepNew)
        else s).failed b x)
  /- S11: the checks; any failing is stuck. -/
  | s11ok {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s11 →
      s.v.verified x →
      Step G s ((s.setV { s.v with checked := s.v.checked || x.keepNew }).goto b x .finish)
  | s11stuck {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .s11 →
      Step G s (s.endRun b x .failure)
  /- S12, S13: Active; into the encrypted dataset off the plain pool, the old dataset discarded
  while released; then the action is finished. -/
  | finish {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .finish →
      Step G s ((s.release G).goto b x .s13)
  | s13 {s : State} (b : Slot) (x : Body) (ok : Bool) : s.body b = some x → x.pc = .s13 →
      Step G s ((if ok = true ∧ x.to = .enc ∧ x.frm = some .plain ∧ s.v.oldPv = .released then
          s.setV { s.v with oldPv := .gone } else s).goto b x .done)
  | done {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .done →
      Step G s ({ s.setV (s.v.settle x.keepNew) with
        leftover := s.leftover || (x.keepNew && decide (s.v.oldPv = Pv.released)) }.endRun b x .success)
  /- Reconcile: stuck, forward or back, from the live cluster and the latest plan row. -/
  | recStuck {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .reconcile →
      Step G s (s.endRun b x .failure)
  | recForward {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .reconcile →
      s.v.settled = true → s.v.primCls = s.v.rowTo →
      Step G s (s.setBody b (some { x with
        pc := if s.v.recCls = s.v.rowTo then .s9 else .s8
        fwd := true, frm := s.v.rowFrom, to := s.v.rowTo, keepNew := s.v.primNew }))
  | recBack {s : State} (b : Slot) (x : Body) (c : Cls) : s.body b = some x →
      x.pc = .reconcile → s.v.settled = true → s.v.rowFrom = some c → c ≠ s.v.rowTo →
      s.v.recCls = c → s.v.primCls = c →
      Step G s (s.setBody b (some { x with
        pc := .rbScale, frm := some c, to := s.v.rowTo, keepNew := false }))
  /- The rollback. -/
  | rbScaleOk {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .rbScale →
      s.v.primNew = false → s.v.settled = true →
      Step G s ((s.setV { s.v with newSt := .none }).goto b x .rbClass)
  | rbScaleFail {s : State} (b : Slot) (x : Body) (applied : Bool) : s.body b = some x →
      x.pc = .rbScale →
      Step G s ((if applied && !s.v.primNew then s.setV { s.v with newSt := .none } else s).endRun
        b x .failure)
  | rbClass {s : State} (b : Slot) (x : Body) (ok : Bool) : s.body b = some x → x.pc = .rbClass →
      Step G s ((s.setV { s.v with spec := if ok then x.frm.getD s.v.spec else s.v.spec }).goto
        b x .rbPv)
  | rbPv {s : State} (b : Slot) (x : Body) (ok : Bool) : s.body b = some x → x.pc = .rbPv →
      Step G s ((s.setV { s.v with retain := if ok then false else s.v.retain }).goto b x .rbStatus)
  | rbStatus {s : State} (b : Slot) (x : Body) : s.body b = some x → x.pc = .rbStatus →
      Step G s ((s.release G).endRun b x (if x.recov then .success else .failure))
  /- What happens around it. -/
  | failover {s : State} : s.v.newSt = .ready → s.v.oldPod = true → s.v.oldPv = .bound →
      Step G s (s.setV { s.v with primNew := !s.v.primNew, settled := true })
  | encFlip {s : State} : Step G s { s with nodeEnc := !s.nodeEnc }
  | manualRemove {s : State} : s.leftover = true → Step G s { s with leftover := false }
  | otherCheck {s : State} : s.status = .active → s.other = false → s.otherPend = false →
      s.noneRunning → Step G s { s with otherPend := true }
  | otherHold {s : State} : s.otherPend = true →
      Step G s { s with
        otherPend := false
        other := s.other || decide (s.status = .active)
        status := .maintenance }
  | otherEnd {s : State} : s.other = true →
      Step G s { s with other := false, status := .active }

/-- The states reachable from a database on `c`, its node's encryption ready or not. -/
inductive Reachable (G : Guards) (c : Cls) (enc : Bool) : State → Prop
  | init : Reachable G c enc (init c enc)
  | step {s t : State} : Reachable G c enc s → Step G s t → Reachable G c enc t

/-! ## The rules -/

/-- At most one run acts on the database: a move's and a recovery's never at once (each kind
runs one at a time under its Hangfire lock). -/
def OneMove (s : State) : Prop := s.mv = none ∨ s.rc = none

/-- The primary always has its data: the new instance, ready, or the old one, running on its
bound volume. -/
def PrimaryAlive (v : View) : Prop :=
  (v.primNew = true → v.newSt = .ready) ∧ (v.primNew = false → v.oldPod = true ∧ v.oldPv = .bound)

/-- The old volume is given up only once the new instance is the primary, and deleted only once
S11's checks have passed with the new instance as the settled primary. -/
def OldKeptUntilVerified (v : View) : Prop :=
  (v.oldPv ≠ .bound → v.primNew = true ∧ v.newSt = .ready) ∧ (v.oldPv = .gone → v.checked = true) ∧
    (v.checked = true → v.primNew = true ∧ v.settled = true ∧ v.newSt = .ready ∧ v.oldPod = false)

/-- Once on record as encrypted, a database stays so: its record and its cluster's class are the
encrypted dataset, and any new instance is made there. -/
def EncKept (v : View) : Prop :=
  v.everEnc = true → v.recCls = .enc ∧ v.spec = .enc ∧ (v.newSt ≠ .none → v.newCls = .enc)

/-- The database as a rollback leaves it: one instance, the old one, settled, on the class on
record, which is the one the move came from. -/
def OnOld (v : View) (x : Body) : Prop :=
  v.primNew = false ∧ v.settled = true ∧ v.newSt = .none ∧ v.oldPod = true ∧ v.oldPv = .bound ∧
    v.recCls = v.oldCls ∧ x.frm = some v.oldCls ∧ v.oldCls ≠ x.to

/-- A rollback, from its scale-down on, has the database on its old storage. -/
def FailedLeavesOld (s : State) : Prop :=
  ∀ b x, s.body b = some x → (x.pc = .rbClass ∨ x.pc = .rbPv ∨ x.pc = .rbStatus) → OnOld s.v x

/-- A move that finishes has one instance, the primary, on the class moved to, which is the class
on record. -/
def RecordMatches (s : State) : Prop :=
  ∀ b x, s.body b = some x → (x.pc = .finish ∨ x.pc = .s13 ∨ x.pc = .done) →
    s.v.verified x ∧ s.v.recCls = x.to

/-- Maintenance another change holds stays until that change ends it. -/
def MaintenanceHeld (s : State) : Prop := s.other = true → s.status = .maintenance


/-! ## Where the code breaks a rule -/

/-- No action is Running in a state with none. -/
theorem noneRunning_of_zero {s : State} (h : s.nActs = 0) : s.noneRunning := by
  intro k hk; omega

/-- **A move's rollback can end another change's maintenance (the code; timing only).** A minor
upgrade checks that nothing runs on the database; an admin's move is requested and its job plans;
the upgrade then takes the database into maintenance, with its action. S1 finds the status no
longer Active and throws; the reconcile sees the cluster untouched and rolls back, and the rollback
writes Active over the upgrade's maintenance. Eleven steps. In the code the upgrade's check and its
hold are a few database reads apart, and the move's request, its job's start and its plan (an SSH
probe) would all have to fit between them: the model lets the upgrade wait, the code doesn't. -/
theorem maintenanceHeld_breaks_atStart :
    ∃ s, Reachable code .loc false s ∧ ¬ MaintenanceHeld s := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step .init
    (Step.otherCheck rfl rfl rfl (noneRunning_of_zero rfl)))
    (Step.reqCheck (noneRunning_of_zero rfl)))
    (Step.reqCreate (by decide)))
    (Step.mvPlan 0 rfl (by decide) rfl rfl rfl rfl ?plan))
    (Step.otherHold rfl))
    (Step.s1refused .mv _ rfl rfl (by decide)))
    (Step.recBack .mv _ .loc rfl rfl rfl rfl (by decide) rfl rfl))
    (Step.rbScaleOk .mv _ rfl rfl rfl rfl))
    (Step.rbClass .mv _ true rfl rfl))
    (Step.rbPv .mv _ true rfl rfl))
    (Step.rbStatus .mv _ rfl rfl), ?_⟩
  · refine ⟨rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide⟩
    intro k hk hne; simp [State.newAct, init] at hk; omega
  · simp only [MaintenanceHeld]; decide

/-- **An admin's recovery ends another change's maintenance (the code; an admin mistake).** A
move is refused at its plan, so its action failed; later a minor upgrade takes the database into
maintenance. The admin page offers Recover for any database under maintenance, and the request is
accepted: the last move failed, the status is maintenance, no move runs, the server isn't being
rescaled. The recovery finds the cluster on the class on record, rolls back, which scales the
cluster to one instance and writes its storage class while the upgrade works on it, and writes
Active over the upgrade's maintenance. Twelve steps. -/
theorem maintenanceHeld_breaks_byRecovery :
    ∃ s, Reachable code .loc false s ∧ ¬ MaintenanceHeld s := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
    (.step .init
    (Step.reqCheck (noneRunning_of_zero rfl)))
    (Step.reqCreate (by decide)))
    (Step.mvRefuse 0 rfl rfl rfl rfl rfl))
    (Step.otherCheck rfl rfl rfl ?none))
    (Step.otherHold rfl))
    (Step.recRequest ⟨by decide, rfl⟩ rfl ?none2))
    (Step.rcStart 1 rfl (by decide) rfl rfl rfl rfl))
    (Step.recBack .rc _ .loc rfl rfl rfl (by decide) (by decide) rfl rfl))
    (Step.rbScaleOk .rc _ rfl rfl rfl rfl))
    (Step.rbClass .rc _ true rfl rfl))
    (Step.rbPv .rc _ true rfl rfl))
    (Step.rbStatus .rc _ rfl rfl), ?_⟩
  · intro k hk; simp [State.setSt, State.dequeue, State.newAct, init] at hk; subst hk; decide
  · intro k hk; simp [State.setSt, State.dequeue, State.newAct, init] at hk; subst hk; decide
  · simp only [MaintenanceHeld]; decide

/-- **A move that fails after its switchover stays on the new storage (by design).** The switchover
is done, S8 fails, the reconcile rolls forward, and S8 fails again: the action fails, the database
stays under maintenance on the pool, and the record still says the node's disk. It is stuck, not
rolled back: the admin fixes what the push names and recovers, which rolls forward. Twelve
steps. -/
theorem failedAfterSwitchover_staysOnNew :
    ∃ s, Reachable code .loc false s ∧ s.mv = none ∧ s.rc = none ∧ s.status = .maintenance ∧
      s.v.primCls = .plain ∧ s.v.recCls = .loc := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
    (.step .init
    (Step.reqCheck (noneRunning_of_zero rfl)))
    (Step.reqCreate (by decide)))
    (Step.mvPlan 0 rfl (by decide) rfl rfl rfl rfl ?plan))
    (Step.s1ok .mv _ rfl rfl rfl rfl))
    (Step.s3 .mv _ true false rfl rfl))
    (Step.s4 .mv _ true false rfl rfl))
    (Step.s5ok .mv _ rfl rfl (by decide)))
    (Step.s6ok .mv _ rfl rfl rfl))
    (Step.s7ok .mv _ rfl rfl rfl))
    (Step.s8 .mv _ false false rfl rfl))
    (Step.recForward .mv _ rfl rfl rfl rfl))
    (Step.s8 .mv _ false false rfl rfl), ?_⟩
  · refine ⟨rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide⟩
    intro k hk hne; simp [State.newAct, init] at hk; omega
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A failover back to the old instance before S9 can leave the only copy on plaintext, on
record as encrypted (the code; timing only).** A move from the plain dataset into the encrypted
one: after the switchover and S8 (the record says encrypted), CNPG promotes the old instance
again. S9 sets one instance; the operator removes the new, encrypted one, which isn't the primary,
and S9 throws because the old one is. The reconcile can neither roll forward (the primary is on
the plain dataset) nor back (the record says encrypted): stuck, and a recovery is stuck the same
way. Thirteen steps. -/
theorem stuckOnPlain_recordedEnc :
    ∃ s, Reachable code .plain true s ∧ s.mv = none ∧ s.rc = none ∧ s.status = .maintenance ∧
      s.v.recCls = .enc ∧ s.v.primCls = .plain ∧ s.v.newSt = .none := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
    (.step (.step .init
    (Step.reqCheck (noneRunning_of_zero rfl)))
    (Step.reqCreate (by decide)))
    (Step.mvPlan 0 rfl (by decide) rfl rfl rfl rfl ?plan))
    (Step.s1ok .mv _ rfl rfl rfl rfl))
    (Step.s3 .mv _ true false rfl rfl))
    (Step.s4 .mv _ true false rfl rfl))
    (Step.s5ok .mv _ rfl rfl (by decide)))
    (Step.s6ok .mv _ rfl rfl rfl))
    (Step.s7ok .mv _ rfl rfl rfl))
    (Step.s8 .mv _ true false rfl rfl))
    (Step.failover rfl rfl rfl))
    (Step.s9dropNew .mv _ rfl rfl rfl rfl))
    (Step.recStuck .mv _ rfl rfl), ?_⟩
  · refine ⟨rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide⟩
    intro k hk hne; simp [State.newAct, init] at hk; omega
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ## Helpers: what each change keeps -/

/-- Replacing a run is a record update of its slot. -/
theorem setBody_eq (s : State) (b : Slot) (o : Option Body) :
    s.setBody b o = { s with mv := if b = .mv then o else s.mv, rc := if b = .rc then o else s.rc } := by
  cases b <;> rfl

/-- The run in a slot after one slot is set. -/
theorem body_setBody (s : State) (b b' : Slot) (o : Option Body) :
    (s.setBody b o).body b' = if b' = b then o else s.body b' := by
  cases b <;> cases b' <;> rfl

/-- A choice between states, read field by field. -/
theorem ite_proj {β : Type} (f : State → β) (c : Prop) [Decidable c] (a b : State) :
    f (if c then a else b) = if c then f a else f b := apply_ite f c a b

/-- A failed step keeps the status. -/
@[simp] theorem failed_status (s : State) (b : Slot) (x : Body) : (s.failed b x).status = s.status := by
  unfold State.failed; split <;> cases b <;> rfl
/-- A failed step keeps the cluster. -/
@[simp] theorem failed_v (s : State) (b : Slot) (x : Body) : (s.failed b x).v = s.v := by
  unfold State.failed; split <;> cases b <;> rfl
/-- A failed step keeps another change's hold. -/
@[simp] theorem failed_other (s : State) (b : Slot) (x : Body) : (s.failed b x).other = s.other := by
  unfold State.failed; split <;> cases b <;> rfl
/-- A failed step keeps this move's hold. -/
@[simp] theorem failed_held (s : State) (b : Slot) (x : Body) : (s.failed b x).held = s.held := by
  unfold State.failed; split <;> cases b <;> rfl
/-- A failed step keeps the number of actions. -/
@[simp] theorem failed_nActs (s : State) (b : Slot) (x : Body) : (s.failed b x).nActs = s.nActs := by
  unfold State.failed; split <;> cases b <;> rfl

/-- The simp set for reading a step's state. -/
macro "sm_simp" : tactic => `(tactic| simp [setBody_eq, State.goto, State.endRun,
  State.setSt, State.progress, State.dequeue, State.requeue, State.newAct, State.setV,
  State.release, ite_proj State.status, ite_proj State.other, ite_proj State.held,
  ite_proj State.v, ite_proj State.nActs])

/-! ## Maintenance another change holds, with the fix -/

/-- Who holds maintenance: another change, or this move, never both, and always one of them. -/
def HeldInv (s : State) : Prop :=
  (s.other = true → s.status = .maintenance ∧ s.held = false) ∧
    (s.held = true → s.status = .maintenance) ∧ (s.status = .maintenance → s.held = true ∨ s.other = true)

/-- Who holds maintenance depends on the status and the two holds only. -/
theorem HeldInv.congr {s t : State} (h : (t.status, t.other, t.held) = (s.status, s.other, s.held))
    (hs : HeldInv s) : HeldInv t := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold HeldInv; rw [h1, h2, h3]; exact hs

/-- With a finish or rollback ending only its own maintenance, who holds it stays straight. -/
theorem HeldInv.release {s : State} (h : HeldInv s) : HeldInv (s.release fixed) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold HeldInv State.release endStatus fixed
  cases hs : s.status <;> cases ho : s.other <;> cases hh : s.held <;> simp_all

/-- Each step keeps who holds maintenance straight, with the fix. -/
theorem HeldInv.step {s t : State} (h : HeldInv s) (hst : Step fixed s t) : HeldInv t := by
  cases hst with
  | finish b x _ _ => exact HeldInv.congr (by sm_simp) h.release
  | rbStatus b x _ _ => exact HeldInv.congr (by sm_simp) h.release
  | s1ok b x _ _ hs ho =>
    obtain ⟨h1, h2, h3⟩ := h
    unfold HeldInv; sm_simp; exact ho
  | s1busy b x _ _ hs ho =>
    obtain ⟨h1, _, _⟩ := h
    have := (h1 ho).1; rw [hs] at this; cases this
  | otherHold _ =>
    obtain ⟨h1, h2, h3⟩ := h
    unfold HeldInv; cases hs : s.status <;> cases ho : s.other <;> cases hh : s.held <;> simp_all
  | otherEnd ho =>
    obtain ⟨h1, h2, h3⟩ := h
    unfold HeldInv; simp [(h1 ho).2]
  | _ => exact HeldInv.congr (by sm_simp) h

/-- **Maintenance another change holds stays (with the fix).** If a finish or a rollback ends only
the maintenance its own move started, another change's maintenance is never ended by a move:
`MaintenanceHeld` holds in every reachable state. -/
theorem maintenanceHeld_fixed {c : Cls} {e : Bool} {s : State} (h : Reachable fixed c e s) :
    MaintenanceHeld s := by
  have : HeldInv s := by
    induction h with
    | init => simp [HeldInv, init]
    | step _ hst ih => exact ih.step hst
  exact fun ho => (this.1 ho).1


/-! ## One move at a time -/

/-- An action that counts: Running, and a recovery's, or one with progress, or the move run's. -/
def Hot (s : State) (j : Nat) : Prop :=
  j < s.nActs ∧ (s.acts j).st = .running ∧
    ((s.acts j).kind = .recover ∨ (s.acts j).progressed = true ∨ s.mv.map Body.act = some j)

/-- The actions' invariant: each run's action is Running and of its kind, and at most one action
counts. -/
structure ActInv (s : State) : Prop where
  mvAct : ∀ j, s.mv.map Body.act = some j → j < s.nActs ∧ (s.acts j).kind = .move ∧
    (s.acts j).st = .running
  rcAct : ∀ j, s.rc.map Body.act = some j → j < s.nActs ∧ (s.acts j).kind = .recover ∧
    (s.acts j).st = .running
  hot : ∀ j k, Hot s j → Hot s k → j = k

/-- What of an action the actions' invariant reads. -/
def Act.key (a : Act) : Kind × ASt × Bool := (a.kind, a.st, a.progressed)

/-- What the actions' invariant reads. -/
def State.ab (s : State) :=
  (fun j => (s.acts j).key, s.nActs, s.mv.map Body.act, s.rc.map Body.act)

/-- The actions' invariant reads only the actions and the runs' actions. -/
theorem ActInv.congr {s t : State} (h : t.ab = s.ab) (hs : ActInv s) : ActInv t := by
  simp only [State.ab, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hk : ∀ j, (t.acts j).kind = (s.acts j).kind ∧ (t.acts j).st = (s.acts j).st ∧
      (t.acts j).progressed = (s.acts j).progressed := by
    intro j; have := congrFun h1 j; simp only [Act.key, Prod.mk.injEq] at this; exact this
  have hh : ∀ j, Hot t j ↔ Hot s j := by
    intro j; simp only [Hot, h2, h3, (hk j).1, (hk j).2.1, (hk j).2.2]
  exact ⟨fun j hj => by rw [h2, (hk j).1, (hk j).2.1]; exact hs.mvAct j (h3 ▸ hj),
    fun j hj => by rw [h2, (hk j).1, (hk j).2.1]; exact hs.rcAct j (h4 ▸ hj),
    fun j k hj hk' => hs.hot j k ((hh j).1 hj) ((hh k).1 hk')⟩

/-- Taking a job off the queue changes nothing the actions' invariant reads. -/
@[simp] theorem ab_dequeue (s : State) (i : Nat) : (s.dequeue i).ab = s.ab := by
  simp only [State.ab, State.dequeue, Prod.mk.injEq, and_true]
  funext j; by_cases h : j = i <;> simp [upd, h, Act.key]

/-- Queuing a job again changes nothing the actions' invariant reads. -/
@[simp] theorem ab_requeue (s : State) (i : Nat) : (s.requeue i).ab = s.ab := by
  simp only [State.ab, State.requeue, Prod.mk.injEq, and_true]
  funext j; by_cases h : j = i <;> simp [upd, h, Act.key]

/-- Moving a run on changes nothing the actions' invariant reads. -/
theorem ab_goto (s : State) {b : Slot} {x : Body} (hb : s.body b = some x) (p : Pc) :
    (s.goto b x p).ab = s.ab := by
  cases b <;> simp [State.body] at hb <;> simp [State.ab, State.goto, setBody_eq, hb]

/-- Replacing a run by one with the same action changes nothing the actions' invariant reads. -/
theorem ab_setBody (s : State) {b : Slot} {x y : Body} (hb : s.body b = some x) (h : y.act = x.act) :
    (s.setBody b (some y)).ab = s.ab := by
  cases b <;> simp [State.body] at hb <;> simp [State.ab, setBody_eq, hb, h]

/-- A run's action counts. -/
theorem ActInv.hot_of_body {s : State} (h : ActInv s) {b : Slot} {x : Body} (hb : s.body b = some x) :
    Hot s x.act := by
  cases b
  · have := h.mvAct x.act (by simp [State.body] at hb; simp [hb])
    exact ⟨this.1, this.2.2, .inr (.inr (by simp [State.body] at hb; simp [hb]))⟩
  · have := h.rcAct x.act (by simp [State.body] at hb; simp [hb])
    exact ⟨this.1, this.2.2, .inl this.2.1⟩

/-- At most one run acts on the database. -/
theorem ActInv.one {s : State} (h : ActInv s) : OneMove s := by
  unfold OneMove
  cases hm : s.mv with
  | none => exact .inl rfl
  | some x =>
    cases hr : s.rc with
    | none => exact .inr rfl
    | some y =>
      have hx := h.hot_of_body (b := .mv) (x := x) (by simp [State.body, hm])
      have hy := h.hot_of_body (b := .rc) (x := y) (by simp [State.body, hr])
      have he := h.hot x.act y.act hx hy
      have h1 := (h.mvAct x.act (by simp [hm])).2.1
      have h2 := (h.rcAct y.act (by simp [hr])).2.1
      rw [he, h2] at h1; cases h1

/-- With one run in slot `b`, it is the only run. -/
theorem only_run {s : State} (h : OneMove s) {b : Slot} {x : Body} (hb : s.body b = some x) :
    ∀ b' y, s.body b' = some y → b' = b ∧ y = x := by
  intro b' y hy
  cases b <;> cases b' <;> simp_all [OneMove, State.body]

/-- Fewer counting actions keep at most one. -/
theorem hot_sub {s t : State} (h : ∀ k, Hot t k → Hot s k) (hs : ∀ j k, Hot s j → Hot s k → j = k) :
    ∀ j k, Hot t j → Hot t k → j = k :=
  fun j k hj hk => hs j k (h j hj) (h k hk)

/-- Only one action counting, possibly a new one. -/
theorem hot_one {s t : State} (j0 : Nat) (h : ∀ k, Hot t k → Hot s k ∨ k = j0)
    (hs : ∀ k, Hot s k → k = j0) : ∀ j k, Hot t j → Hot t k → j = k := by
  intro j k hj hk
  have a := (h j hj).elim (hs j) id
  have b := (h k hk).elim (hs k) id
  omega

/-- A run ending, its action no longer Running, keeps the actions' invariant. -/
theorem ActInv.endRun {s : State} (h : ActInv s) {b : Slot} {x : Body} (hb : s.body b = some x)
    {a : ASt} (ha : a ≠ .running) : ActInv (s.endRun b x a) := by
  have hone := h.one
  refine ⟨?_, ?_, hot_sub ?_ h.hot⟩
  · intro j hj
    cases b <;> simp [State.endRun, State.setSt, setBody_eq, State.body] at hj hb ⊢
    · obtain ⟨y, hy, rfl⟩ := hj
      have := h.mvAct y.act (by simp [hy])
      have hne : y.act ≠ x.act := by
        intro he
        have hr := h.rcAct x.act (by simp [hb]); rw [← he, this.2.1] at hr; cases hr.2.1
      simp [upd, hne, this]
  · intro j hj
    cases b <;> simp [State.endRun, State.setSt, setBody_eq, State.body] at hj hb ⊢
    · have := h.rcAct j (by simpa using hj)
      have hne : j ≠ x.act := by
        intro he; subst he
        have hr := h.mvAct x.act (by simp [hb]); rw [this.2.1] at hr; cases hr.2.1
      simp [upd, hne, this]
  · intro k hk
    obtain ⟨h1, h2, h3⟩ := hk
    simp [State.endRun, State.setSt, setBody_eq] at h1 h2 h3
    by_cases hkx : k = x.act
    · subst hkx; simp [upd] at h2; exact absurd h2 ha
    · simp [upd, hkx] at h2 h3
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h3 | h3 | h3
      · exact .inl h3
      · exact .inr (.inl h3)
      · cases b <;> simp at h3
        obtain ⟨y, hy, hk⟩ := h3
        exact .inr (.inr (by simp [hy, hk]))


/-- Taking a job off the queue keeps the move run. -/
@[simp] theorem dequeue_mv (s : State) (i : Nat) : (s.dequeue i).mv = s.mv := rfl
/-- Taking a job off the queue keeps the recovery run. -/
@[simp] theorem dequeue_rc (s : State) (i : Nat) : (s.dequeue i).rc = s.rc := rfl
/-- Taking a job off the queue keeps the number of actions. -/
@[simp] theorem dequeue_nActs (s : State) (i : Nat) : (s.dequeue i).nActs = s.nActs := rfl
/-- Taking a job off the queue keeps an action's kind. -/
@[simp] theorem dequeue_kind (s : State) (i j : Nat) : ((s.dequeue i).acts j).kind = (s.acts j).kind := by
  by_cases h : j = i <;> simp [State.dequeue, upd, h]
/-- Taking a job off the queue keeps an action's status. -/
@[simp] theorem dequeue_st (s : State) (i j : Nat) : ((s.dequeue i).acts j).st = (s.acts j).st := by
  by_cases h : j = i <;> simp [State.dequeue, upd, h]
/-- Taking a job off the queue keeps an action's progress. -/
@[simp] theorem dequeue_progressed (s : State) (i j : Nat) :
    ((s.dequeue i).acts j).progressed = (s.acts j).progressed := by
  by_cases h : j = i <;> simp [State.dequeue, upd, h]
/-- Progress keeps an action's kind. -/
@[simp] theorem progress_kind (s : State) (i j : Nat) : ((s.progress i).acts j).kind = (s.acts j).kind := by
  by_cases h : j = i <;> simp [State.progress, upd, h]
/-- Progress keeps an action's status. -/
@[simp] theorem progress_st (s : State) (i j : Nat) : ((s.progress i).acts j).st = (s.acts j).st := by
  by_cases h : j = i <;> simp [State.progress, upd, h]

/-- Replacing the cluster keeps the runs. -/
@[simp] theorem body_setV (s : State) (w : View) (b : Slot) : (s.setV w).body b = s.body b := by
  cases b <;> rfl
/-- Ending maintenance keeps the runs. -/
@[simp] theorem body_release (s : State) (G : Guards) (b : Slot) : (s.release G).body b = s.body b := by
  cases b <;> rfl
/-- Progress keeps the runs. -/
@[simp] theorem body_progress (s : State) (i : Nat) (b : Slot) : (s.progress i).body b = s.body b := by
  cases b <;> rfl

/-- Replacing the cluster keeps the actions' invariant. -/
theorem ActInv.setV {s : State} (h : ActInv s) (w : View) : ActInv (s.setV w) :=
  ActInv.congr (s := s) rfl h
/-- Ending maintenance keeps the actions' invariant. -/
theorem ActInv.release {s : State} (h : ActInv s) (G : Guards) : ActInv (s.release G) :=
  ActInv.congr (s := s) rfl h
/-- Moving a run on keeps the actions' invariant. -/
theorem ActInv.goto {s : State} (h : ActInv s) {b : Slot} {x : Body} (hb : s.body b = some x)
    (p : Pc) : ActInv (s.goto b x p) :=
  ActInv.congr (ab_goto s hb p) h

/-- A run's action getting progress keeps the actions' invariant. -/
theorem ActInv.progress {s : State} (h : ActInv s) {b : Slot} {x : Body} (hb : s.body b = some x) :
    ActInv (s.progress x.act) := by
  have hx := h.hot_of_body hb
  refine ⟨fun j hj => ?_, fun j hj => ?_, hot_sub (fun k hk => ?_) h.hot⟩
  · have := h.mvAct j hj; exact ⟨this.1, by simpa using this.2⟩
  · have := h.rcAct j hj; exact ⟨this.1, by simpa using this.2⟩
  · by_cases hkx : k = x.act
    · subst hkx; exact hx
    · obtain ⟨a1, a2, a3⟩ := hk
      simp [State.progress, upd, hkx] at a1 a2 a3
      exact ⟨a1, a2, by simpa using a3⟩

/-- A run removed keeps the actions' invariant. -/
theorem ActInv.setBodyNone {s : State} (h : ActInv s) (b : Slot) : ActInv (s.setBody b none) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, hot_sub (fun k hk => ?_) h.hot⟩
  · cases b <;> simp [setBody_eq] at hj ⊢
    exact h.mvAct _ (by simp [hj])
  · cases b <;> simp [setBody_eq] at hj ⊢
    exact h.rcAct _ (by simp [hj])
  · obtain ⟨a1, a2, a3⟩ := hk
    cases b <;> simp [setBody_eq] at a1 a2 a3
    · exact ⟨a1, a2, by rcases a3 with a | a <;> simp [a]⟩
    · exact ⟨a1, a2, by simpa using a3⟩

/-- An action without a run set to a status other than Running keeps the actions' invariant. -/
theorem ActInv.setSt {s : State} (h : ActInv s) {j : Nat} (hj : ∀ b x, s.body b = some x → x.act ≠ j)
    {a : ASt} (ha : a ≠ .running) : ActInv (s.setSt j a) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, hot_sub (fun k hk => ?_) h.hot⟩
  · obtain ⟨y, hy, rfl⟩ : ∃ y, s.mv = some y ∧ y.act = i := by simpa [State.setSt] using hi
    have := h.mvAct y.act (by simp [hy])
    have hne := hj .mv y (by simp [State.body, hy])
    simp [State.setSt, upd, hne, this]
  · obtain ⟨y, hy, rfl⟩ : ∃ y, s.rc = some y ∧ y.act = i := by simpa [State.setSt] using hi
    have := h.rcAct y.act (by simp [hy])
    have hne := hj .rc y (by simp [State.body, hy])
    simp [State.setSt, upd, hne, this]
  · obtain ⟨a1, a2, a3⟩ := hk
    by_cases hkj : k = j
    · subst hkj; simp [State.setSt] at a2; exact absurd a2 ha
    · simp [State.setSt, upd, hkj] at a1 a2 a3
      exact ⟨a1, a2, by simpa using a3⟩

/-- A failed step keeps the actions' invariant. -/
theorem ActInv.failed {s : State} (h : ActInv s) {b : Slot} {x : Body} (hb : s.body b = some x) :
    ActInv (s.failed b x) := by
  unfold State.failed
  split
  · exact h.endRun hb (by decide)
  · exact h.goto hb _

/-- Each step keeps the actions' invariant. -/
theorem ActInv.step {G : Guards} {s t : State} (h : ActInv s) (hst : Step G s t) : ActInv t := by
  cases hst with
  | reqCheck _ => exact ActInv.congr (s := s) rfl h
  | reqCreate _ =>
    refine ⟨fun j hj => ?_, fun j hj => ?_, hot_sub (fun k hk => ?_) h.hot⟩
    · have := h.mvAct j hj
      have hne : j ≠ s.nActs := by omega
      simp [State.newAct, upd, hne, this]; omega
    · have := h.rcAct j hj
      have hne : j ≠ s.nActs := by omega
      simp [State.newAct, upd, hne, this]; omega
    · obtain ⟨a1, a2, a3⟩ := hk
      by_cases hkn : k = s.nActs
      · subst hkn
        simp [State.newAct] at a3
        obtain ⟨y, hy, hyn⟩ := a3
        have := (h.mvAct y.act (by simp [hy])).1; omega
      · simp [State.newAct, upd, hkn] at a1 a2 a3
        exact ⟨by omega, a2, by simpa using a3⟩
  | recRequest _ _ hn =>
    refine ⟨fun j hj => ?_, fun j hj => ?_, hot_one (s := s) s.nActs (fun k hk => ?_) ?_⟩
    · exact absurd (h.mvAct j hj).2.2 (hn j (h.mvAct j hj).1)
    · exact absurd (h.rcAct j hj).2.2 (hn j (h.rcAct j hj).1)
    · by_cases hkn : k = s.nActs
      · exact .inr hkn
      · obtain ⟨a1, a2, a3⟩ := hk
        simp [State.newAct, upd, hkn] at a1 a2 a3
        exact .inl ⟨by omega, a2, by simpa using a3⟩
    · intro k hk; exact absurd hk.2.1 (hn k hk.1)
  | stale j _ _ hb => exact h.setSt hb (by decide)
  | jobDrop j _ => exact ActInv.congr (ab_dequeue s j) h
  | mvResume j hm hj hk hq hr hp =>
    refine ⟨fun i hi => ?_, fun i hi => ?_, hot_sub (fun k hk' => ?_) h.hot⟩
    · simp at hi; subst hi; simp [State.dequeue, hj, hk, hr]
    · have := h.rcAct i hi; exact ⟨this.1, by simpa using this.2⟩
    · obtain ⟨a1, a2, a3⟩ := hk'
      simp [State.dequeue] at a1
      simp at a2 a3
      refine ⟨a1, a2, ?_⟩
      rcases a3 with a3 | a3 | a3
      · exact .inl a3
      · exact .inr (.inl a3)
      · subst a3; exact .inr (.inl hp)
  | mvPlan j hm hj hk hq hr hp hplan =>
    have hne := hplan.2.2.1
    refine ⟨fun i hi => ?_, fun i hi => ?_, hot_one (s := s) j (fun k hk' => ?_) ?_⟩
    · simp at hi; subst hi; simp [State.dequeue, hj, hk, hr]
    · have := h.rcAct i (by simpa using hi)
      have hij : i ≠ j := by intro e; subst e; rw [this.2.1] at hk; cases hk
      exact absurd this.2.2 (hne i this.1 hij)
    · obtain ⟨a1, a2, a3⟩ := hk'
      simp at a1 a2 a3
      rcases a3 with a3 | a3 | a3
      · exact .inl ⟨a1, a2, .inl a3⟩
      · exact .inl ⟨a1, a2, .inr (.inl a3)⟩
      · exact .inr a3.symm
    · intro k hk'
      by_cases hkj : k = j
      · exact hkj
      · exact absurd hk'.2.1 (hne k hk'.1 hkj)
  | mvRefuse j hm hk _ _ _ =>
    refine (ActInv.congr (ab_dequeue s j) h).setSt (fun b x hb => ?_) (by decide)
    cases b
    · simp [State.body, State.dequeue, hm] at hb
    · intro e; subst e
      have := h.rcAct x.act (by simp [State.body, State.dequeue] at hb; simp [hb])
      rw [this.2.1] at hk; cases hk
  | rcIdle j hr hk _ _ _ =>
    refine (ActInv.congr (ab_dequeue s j) h).setSt (fun b x hb => ?_) (by decide)
    cases b
    · intro e; subst e
      have := h.mvAct x.act (by simp [State.body, State.dequeue] at hb; simp [hb])
      rw [this.2.1] at hk; cases hk
    · simp [State.body, State.dequeue, hr] at hb
  | rcStart j hr hj hk _ hrun _ =>
    refine ⟨fun i hi => ?_, fun i hi => ?_, hot_sub (fun k hk' => ?_) h.hot⟩
    · have := h.mvAct i (by simpa using hi); exact ⟨this.1, by simpa using this.2⟩
    · simp at hi; subst hi; simp [State.dequeue, hj, hk, hrun]
    · obtain ⟨a1, a2, a3⟩ := hk'
      simp [State.dequeue] at a1
      simp at a2 a3
      exact ⟨a1, a2, by simpa using a3⟩
  | cut b x _ => exact ActInv.congr (ab_requeue _ _) (h.setBodyNone b)
  | s1cut b x hb _ => exact ActInv.congr (ab_requeue _ _) ((h.progress hb).setBodyNone b)
  | s1ok b x hb _ _ _ =>
    exact ActInv.congr (s := (s.progress x.act).goto b x .s3) rfl ((h.progress hb).goto (by simpa using hb) _)
  | s1busy b x hb _ _ _ =>
    exact ActInv.congr (s := (s.progress x.act).goto b x .reconcile) rfl
      ((h.progress hb).goto (by simpa using hb) _)
  | s1refused b x hb _ _ => exact (h.progress hb).goto (by simpa using hb) _
  | s3 b x ok _ hb _ =>
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (h.setV _).failed ((body_setV _ _ _).trans hb)
    · exact (h.setV _).goto ((body_setV _ _ _).trans hb) _
  | s4 b x ok _ hb _ =>
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (h.setV _).failed ((body_setV _ _ _).trans hb)
    · exact (h.setV _).goto ((body_setV _ _ _).trans hb) _
  | s5ok b x hb _ _ => exact (h.setV _).goto ((body_setV _ _ _).trans hb) _
  | s5fail b x _ hb _ => exact (h.setV _).failed ((body_setV _ _ _).trans hb)
  | s6ok b x hb _ _ => exact h.goto hb _
  | s6fail b x hb _ => exact h.failed hb
  | s7ok b x hb _ _ => exact (h.setV _).goto ((body_setV _ _ _).trans hb) _
  | s7fail b x _ _ hb _ _ _ => exact (h.setV _).failed ((body_setV _ _ _).trans hb)
  | s8 b x ok ap hb _ =>
    have h' : ActInv (if ok || ap then
        s.setV { s.v with recCls := x.to, everEnc := s.v.everEnc || x.to == .enc } else s) := by
      split <;> first | exact h | exact h.setV _
    have hb' : (if ok || ap then
        s.setV { s.v with recCls := x.to, everEnc := s.v.everEnc || x.to == .enc } else s).body b =
        some x := by split <;> exact hb
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact h'.failed hb'
    · exact h'.goto hb' _
  | s9ok b x hb _ _ => exact (h.setV _).goto ((body_setV _ _ _).trans hb) _
  | s9dropNew b x hb _ _ _ => exact (h.setV _).failed ((body_setV _ _ _).trans hb)
  | s9fail b x ap hb _ =>
    have h' : ActInv (if ap && s.v.primNew == x.keepNew then s.setV (s.v.removeOther x.keepNew)
        else s) := by split <;> first | exact h | exact h.setV _
    have hb' : (if ap && s.v.primNew == x.keepNew then s.setV (s.v.removeOther x.keepNew)
        else s).body b = some x := by split <;> exact hb
    exact h'.failed hb'
  | s11ok b x hb _ _ => exact (h.setV _).goto ((body_setV _ _ _).trans hb) _
  | s11stuck b x hb _ => exact h.endRun hb (by decide)
  | finish b x hb _ => exact (h.release G).goto ((body_release _ _ _).trans hb) _
  | s13 b x ok hb _ =>
    have h' : ActInv (if ok = true ∧ x.to = .enc ∧ x.frm = some .plain ∧ s.v.oldPv = .released then
        s.setV { s.v with oldPv := .gone } else s) := by split <;> first | exact h | exact h.setV _
    have hb' : (if ok = true ∧ x.to = .enc ∧ x.frm = some .plain ∧ s.v.oldPv = .released then
        s.setV { s.v with oldPv := .gone } else s).body b = some x := by split <;> exact hb
    exact h'.goto hb' _
  | done b x hb _ =>
    exact (ActInv.congr (s := s) (t := { s.setV (s.v.settle x.keepNew) with leftover := _ }) rfl h).endRun
      (by cases b <;> exact hb) (by decide)
  | recStuck b x hb _ => exact h.endRun hb (by decide)
  | recForward b x hb _ _ _ => exact ActInv.congr (ab_setBody s hb rfl) h
  | recBack b x c hb _ _ _ _ _ _ => exact ActInv.congr (ab_setBody s hb rfl) h
  | rbScaleOk b x hb _ _ _ => exact (h.setV _).goto ((body_setV _ _ _).trans hb) _
  | rbScaleFail b x ap hb _ =>
    have h' : ActInv (if ap && !s.v.primNew then s.setV { s.v with newSt := .none } else s) := by
      split <;> first | exact h | exact h.setV _
    have hb' : (if ap && !s.v.primNew then s.setV { s.v with newSt := .none } else s).body b =
        some x := by split <;> exact hb
    exact h'.endRun hb' (by decide)
  | rbClass b x _ hb _ => exact (h.setV _).goto ((body_setV _ _ _).trans hb) _
  | rbPv b x _ hb _ => exact (h.setV _).goto ((body_setV _ _ _).trans hb) _
  | rbStatus b x hb _ =>
    exact (h.release G).endRun ((body_release _ _ _).trans hb) (by cases x.recov <;> decide)
  | failover _ _ _ => exact ActInv.congr (s := s) rfl h
  | encFlip => exact ActInv.congr (s := s) rfl h
  | manualRemove _ => exact ActInv.congr (s := s) rfl h
  | otherCheck _ _ _ _ => exact ActInv.congr (s := s) rfl h
  | otherHold _ => exact ActInv.congr (s := s) rfl h
  | otherEnd _ => exact ActInv.congr (s := s) rfl h

/-- The actions' invariant holds in every reachable state. -/
theorem actInv_reachable {G : Guards} {c : Cls} {e : Bool} {s : State} (h : Reachable G c e s) :
    ActInv s := by
  induction h with
  | init => exact ⟨fun j hj => by simp [init] at hj, fun j hj => by simp [init] at hj,
      fun j k hj => by simp [Hot, init] at hj⟩
  | step _ hst ih => exact ih.step hst

/-- **One move at a time.** A move's run and a recovery's never act on a database at once (each
runs alone under its Hangfire lock; a move is planned only while no other move action runs, and a
recovery is accepted only while none does), in every reachable state. -/
theorem oneMove_invariant {G : Guards} {c : Cls} {e : Bool} {s : State} (h : Reachable G c e s) :
    OneMove s :=
  (actInv_reachable h).one

end ZektorVerified.Processes.StorageMove
