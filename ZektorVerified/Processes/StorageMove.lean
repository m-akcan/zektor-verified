/-!
# Storage moves

One Postgres database moved by an admin onto the storage class its node gives new volumes, inside
its own CNPG cluster: from `local-path` onto the node's ZFS pool, or from the pool's plain dataset
into its encrypted one (`StorageMoveService`, `Services/StorageMove/*`, backend 3.73.4, commit
`b8bbc2b`). It is read from the code and `docs/ops/storage-pool-move.md`; the backend's TLA+
model `verification/storage-move/` takes the liveness this one leaves out.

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

/-- Who holds maintenance stays straight in every reachable state, with the fix. -/
theorem heldInv_reachable {c : Cls} {e : Bool} {s : State} (h : Reachable fixed c e s) :
    HeldInv s := by
  induction h with
  | init => simp [HeldInv, init]
  | step _ hst ih => exact ih.step hst

/-- **Maintenance another change holds stays (with the fix).** If a finish or a rollback ends only
the maintenance its own move started, another change's maintenance is never ended by a move:
`MaintenanceHeld` holds in every reachable state. -/
theorem maintenanceHeld_fixed {c : Cls} {e : Bool} {s : State} (h : Reachable fixed c e s) :
    MaintenanceHeld s :=
  fun ho => ((heldInv_reachable h).1 ho).1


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

/-- **At most one move action counts.** Two requests that race can both leave a Running move
action (the request's check and its insert are apart), but in every reachable state at most one
Running action is a recovery's, has progress, or is the one a move's run carries out: the plan
refuses while any other move action is Running, so the other is refused. -/
theorem oneHot_invariant {G : Guards} {c : Cls} {e : Bool} {s : State} (h : Reachable G c e s)
    {j k : Nat} (hj : Hot s j) (hk : Hot s k) : j = k :=
  (actInv_reachable h).hot j k hj hk


/-! ## The cluster and the record -/

/-- A move from its plan to its replica: one instance, as planned. -/
def Pre (v : View) (x : Body) : Prop :=
  v.primNew = false ∧ v.settled = true ∧ v.oldPod = true ∧ v.oldPv = .bound ∧ v.newSt = .none ∧
    v.oldCls = v.recCls ∧ v.row = some (v.recCls, x.to) ∧ x.frm = some v.recCls ∧ v.recCls ≠ x.to ∧
    v.recCls ≠ .enc ∧ x.fwd = false ∧ x.keepNew = true

/-- A move with its replica ready, up to S8. -/
def Mid (v : View) (x : Body) : Prop :=
  v.settled = true ∧ v.oldPod = true ∧ v.oldPv = .bound ∧ v.newSt = .ready ∧ v.newCls = x.to ∧
    v.oldCls = v.recCls ∧ v.row = some (v.recCls, x.to) ∧ x.frm = some v.recCls ∧ v.recCls ≠ x.to ∧
    v.recCls ≠ .enc ∧ x.fwd = false ∧ x.keepNew = true

/-- The copy that stays is there, on the class moved to. -/
def Keep (v : View) (x : Body) : Prop :=
  (x.keepNew = true → v.newSt = .ready ∧ v.newCls = x.to) ∧
    (x.keepNew = false → v.oldPod = true ∧ v.oldPv = .bound ∧ v.oldCls = x.to)

/-- What holds of the database at each step of a run. -/
def Sit (v : View) (x : Body) : Prop :=
  match x.pc with
  | .s1 | .s3 => Pre v x ∧ v.retain = false ∧ v.spec = v.recCls
  | .s4 => Pre v x ∧ v.retain = true ∧ v.spec = v.recCls
  | .s5 => Pre v x ∧ v.retain = true ∧ v.spec = x.to
  | .s6 | .s7 => Mid v x
  | .s8 => v.recCls ≠ x.to ∧ x.keepNew = true ∧ v.newSt = .ready ∧ v.newCls = x.to ∧
      (x.fwd = false → Mid v x)
  | .s9 | .s11 => v.recCls = x.to ∧ Keep v x
  | .finish | .s13 | .done => v.verified x ∧ v.recCls = x.to ∧ (x.keepNew = true → v.checked = true)
  | .reconcile => True
  | .rbScale => x.frm = some v.recCls ∧ v.oldCls = v.recCls ∧ v.recCls ≠ x.to
  | .rbClass | .rbPv | .rbStatus => OnOld v x

/-- What holds of a run: its step's situation, and past the reconcile it moves to the latest
plan row's class. -/
def Good (v : View) (x : Body) : Prop := Sit v x ∧ (x.pc ≠ .reconcile → x.to = v.rowTo)

/-- What holds of the cluster and the record, whoever runs. -/
structure Cl (v : View) : Prop where
  alive : PrimaryAlive v
  kept : OldKeptUntilVerified v
  enc : EncKept v
  podBound : v.oldPod = true → v.oldPv = .bound
  newOk : v.newSt ≠ .none → v.retain = true ∧ v.spec = v.newCls ∧ v.row = some (v.oldCls, v.newCls)
  noRow : v.row = none → v.newSt = .none ∧ v.primNew = false ∧ v.oldCls = v.recCls ∧ v.spec = v.recCls
  encIff : v.everEnc = true ↔ v.recCls = .enc
  encRow : v.everEnc = true → v.row = none ∨ v.rowTo = .enc
  oldRec : v.oldCls ≠ v.recCls → v.row = some (v.oldCls, v.recCls)

/-- No check has passed while the old instance runs. -/
theorem Cl.notChecked {v : View} (h : Cl v) (hp : v.oldPod = true) : v.checked = false := by
  cases hc : v.checked
  · rfl
  · have := (h.kept.2.2 hc).2.2.2; rw [hp] at this; cases this

/-- The plan row written: the cluster as it was. -/
theorem Cl.plan {v : View} (h : Cl v) (hc : v.clean) (t : Cls) (he : v.recCls ≠ .enc) : Cl { v with row := some (v.recCls, t) } := by
  obtain ⟨_, _, _, _, _, h6, _, _⟩ := hc
  have hee : v.everEnc = false := by cases hx : v.everEnc; rfl; exact absurd (h.encIff.1 hx) he
  exact ⟨h.alive, h.kept, h.enc, h.podBound, fun hn => absurd h6 hn, fun hr => (by cases hr),
    h.encIff, fun hx => (by rw [hee] at hx; cases hx), fun ho => (by simp_all)⟩

/-- The old volume's policy changed with no new instance. -/
theorem Cl.retain {v : View} (h : Cl v) (hn : v.newSt = .none) (r : Bool) :
    Cl { v with retain := r } :=
  ⟨h.alive, h.kept, h.enc, h.podBound, fun h' => absurd hn h', h.noRow, h.encIff, h.encRow, h.oldRec⟩

/-- The cluster's class changed with no new instance, after the plan, while not encrypted. -/
theorem Cl.spec {v : View} (h : Cl v) (hn : v.newSt = .none) (hr : v.row ≠ none)
    (he : v.everEnc = false) (c : Cls) : Cl { v with spec := c } :=
  ⟨h.alive, h.kept, fun hx => (by simp_all), h.podBound, fun h' => absurd hn h',
    fun h' => absurd h' hr, h.encIff, h.encRow, h.oldRec⟩

/-- The replica, made on the cluster's class. -/
theorem Cl.replica {v : View} (h : Cl v) {x : Body} (hp : Pre v x) (hr : v.retain = true)
    (hs : v.spec = x.to) (n : NewSt) : Cl { v with newSt := n, newCls := v.spec } := by
  obtain ⟨p1, _, p3, p4, _, p6, p7, _, _, p10, _, _⟩ := hp
  have hee : v.everEnc = false := by cases hx : v.everEnc; rfl; exact absurd (h.encIff.1 hx) p10
  have hck := h.notChecked p3
  refine ⟨⟨fun hx => (by simp_all), fun _ => ⟨p3, p4⟩⟩, ⟨fun hx => absurd p4 hx,
    fun hx => (by simp_all), fun hx => (by simp_all)⟩, fun hx => (by simp_all), h.podBound,
    fun _ => ⟨hr, rfl, ?_⟩, fun hx => (by simp_all), h.encIff, h.encRow, h.oldRec⟩
  rw [p7, p6, hs]


/-- The switchover, done or not, while both instances run. -/
theorem Cl.switch {v : View} (h : Cl v) {x : Body} (hm : Mid v x) (pn sd : Bool)
    (h1 : pn = true → v.newSt = .ready) (h2 : pn = false → v.oldPod = true ∧ v.oldPv = .bound) :
    Cl { v with primNew := pn, settled := sd } := by
  obtain ⟨_, m2, m3, _⟩ := hm
  have hck := h.notChecked m2
  exact ⟨⟨h1, h2⟩, ⟨fun hx => absurd m3 hx, fun hx => (by simp_all), fun hx => (by simp_all)⟩,
    h.enc, h.podBound, h.newOk, fun hr => (by have := h.newOk; simp_all), h.encIff, h.encRow,
    h.oldRec⟩

/-- S8: the class on record becomes the one moved to, the new instance ready on it. -/
theorem Cl.record {v : View} (h : Cl v) {t : Cls} (hn : v.newSt = .ready) (hc : v.newCls = t)
    (ht : t = v.rowTo) : Cl { v with recCls := t, everEnc := v.everEnc || t == .enc } := by
  have hrow : v.row ≠ none := fun hr => by have := (h.noRow hr).1; rw [hn] at this; cases this
  have hnew := h.newOk (by rw [hn]; decide)
  have hte : v.everEnc = true → t = .enc := fun hx => by
    rcases h.encRow hx with hr | hr
    · exact absurd hr hrow
    · rw [ht, hr]
  refine ⟨h.alive, h.kept, ?_, h.podBound, h.newOk, fun hr => absurd hr hrow, ?_, ?_, ?_⟩
  · intro hx
    have he : t = .enc := by
      cases hev : v.everEnc
      · simp [hev] at hx; exact hx
      · exact hte hev
    simp only
    refine ⟨he, ?_, fun _ => by rw [hc, he]⟩
    rw [hnew.2.1, hc, he]
  · simp only
    cases hev : v.everEnc
    · simp
    · simp [hte hev]
  · intro hx
    right
    simp only [View.rowTo] at ht ⊢
    cases hev : v.everEnc
    · simp [hev] at hx; rw [← ht]; exact hx
    · rw [← ht]; exact hte hev
  · intro ho
    simp only at ho ⊢
    rw [hnew.2.2, hc]

/-- S9: the copy that doesn't stay removed, never the primary. -/
theorem Cl.remove {v : View} (h : Cl v) {x : Body} (hk : Keep v x) (hp : v.primNew = x.keepNew) :
    Cl (v.removeOther x.keepNew) := by
  cases hkn : x.keepNew
  · have := hk.2 hkn
    rw [hkn] at hp
    have hck : v.checked = false := h.notChecked this.1
    simp only [View.removeOther]
    refine ⟨⟨fun hx => (by simp_all), fun _ => ⟨this.1, this.2.1⟩⟩,
      ⟨fun hx => absurd this.2.1 hx, fun hx => (by simp_all), fun hx => (by simp_all)⟩,
      fun hx => ?_, h.podBound, fun hx => absurd rfl hx, fun hr => ?_, h.encIff, h.encRow,
      h.oldRec⟩
    · exact ⟨(h.enc hx).1, (h.enc hx).2.1, fun hn => absurd rfl hn⟩
    · exact ⟨rfl, (h.noRow hr).2.1, (h.noRow hr).2.2.1, (h.noRow hr).2.2.2⟩
  · have := hk.1 hkn
    rw [hkn] at hp
    have hnew := h.newOk (by rw [this.1]; decide)
    have hrow : v.row ≠ none := fun hr => by have h0 := (h.noRow hr).1; rw [this.1] at h0; cases h0
    simp only [View.removeOther, ↓reduceIte]
    refine ⟨⟨fun _ => this.1, fun hx => (by simp_all)⟩, ⟨fun _ => ⟨hp, this.1⟩, ?_, ?_⟩, h.enc,
      fun hx => (by cases hx), h.newOk, fun hr => absurd hr hrow, h.encIff, h.encRow, h.oldRec⟩
    · intro hx
      try simp only at hx ⊢
      split at hx
      · simp [hnew.1] at hx
      · exact h.kept.2.1 hx
    · intro hx
      exact ⟨hp, (h.kept.2.2 hx).2.1, this.1, rfl⟩

/-- The new instance removed while the old one is the primary. -/
theorem Cl.dropNew {v : View} (h : Cl v) (hp : v.primNew = false) :
    Cl { v with newSt := .none } := by
  have hold := h.alive.2 hp
  have hck : v.checked = false := h.notChecked hold.1
  refine ⟨⟨fun hx => (by simp_all), fun _ => hold⟩,
    ⟨fun hx => absurd hold.2 hx, fun hx => (by simp_all), fun hx => (by simp_all)⟩,
    fun hx => ⟨(h.enc hx).1, (h.enc hx).2.1, fun hn => absurd rfl hn⟩, h.podBound,
    fun hx => absurd rfl hx, fun hr => ⟨rfl, (h.noRow hr).2.1, (h.noRow hr).2.2.1, (h.noRow hr).2.2.2⟩,
    h.encIff, h.encRow, h.oldRec⟩

/-- S11 passed. -/
theorem Cl.check {v : View} (h : Cl v) {x : Body} (hv : v.verified x) :
    Cl { v with checked := v.checked || x.keepNew } := by
  obtain ⟨v1, v2, v3, _⟩ := hv
  refine ⟨h.alive, ⟨h.kept.1, fun hx => ?_, fun hx => ?_⟩, h.enc, h.podBound, h.newOk, h.noRow,
    h.encIff, h.encRow, h.oldRec⟩
  · simp [h.kept.2.1 hx]
  · simp only at hx ⊢
    cases hc : v.checked
    · rw [hc] at hx; simp at hx
      have := v3 hx
      exact ⟨by rw [v2, hx], v1, this.2.2.1, this.1⟩
    · exact h.kept.2.2 hc

/-- S13: the old dataset discarded while released, after S11 passed. -/
theorem Cl.discard {v : View} (h : Cl v) (hr : v.oldPv = .released) (hck : v.checked = true) :
    Cl { v with oldPv := .gone } := by
  have k3 := h.kept.2.2 hck
  have k1 := h.kept.1 (by rw [hr]; decide)
  exact ⟨⟨fun _ => k1.2, fun hx => (by simp_all)⟩, ⟨fun _ => k1, fun _ => hck, fun _ => k3⟩,
    h.enc, fun hx => (by simp_all), h.newOk, h.noRow, h.encIff, h.encRow, h.oldRec⟩

/-- A failover while both instances run. -/
theorem Cl.failover {v : View} (h : Cl v) (hn : v.newSt = .ready) (hp : v.oldPod = true)
    (hb : v.oldPv = .bound) : Cl { v with primNew := !v.primNew, settled := true } := by
  have hck := h.notChecked hp
  exact ⟨⟨fun _ => hn, fun _ => ⟨hp, hb⟩⟩, ⟨fun hx => absurd hb hx, fun hx => (by simp_all),
    fun hx => (by simp_all)⟩, h.enc, h.podBound, h.newOk, fun hr => (by have := h.noRow hr; simp_all),
    h.encIff, h.encRow, h.oldRec⟩

/-- A rollback putting the cluster's class back. -/
theorem Cl.unspec {v : View} (h : Cl v) {x : Body} (ho : OnOld v x) (ok : Bool) :
    Cl { v with spec := if ok then x.frm.getD v.spec else v.spec } := by
  obtain ⟨_, _, o3, _, _, o6, o7, _⟩ := ho
  have hs : (if ok then x.frm.getD v.spec else v.spec) = v.recCls ∨
      (if ok then x.frm.getD v.spec else v.spec) = v.spec := by
    cases ok
    · exact .inr rfl
    · left; simp [o7, o6]
  refine ⟨h.alive, h.kept, fun hx => ?_, h.podBound, fun hn => absurd o3 hn, fun hr => ?_, h.encIff,
    h.encRow, h.oldRec⟩
  · refine ⟨(h.enc hx).1, ?_, fun hn => absurd o3 hn⟩
    rcases hs with hs | hs
    · simp only; rw [hs]; exact (h.enc hx).1
    · simp only; rw [hs]; exact (h.enc hx).2.1
  · refine ⟨(h.noRow hr).1, (h.noRow hr).2.1, (h.noRow hr).2.2.1, ?_⟩
    rcases hs with hs | hs
    · simp only; rw [hs]
    · simp only; rw [hs]; exact (h.noRow hr).2.2.2

/-- After a finish: the copy that stayed is the one instance. -/
theorem Cl.settle {v : View} (h : Cl v) {x : Body} (hv : v.verified x) (hr : v.recCls = x.to) :
    Cl (v.settle x.keepNew) := by
  obtain ⟨_, v2, v3, _⟩ := hv
  cases hkn : x.keepNew
  · simp only [View.settle, Bool.false_eq_true, ↓reduceIte]; exact h
  · have := v3 hkn
    have hnew := h.newOk (by rw [this.2.2.1]; decide)
    simp only [View.settle, ↓reduceIte]
    refine ⟨⟨fun hx => (by cases hx), fun _ => ⟨rfl, rfl⟩⟩,
      ⟨fun hx => absurd rfl hx, fun hx => (by cases hx), fun hx => (by cases hx)⟩, fun hx => ?_,
      fun _ => rfl, fun hx => absurd rfl hx, fun hrw => ?_, h.encIff, h.encRow, fun ho => ?_⟩
    · exact ⟨(h.enc hx).1, (h.enc hx).2.1, fun hn => absurd rfl hn⟩
    · have h0 := (h.noRow hrw).1; rw [this.2.2.1] at h0; cases h0
    · try simp only at ho
      rw [this.2.2.2, hr] at ho; exact absurd rfl ho


/-- A failover keeps what holds of a run. -/
theorem Good.failover {v : View} {x : Body} (hg : Good v x) (hn : v.newSt = .ready)
    (hp : v.oldPod = true) (hb : v.oldPv = .bound) :
    Good { v with primNew := !v.primNew, settled := true } x := by
  obtain ⟨hs, ht⟩ := hg
  refine ⟨?_, ht⟩
  unfold Sit at hs ⊢
  cases hpc : x.pc <;> simp only [hpc] at hs ⊢ <;>
    simp_all [Pre, Mid, Keep, OnOld, View.verified]

/-- The cluster's invariant: what holds of the cluster and the record, and of each run. -/
def Inv (s : State) : Prop := Cl s.v ∧ ∀ b x, s.body b = some x → Good s.v x

/-- A run at `reconcile` has nothing to keep. -/
theorem good_reconcile (v : View) (x : Body) : Good v { x with pc := .reconcile } :=
  ⟨by simp [Sit], fun h => absurd rfl h⟩

/-- Moving a run on keeps the cluster. -/
@[simp] theorem goto_v (s : State) (b : Slot) (x : Body) (p : Pc) : (s.goto b x p).v = s.v := by
  cases b <;> rfl
/-- Ending a run keeps the cluster. -/
@[simp] theorem endRun_v (s : State) (b : Slot) (x : Body) (a : ASt) : (s.endRun b x a).v = s.v := by
  cases b <;> rfl
/-- Replacing a run keeps the cluster. -/
@[simp] theorem setBody_v (s : State) (b : Slot) (o : Option Body) : (s.setBody b o).v = s.v := by
  cases b <;> rfl

/-- The invariant after a step of run `b` that leaves the other slot alone. -/
theorem inv_of {s t : State} (hone : OneMove s) {b : Slot} {x : Body} (hb : s.body b = some x)
    (hcl : Cl t.v) (hother : ∀ b', b' ≠ b → t.body b' = s.body b')
    (hnew : ∀ y, t.body b = some y → Good t.v y) : Inv t := by
  refine ⟨hcl, fun b' y hy => ?_⟩
  by_cases e : b' = b
  · subst e; exact hnew y hy
  · rw [hother b' e] at hy; exact absurd (only_run hone hb b' y hy).1 e

/-- The invariant after a run moves on. -/
theorem inv_goto {s s' : State} (hone : OneMove s) {b : Slot} {x : Body} (hb : s.body b = some x)
    (hs : ∀ b, s'.body b = s.body b) (hcl : Cl s'.v) {p : Pc} (hg : Good s'.v { x with pc := p }) :
    Inv (s'.goto b x p) :=
  inv_of hone hb (by rw [goto_v]; exact hcl) (fun b' e => by rw [State.goto, body_setBody]; simp [e, hs])
    (fun y hy => by rw [State.goto, body_setBody] at hy; simp at hy; subst hy; rw [goto_v]; exact hg)

/-- The invariant after a run ends. -/
theorem inv_endRun {s s' : State} (hone : OneMove s) {b : Slot} {x : Body} (hb : s.body b = some x)
    (hs : ∀ b, s'.body b = s.body b) (hcl : Cl s'.v) (a : ASt) : Inv (s'.endRun b x a) := by
  refine inv_of hone hb (by rw [endRun_v]; exact hcl) (fun b' e => ?_) (fun y hy => ?_)
  · have : (s'.endRun b x a).body b' = (s'.setBody b none).body b' := by cases b' <;> rfl
    rw [this, body_setBody]; simp [e, hs]
  · have : (s'.endRun b x a).body b = (s'.setBody b none).body b := by cases b <;> rfl
    rw [this, body_setBody] at hy; simp at hy

/-- The invariant after a failed step. -/
theorem inv_failed {s s' : State} (hone : OneMove s) {b : Slot} {x : Body} (hb : s.body b = some x)
    (hs : ∀ b, s'.body b = s.body b) (hcl : Cl s'.v) : Inv (s'.failed b x) := by
  unfold State.failed
  split
  · exact inv_endRun hone hb hs hcl _
  · exact inv_goto hone hb hs hcl (good_reconcile _ _)

/-- The invariant with a run replaced by one at another step. -/
theorem inv_setBody {s : State} (hI : Inv s) (hone : OneMove s) {b : Slot} {x y : Body}
    (hb : s.body b = some x) (hg : Good s.v y) : Inv (s.setBody b (some y)) :=
  inv_of hone hb (by rw [setBody_v]; exact hI.1) (fun b' e => by rw [body_setBody]; simp [e])
    (fun z hz => by rw [body_setBody] at hz; simp at hz; subst hz; rw [setBody_v]; exact hg)

/-- The invariant when neither the cluster nor the runs change. -/
theorem Inv.same {s t : State} (h : Inv s) (hv : t.v = s.v) (hb : ∀ b, t.body b = s.body b) : Inv t :=
  ⟨hv ▸ h.1, fun b x hx => hv ▸ h.2 b x (hb b ▸ hx)⟩

/-- The cluster's invariant at the start. -/
theorem inv_init (c : Cls) (e : Bool) : Inv (init c e) := by
  refine ⟨⟨⟨fun h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩, ⟨fun h => absurd rfl h, fun h => (by cases h),
    fun h => (by cases h)⟩, fun h => ?_, fun _ => rfl, fun h => absurd rfl h,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, fun h => .inl rfl, fun h => absurd rfl h⟩,
    fun b x hx => by cases b <;> simp [State.body, init] at hx⟩
  · simp_all [init]
  · simp [init]


/-- Removing a copy keeps the class on record. -/
@[simp] theorem removeOther_recCls (v : View) (k : Bool) : (v.removeOther k).recCls = v.recCls := by
  unfold View.removeOther; split <;> rfl
/-- Removing a copy keeps the plan row. -/
@[simp] theorem removeOther_rowTo (v : View) (k : Bool) : (v.removeOther k).rowTo = v.rowTo := by
  unfold View.removeOther; split <;> rfl

/-- Removing the copy that doesn't stay keeps the one that does. -/
theorem Keep.remove {v : View} {x : Body} (h : Keep v x) : Keep (v.removeOther x.keepNew) x := by
  obtain ⟨k1, k2⟩ := h
  rcases Bool.eq_false_or_eq_true x.keepNew with hk | hk
  · simp only [View.removeOther, hk, ↓reduceIte]
    exact ⟨fun _ => k1 hk, fun h => (by rw [hk] at h; cases h)⟩
  · simp only [View.removeOther, hk, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => (by rw [hk] at h; cases h), fun _ => k2 hk⟩

/-- What holds of a run at a step, read from the step's situation. -/
theorem good_at {v : View} {y : Body} {p : Pc} (hpc : y.pc = p) (hs : Sit v { y with pc := p })
    (ht : p ≠ .reconcile → y.to = v.rowTo) : Good v y := by
  obtain ⟨pc, a, f, r, fr, t, k⟩ := y
  simp only at hpc; subst hpc
  exact ⟨hs, ht⟩

/-- A run's situation, at the step it is at. -/
theorem Good.at {v : View} {x : Body} {p : Pc} (hg : Good v x) (hpc : x.pc = p) :
    Sit v { x with pc := p } := by
  subst hpc; exact hg.1

/-- Each step keeps the cluster's invariant. -/
theorem Inv.step {G : Guards} {s t : State} (hA : ActInv s) (hI : Inv s) (hst : Step G s t) :
    Inv t := by
  have hone := hA.one
  have hgood := hI.2
  have hcl := hI.1
  cases hst with
  | reqCheck _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | reqCreate _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | recRequest _ _ _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | stale _ _ _ _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | jobDrop _ _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | mvRefuse _ _ _ _ _ _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | rcIdle _ _ _ _ _ _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | encFlip => exact hI.same rfl (fun b => by cases b <;> rfl)
  | manualRemove _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | otherCheck _ _ _ _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | otherHold _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | otherEnd _ => exact hI.same rfl (fun b => by cases b <;> rfl)
  | mvResume j hm _ _ _ _ _ =>
    refine ⟨hcl, fun b y hy => ?_⟩
    cases b
    · simp [State.body] at hy; subst hy; exact ⟨by simp [Sit], fun h => absurd rfl h⟩
    · exact hgood .rc y hy
  | rcStart j hr _ _ _ _ _ =>
    refine ⟨hcl, fun b y hy => ?_⟩
    cases b
    · exact hgood .mv y hy
    · simp [State.body] at hy; subst hy; exact ⟨by simp [Sit], fun h => absurd rfl h⟩
  | mvPlan j hm hj hk _ _ _ hplan =>
    obtain ⟨_, _, hne, hcln, hneq, henc⟩ := hplan
    have he : s.v.recCls ≠ .enc := fun e => henc ⟨e, fun e2 => hneq (by rw [e, e2])⟩
    have hrc : s.rc = none := by
      cases hr' : s.rc with
      | none => rfl
      | some z =>
        exfalso
        have := hA.rcAct z.act (by simp [hr'])
        have hij : z.act ≠ j := fun e => by rw [e] at this; rw [this.2.1] at hk; cases hk
        exact hne z.act this.1 hij this.2.2
    have ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcln
    refine ⟨hcl.plan hcln s.target he, fun b y hy => ?_⟩
    cases b
    · simp [State.body] at hy; subst hy
      exact ⟨⟨⟨c1, c2, c3, c4, c6, c7, rfl, rfl, hneq, he, rfl, rfl⟩, c5, c8⟩, fun _ => rfl⟩
    · simp [State.body, State.dequeue, hrc] at hy
  | cut b x hb =>
    exact Inv.same (inv_endRun hone hb (fun _ => rfl) hcl .failure) (by cases b <;> rfl)
      (fun b' => by cases b <;> cases b' <;> rfl)
  | s1cut b x hb _ =>
    exact Inv.same (inv_endRun hone hb (fun _ => rfl) hcl .failure) (by cases b <;> rfl)
      (fun b' => by cases b <;> cases b' <;> rfl)
  | s1ok b x hb hpc _ _ =>
    have hg := hgood b x hb
    have hs : Sit s.v { x with pc := .s3 } := by
      have := hg.at hpc; unfold Sit at this ⊢; exact this
    exact Inv.same (inv_goto hone hb (fun _ => rfl) hcl
      ⟨hs, fun _ => hg.2 (by rw [hpc]; decide)⟩) (by cases b <;> rfl)
      (fun b' => by cases b <;> cases b' <;> rfl)
  | s1busy b x hb _ _ _ =>
    exact Inv.same (inv_goto hone hb (fun _ => rfl) hcl (good_reconcile _ _)) (by cases b <;> rfl)
      (fun b' => by cases b <;> cases b' <;> rfl)
  | s1refused b x hb _ _ =>
    exact Inv.same (inv_goto hone hb (fun _ => rfl) hcl (good_reconcile _ _)) (by cases b <;> rfl)
      (fun b' => by cases b <;> cases b' <;> rfl)
  | s3 b x ok ap hb hpc =>
    have hg := hgood b x hb
    have ⟨hp, _, hsp⟩ := hg.at hpc
    have hn : s.v.newSt = .none := hp.2.2.2.2.1
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact inv_failed (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.retain hn _)
    · refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.retain hn _) ⟨?_, ?_⟩
      · exact ⟨hp, by cases s.v.retain <;> rfl, hsp⟩
      · exact fun _ => hg.2 (by rw [hpc]; decide)
  | s4 b x ok ap hb hpc =>
    have hg := hgood b x hb
    have ⟨hp, hr, _⟩ := hg.at hpc
    have ⟨_, _, _, _, p5, _, p7, _, _, p10, _, _⟩ := hp
    have hee : s.v.everEnc = false := by
      cases hx : s.v.everEnc
      · rfl
      · exact absurd (hcl.encIff.1 hx) p10
    have hrow : s.v.row ≠ none := by rw [p7]; exact fun h => (by cases h)
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact inv_failed (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.spec p5 hrow hee _)
    · refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.spec p5 hrow hee _) ⟨?_, ?_⟩
      · exact ⟨hp, hr, by simp [State.setV]⟩
      · exact fun _ => hg.2 (by rw [hpc]; decide)
  | s5ok b x hb hpc _ =>
    have hg := hgood b x hb
    have ⟨hp, hr, hsp⟩ := hg.at hpc
    have ⟨_, p2, p3, p4, _, p6, p7, p8, p9, p10, p11, p12⟩ := hp
    refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.replica hp hr hsp .ready) ⟨?_, ?_⟩
    · exact ⟨p2, p3, p4, rfl, hsp, p6, p7, p8, p9, p10, p11, p12⟩
    · exact fun _ => hg.2 (by rw [hpc]; decide)
  | s5fail b x n hb hpc =>
    have hs := (hgood b x hb).at hpc
    exact inv_failed (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.replica hs.1 hs.2.1 hs.2.2 n)
  | s6ok b x hb hpc _ =>
    have hg := hgood b x hb
    refine inv_goto hone hb (fun _ => rfl) hcl ⟨?_, ?_⟩
    · have := hg.at hpc; unfold Sit at this ⊢; exact this
    · exact fun _ => hg.2 (by rw [hpc]; decide)
  | s6fail b x hb _ => exact inv_failed hone hb (fun _ => rfl) hcl
  | s7ok b x hb hpc hn =>
    have hg := hgood b x hb
    have hm : Mid s.v x := hg.at hpc
    have ⟨_, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ := hm
    refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl)
      (hcl.switch hm true true (fun _ => hn) (fun h => (by cases h))) ⟨?_, ?_⟩
    · exact ⟨m9, m12, hn, m5, fun _ => ⟨rfl, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩⟩
    · exact fun _ => hg.2 (by rw [hpc]; decide)
  | s7fail b x pn sd hb hpc h1 h2 =>
    have hm : Mid s.v x := (hgood b x hb).at hpc
    exact inv_failed (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.switch hm pn sd h1 h2)
  | s8 b x ok ap hb hpc =>
    have hg := hgood b x hb
    have ⟨_, hk, hn, hc, _⟩ := hg.at hpc
    have hto : x.to = s.v.rowTo := hg.2 (by rw [hpc]; decide)
    have hrec := hcl.record hn hc hto
    cases ok <;> cases ap <;>
      simp only [Bool.false_eq_true, Bool.or_false, Bool.or_true, ↓reduceIte]
    · exact inv_failed hone hb (fun _ => rfl) hcl
    · exact inv_failed (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) hrec
    · refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) hrec ⟨?_, fun _ => hto⟩
      exact ⟨rfl, fun _ => ⟨hn, hc⟩, fun h => (by rw [hk] at h; cases h)⟩
    · refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) hrec ⟨?_, fun _ => hto⟩
      exact ⟨rfl, fun _ => ⟨hn, hc⟩, fun h => (by rw [hk] at h; cases h)⟩
  | s9ok b x hb hpc hp =>
    have hg := hgood b x hb
    have hs : s.v.recCls = x.to ∧ Keep s.v x := hg.at hpc
    have hto : x.to = s.v.rowTo := hg.2 (by rw [hpc]; decide)
    refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.remove hs.2 hp) ⟨?_, ?_⟩
    · exact ⟨by show (s.v.removeOther x.keepNew).recCls = x.to; rw [removeOther_recCls]; exact hs.1,
        hs.2.remove⟩
    · exact fun _ => by show x.to = (s.v.removeOther x.keepNew).rowTo; rw [removeOther_rowTo]; exact hto
  | s9dropNew b x hb _ _ hp =>
    exact inv_failed (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.dropNew hp)
  | s9fail b x ap hb hpc =>
    have hs : s.v.recCls = x.to ∧ Keep s.v x := (hgood b x hb).at hpc
    split
    · rename_i hc
      have hp : s.v.primNew = x.keepNew := by simp at hc; exact hc.2
      exact inv_failed (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.remove hs.2 hp)
    · exact inv_failed hone hb (fun _ => rfl) hcl
  | s11ok b x hb hpc hv =>
    have hg := hgood b x hb
    have hs : s.v.recCls = x.to ∧ Keep s.v x := hg.at hpc
    refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.check hv) ⟨?_, ?_⟩
    · refine ⟨hv, hs.1, fun h => ?_⟩
      show (s.v.checked || x.keepNew) = true
      have h' : x.keepNew = true := h
      rw [h']; cases s.v.checked <;> rfl
    · exact fun _ => hg.2 (by rw [hpc]; decide)
  | s11stuck b x hb _ => exact inv_endRun hone hb (fun _ => rfl) hcl _
  | finish b x hb hpc =>
    have hg := hgood b x hb
    refine inv_goto hone hb (fun b => body_release _ _ _) hcl ⟨?_, ?_⟩
    · have := hg.at hpc; unfold Sit at this ⊢; exact this
    · exact fun _ => hg.2 (by rw [hpc]; decide)
  | s13 b x ok hb hpc =>
    have hg := hgood b x hb
    have ⟨hv, hr, hck⟩ : s.v.verified x ∧ s.v.recCls = x.to ∧ (x.keepNew = true → s.v.checked = true) :=
      hg.at hpc
    have hto : x.to = s.v.rowTo := hg.2 (by rw [hpc]; decide)
    split
    · rename_i hc
      obtain ⟨_, _, _, hrel⟩ := hc
      have hkn : x.keepNew = true := by
        cases hk : x.keepNew
        · have := (hv.2.2.2 hk).2.2.1; rw [hrel] at this; cases this
        · rfl
      have ⟨v1, v2, v3, _⟩ := hv
      have h3 := v3 hkn
      refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.discard hrel (hck hkn))
        ⟨?_, fun _ => hto⟩
      exact ⟨⟨v1, v2, fun _ => ⟨h3.1, fun h => (by cases h), h3.2.2⟩,
        fun h => (by rw [hkn] at h; cases h)⟩, hr, fun _ => hck hkn⟩
    · exact inv_goto hone hb (fun _ => rfl) hcl ⟨⟨hv, hr, hck⟩, fun _ => hto⟩
  | done b x hb hpc =>
    have hs : s.v.verified x ∧ s.v.recCls = x.to ∧ (x.keepNew = true → s.v.checked = true) :=
      (hgood b x hb).at hpc
    exact inv_endRun hone hb (fun b => by cases b <;> rfl) (hcl.settle hs.1 hs.2.1) _
  | recStuck b x hb _ => exact inv_endRun hone hb (fun _ => rfl) hcl _
  | recForward b x hb _ hset hprim =>
    refine inv_setBody hI hone hb ?_
    by_cases hr : s.v.recCls = s.v.rowTo
    · refine good_at (p := .s9) (by simp [hr]) ⟨hr, fun hpn => ?_, fun hpn => ?_⟩ (fun _ => rfl)
      · have hpn' : s.v.primNew = true := hpn
        simp only [View.primCls, hpn', ↓reduceIte] at hprim
        exact ⟨hcl.alive.1 hpn', hprim⟩
      · have hpn' : s.v.primNew = false := hpn
        simp only [View.primCls, hpn', Bool.false_eq_true, ↓reduceIte] at hprim
        exact ⟨(hcl.alive.2 hpn').1, (hcl.alive.2 hpn').2, hprim⟩
    · have hpn : s.v.primNew = true := by
        cases hpn : s.v.primNew
        · simp only [View.primCls, hpn, Bool.false_eq_true, ↓reduceIte] at hprim
          have hrow := hcl.oldRec (fun e => hr (by rw [← e, hprim]))
          simp only [View.rowTo, hrow] at hprim hr
          exact absurd trivial hr
        · rfl
      simp only [View.primCls, hpn, ↓reduceIte] at hprim
      exact good_at (p := .s8) (by simp [hr])
        ⟨hr, hpn, hcl.alive.1 hpn, hprim, fun h => (by cases h)⟩ (fun _ => rfl)
  | recBack b x c hb _ hset _ hne hrc hprim =>
    refine inv_setBody hI hone hb (good_at (p := .rbScale) rfl ⟨by rw [hrc], ?_, by rw [hrc]; exact hne⟩
      (fun _ => rfl))
    cases hpn : s.v.primNew
    · simp only [View.primCls, hpn, Bool.false_eq_true, ↓reduceIte] at hprim
      rw [hprim, hrc]
    · exfalso
      simp only [View.primCls, hpn, ↓reduceIte] at hprim
      have hnew := hcl.newOk (by rw [hcl.alive.1 hpn]; decide)
      have : s.v.rowTo = s.v.newCls := by simp [View.rowTo, hnew.2.2]
      exact hne (by rw [this, hprim])
  | rbScaleOk b x hb hpc hp hset =>
    have hg := hgood b x hb
    have ⟨h1, h2, h3⟩ : x.frm = some s.v.recCls ∧ s.v.oldCls = s.v.recCls ∧ s.v.recCls ≠ x.to :=
      hg.at hpc
    have hold := hcl.alive.2 hp
    refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.dropNew hp) ⟨?_, ?_⟩
    · exact ⟨hp, hset, rfl, hold.1, hold.2, h2.symm, by simp only [State.setV]; rw [h1, h2],
        by simp only [State.setV]; rw [h2]; exact h3⟩
    · exact fun _ => hg.2 (by rw [hpc]; decide)
  | rbScaleFail b x ap hb _ =>
    split
    · rename_i hc
      have hp : s.v.primNew = false := by simp at hc; exact hc.2
      exact inv_endRun hone hb (fun b => by cases b <;> rfl) (hcl.dropNew hp) _
    · exact inv_endRun hone hb (fun _ => rfl) hcl _
  | rbClass b x ok hb hpc =>
    have hg := hgood b x hb
    have hs : OnOld s.v x := hg.at hpc
    refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.unspec hs ok) ⟨?_, ?_⟩
    · exact hs
    · exact fun _ => hg.2 (by rw [hpc]; decide)
  | rbPv b x ok hb hpc =>
    have hg := hgood b x hb
    have hs : OnOld s.v x := hg.at hpc
    refine inv_goto (s' := s.setV _) hone hb (fun b => by cases b <;> rfl) (hcl.retain hs.2.2.1 _) ⟨?_, ?_⟩
    · exact hs
    · exact fun _ => hg.2 (by rw [hpc]; decide)
  | rbStatus b x hb _ => exact inv_endRun hone hb (fun b => body_release _ _ _) hcl _
  | failover hn hp hb =>
    exact ⟨hcl.failover hn hp hb, fun b y hy => (hgood b y hy).failover hn hp hb⟩

/-- The cluster's invariant holds in every reachable state. -/
theorem inv_reachable {G : Guards} {c : Cls} {e : Bool} {s : State} (h : Reachable G c e s) :
    Inv s := by
  induction h with
  | init => exact inv_init c e
  | step hr hst ih => exact ih.step (actInv_reachable hr) hst


/-! ## The rules that hold -/

/-- **The primary always has its data.** In every reachable state the primary is the new
instance, ready and streaming, or the old one, running on its bound volume: no step (a failed one,
a failover, a restart, a reconcile) leaves the database with a primary on nothing. -/
theorem primaryAlive_invariant {G : Guards} {c : Cls} {e : Bool} {s : State}
    (h : Reachable G c e s) : PrimaryAlive s.v :=
  (inv_reachable h).1.alive

/-- **Nothing is deleted before the new copy is the verified primary.** In every reachable state
the old volume is given up (released) only while the new instance is the primary and ready, and
deleted (S13, or a Delete policy) only after S11's checks passed with the new instance as the
settled primary and the old one removed. -/
theorem oldKeptUntilVerified_invariant {G : Guards} {c : Cls} {e : Bool} {s : State}
    (h : Reachable G c e s) : OldKeptUntilVerified s.v :=
  (inv_reachable h).1.kept

/-- **Encrypted stays encrypted, on record and in the cluster.** Once a database is on record in
the encrypted dataset, in every reachable state its record and its cluster's class stay the
encrypted dataset and any new instance is made there: the plan refuses a move off it, a rollback
goes back only to where the move came from, and S8 writes only the plan row's class. -/
theorem encKept_invariant {G : Guards} {c : Cls} {e : Bool} {s : State}
    (h : Reachable G c e s) : EncKept s.v :=
  (inv_reachable h).1.enc

/-- **A rollback has the database on its old storage.** In every reachable state a rollback past
its scale-down has one instance, the old one, settled, the primary, on its bound volume, on the
class on record, which is the class the move came from. -/
theorem failedLeavesOld_invariant {G : Guards} {c : Cls} {e : Bool} {s : State}
    (h : Reachable G c e s) : FailedLeavesOld s := by
  intro b x hb hpc
  have hg := (inv_reachable h).2 b x hb
  have hs := hg.1
  unfold Sit at hs
  rcases hpc with hpc | hpc | hpc <;> rw [hpc] at hs <;> exact hs

/-- **A finishing move matches its record.** In every reachable state a move from S12 on has
passed S11's checks (one instance, settled, the one that stays the primary, on the class moved to)
and the class on record is the class moved to. -/
theorem recordMatches_invariant {G : Guards} {c : Cls} {e : Bool} {s : State}
    (h : Reachable G c e s) : RecordMatches s := by
  intro b x hb hpc
  have hg := (inv_reachable h).2 b x hb
  have hs := hg.1
  unfold Sit at hs
  rcases hpc with hpc | hpc | hpc <;> rw [hpc] at hs <;> exact ⟨hs.1, hs.2.1⟩

/-- **A finished move leaves one instance on its record's class.** When a move's run finishes
(`done`), the cluster it leaves has one instance, the primary, settled, on its bound volume, on the
class on record, which is the class moved to. -/
theorem done_leavesOneInstance {G : Guards} {c : Cls} {e : Bool} {s : State}
    (h : Reachable G c e s) {b : Slot} {x : Body} (hb : s.body b = some x) (hpc : x.pc = .done) :
    let w := s.v.settle x.keepNew
    w.primNew = false ∧ w.settled = true ∧ w.newSt = .none ∧ w.oldPod = true ∧
      w.oldPv = .bound ∧ w.oldCls = w.recCls ∧ w.recCls = x.to := by
  have hs := ((inv_reachable h).2 b x hb).1
  unfold Sit at hs; rw [hpc] at hs
  obtain ⟨⟨v1, v2, v3, v4⟩, hr, _⟩ := hs
  cases hk : x.keepNew
  · have := v4 hk
    simp only [View.settle, Bool.false_eq_true, ↓reduceIte]
    rw [hk] at v2
    exact ⟨v2, v1, this.1, this.2.1, this.2.2.1, by rw [this.2.2.2, hr], hr⟩
  · have := v3 hk
    simp only [View.settle, ↓reduceIte]
    exact ⟨trivial, v1, trivial, trivial, trivial, by rw [this.2.2.2, hr], hr⟩

/-- **A rollback ends on the old storage, serving (with the fix).** When a rollback's last step
runs, the database is on its old storage as `failedLeavesOld_invariant` says, and the status it
writes is Active unless another change holds the database in maintenance. -/
theorem rollback_endsServing_fixed {c : Cls} {e : Bool} {s : State}
    (h : Reachable fixed c e s) {b : Slot} {x : Body} (hb : s.body b = some x) (hpc : x.pc = .rbStatus) :
    OnOld s.v x ∧ (endStatus fixed s = .active ∨ s.other = true) := by
  refine ⟨failedLeavesOld_invariant h b x hb (.inr (.inr hpc)), ?_⟩
  obtain ⟨_, _, h3⟩ := heldInv_reachable h
  unfold endStatus fixed
  cases hs : s.status <;> cases hd : s.held <;> simp_all

/-- **A rollback in the code always writes Active.** The code's rollback ends maintenance
whenever the status is maintenance: Active even over another change's maintenance
(`maintenanceHeld_breaks_atStart`, `maintenanceHeld_breaks_byRecovery`). -/
theorem rollback_endsActive_code (s : State) : endStatus code s = .active := by
  unfold endStatus code
  cases s.status <;> simp


/-! ## The data stays encrypted -/

/-- No plan row moves off the encrypted dataset. -/
def RowFrom (v : View) : Prop := ∀ a b, v.row = some (a, b) → a ≠ .enc

/-- Each step keeps plan rows off the encrypted dataset: only the plan writes one, and it refuses
a database on record there. -/
theorem RowFrom.step {G : Guards} {s t : State} (h : RowFrom s.v) (hst : Step G s t) :
    RowFrom t.v := by
  cases hst with
  | mvPlan j _ _ _ _ _ _ hplan =>
    obtain ⟨_, _, _, _, hneq, henc⟩ := hplan
    intro a b hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.1]
    exact fun e => henc ⟨e, fun e2 => hneq (by rw [e, e2])⟩
  | _ =>
    intro a b hr; apply h a b; revert hr
    sm_simp <;> (try unfold View.removeOther) <;> (try unfold View.settle) <;> (try split) <;>
      (try split) <;> simp_all

/-- Plan rows are off the encrypted dataset in every reachable state. -/
theorem rowFrom_reachable {G : Guards} {c : Cls} {e : Bool} {s : State} (h : Reachable G c e s) :
    RowFrom s.v := by
  induction h with
  | init => intro a b hr; simp [init] at hr
  | step _ hst ih => exact ih.step hst

/-- **A database whose standing copy is encrypted has its data and its record there.** In every
reachable state where the old instance (the one a finished move leaves, or the only one) is on
the encrypted dataset, the primary is on the encrypted dataset and so is the record. -/
theorem encData_invariant {G : Guards} {c : Cls} {e : Bool} {s : State} (h : Reachable G c e s)
    (ho : s.v.oldCls = .enc) : s.v.primCls = .enc ∧ s.v.recCls = .enc := by
  have hcl := (inv_reachable h).1
  have hrec : s.v.recCls = .enc := by
    cases hc : decide (s.v.oldCls = s.v.recCls)
    · have hne : s.v.oldCls ≠ s.v.recCls := by simpa using hc
      exact absurd ho (rowFrom_reachable h _ _ (hcl.oldRec hne))
    · have := of_decide_eq_true hc; rw [← this, ho]
  have hee := hcl.encIff.2 hrec
  refine ⟨?_, hrec⟩
  unfold View.primCls
  cases hp : s.v.primNew
  · exact ho
  · have hn := hcl.alive.1 hp
    exact (hcl.enc hee).2.2 (by rw [hn]; decide)

/-- **The standing copy, once encrypted, stays encrypted.** From any reachable state with the old
instance on the encrypted dataset, every step keeps it there: only a finished move replaces it,
with the new instance, which S11 checked is on the class moved to, which is the class on record. -/
theorem encData_step {G : Guards} {c : Cls} {e : Bool} {s t : State} (h : Reachable G c e s)
    (hst : Step G s t) (ho : s.v.oldCls = .enc) : t.v.oldCls = .enc := by
  cases hst with
  | done b x hb hpc =>
    have hs := ((inv_reachable h).2 b x hb).1
    unfold Sit at hs; rw [hpc] at hs
    obtain ⟨⟨_, _, v3, _⟩, hr, _⟩ := hs
    have hrec := (encData_invariant h ho).2
    sm_simp; unfold View.settle
    cases hk : x.keepNew
    · simpa using ho
    · simp only [↓reduceIte]; rw [(v3 hk).2.2.2, ← hr, hrec]
  | _ =>
    sm_simp <;> (try unfold View.removeOther) <;> (try split) <;> (try split) <;> simp_all

/-- **A database that starts encrypted stays encrypted.** In every state reachable from a
database on the encrypted dataset, its primary and its record are on the encrypted dataset. -/
theorem encStart_staysEnc {G : Guards} {e : Bool} {s : State} (h : Reachable G .enc e s) :
    s.v.primCls = .enc ∧ s.v.recCls = .enc := by
  have ho : s.v.oldCls = .enc := by
    induction h with
    | init => rfl
    | step hr hst ih => exact encData_step hr hst ih
  exact encData_invariant h ho

end ZektorVerified.Processes.StorageMove
