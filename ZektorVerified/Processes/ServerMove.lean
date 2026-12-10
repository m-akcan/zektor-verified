/-!
# Server moves

One Postgres database moved by an admin from its server (the source) to another (the target)
(`ServerMoveService`, backend 3.73.4, commit `b8bbc2b`). The servers are separate k3s clusters, so
the copy is recovered on the target from the database's own archive, after the original has been
stopped, its last WAL archived and the original hibernated. It is read from the code; the
backend's TLA+ model `verification/server-move/` takes the liveness this one leaves out.

It keeps what Zektor has on record apart from what runs:
* on record: the status, the server (`ServerId`: the source or the target), `CapacityHeld`, the
  class (`ContainerConfig.StorageClass`), the move's reservation of the target
  (`CapacityReservation`, tagged with its action), each server's counter, and the actions
  (`InstanceServerMove`);
* what runs: the original on the source (running, hibernated, gone), the copy on the target (none,
  recovering, ready: verified complete) with its class, the edge route (none, the source, the
  target), whether the copy has taken writes, and whether the target's encryption is ready.

The steps, after the code:
* `request`: `EnqueueMoveAsync` makes a Running action and queues the job. Its own check is left
  out: it only refuses more.
* `refuse`, `start`: `MoveJobAsync`'s `CheckAsync` (any other Running action on the database, the
  status, the server, an encrypted database onto a target whose encryption isn't ready) and
  `ReserveTargetAsync` (`Reservations.SetAsync`: a row of this action, or of an action no longer
  running, is kept and books nothing again). Every other check is abstracted: a job may always be
  refused.
* `stop…` to `finish…`: the move. `stop`: `EnsureRoomAsync`, then `TrySet` Active → Maintenance.
  `clear`: `ClearRoute`. `archive`: clients terminated, checkpoint, last WAL switched and archived.
  `hib`: hibernation. `deploy`: the old copy deleted, the restore manifest (its class from
  `PoolClasses.ForMovedAsync`) deployed. `verify`: ready, then `VerifyCompleteAsync`. `still`:
  `StillAsync` Maintenance. `route`: `SetRoute`, `SetEndpointRoutes`, then the stage is Routed.
  `record`: `RecordMoveAsync`. `delOrig`: the original deleted (best effort). `finish`.
* `pb…`: `PutBackAsync`, by stage, for a failure before the route moves or after a deletion.
* `cut`: a restart; Hangfire runs the job again, from its check.
* `delReq`, `delJob`: a deletion (by the customer or by dunning, also under maintenance) and its
  job (`InstanceDeletion`: frees the share of the server on record while `CapacityHeld`, gives back
  every reservation but a running move's, deletes the cluster on the server on record, clears the
  route), one step.
* `flip`: the target's encryption becomes ready or stops being. `write`: a client writes through
  the route to the copy.
-/

namespace ZektorVerified.Processes.ServerMove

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

/-- A database's status. -/
inductive St
  | active
  | maintenance
  | deleting
  | deleted
  | error
  deriving DecidableEq, Repr

/-- An action's status. -/
inductive ASt
  | running
  | success
  | failure
  deriving DecidableEq, Repr

/-- The original on the source. -/
inductive Src
  | running
  | hibernated
  | none
  deriving DecidableEq, Repr

/-- The copy on the target: none, recovering, or ready and checked complete. -/
inductive Cp
  | none
  | recovering
  | ready
  deriving DecidableEq, Repr

/-- Where the edge routes the database. -/
inductive Rt
  | none
  | src
  | tgt
  deriving DecidableEq, Repr

/-- How far a run got, as the code's `Stage`. -/
inductive Stage
  | reserved
  | stopped
  | hibernated
  | recovering
  | routed
  deriving DecidableEq, Repr

/-- A stage's place in the order. -/
def Stage.rank : Stage → Nat
  | .reserved => 0
  | .stopped => 1
  | .hibernated => 2
  | .recovering => 3
  | .routed => 4

/-- Where a run is. -/
inductive Pc
  | stop | clear | archive | hib | deploy | verify | still | route | record | delOrig | finish
  | pbRead | pbCopy | pbWake | pbRoute | pbClear | pbRelease | pbStatus
  deriving DecidableEq, Repr

/-- A job's run: its action, where it is, its stage, and whether its put-back found the database
deleted. -/
structure Body where
  act : Nat
  pc : Pc
  stage : Stage
  gone : Bool
  deriving DecidableEq, Repr

/-- What the code does where versions differ. `keepEnc`: an encrypted database's copy stays
encrypted (`ForMovedAsync`, backend #439). `routedEarly`: the stage is Routed as soon as the
route points at the target (proposed). -/
structure Guards where
  keepEnc : Bool
  routedEarly : Bool

/-- The code before backend #439. -/
def before439 : Guards := ⟨false, false⟩

/-- The code (3.73.4). -/
def code : Guards := ⟨true, false⟩

/-- The code with the stage set to Routed as soon as the route points at the target. -/
def fixed : Guards := ⟨true, true⟩

/-- One database and its move. -/
structure State where
  status : St
  rowT : Bool
  held : Bool
  recCls : Cls
  src : Src
  cp : Cp
  cpCls : Cls
  route : Rt
  resv : Option Nat
  usedS : Int
  usedT : Int
  ready : Bool
  served : Bool
  acts : Nat → ASt
  n : Nat
  q : Nat → Bool
  run : Option Body

/-- The class a pooled volume gets on the target (`PoolClasses.ForNodeAsync`). -/
def forNode (ready : Bool) : Cls := if ready then .enc else .plain

/-- The copy's class (`PoolClasses.ForMovedAsync`): off the pool stays off it; with `keepEnc`,
encrypted stays encrypted; otherwise the target's class. -/
def moved (G : Guards) (c : Cls) (ready : Bool) : Cls :=
  if c = .loc ∨ (G.keepEnc = true ∧ c = .enc) then c else forNode ready

/-- A run moves on to `p`. -/
def State.goto (s : State) (x : Body) (p : Pc) : State := { s with run := some { x with pc := p } }

/-- A run fails into its put-back. -/
def State.toPb (s : State) (x : Body) : State := s.goto x .pbRead

/-- A run ends, its action with `a`. -/
def State.endRun (s : State) (x : Body) (a : ASt) : State :=
  { s with run := none, acts := upd s.acts x.act a }

/-- The put-back gives back this move's reservation, or one of an action no longer running
(`Reservations.SetAsync(…, [])`). -/
def State.release (s : State) (x : Body) : State :=
  match s.resv with
  | some j => if j = x.act ∨ s.acts j ≠ .running then { s with resv := none, usedT := s.usedT - 1 } else s
  | none => s

/-- The deletion job frees the share of the server on record while `CapacityHeld`. -/
def State.freeRow (s : State) : State :=
  if s.held then
    (if s.rowT then { s with usedT := s.usedT - 1, held := false }
     else { s with usedS := s.usedS - 1, held := false })
  else s

/-- The deletion job gives back every reservation but a running move's (`ReleaseAllAsync`). -/
def State.releaseAll (s : State) : State :=
  match s.resv with
  | some j => if s.acts j = .running then s else { s with resv := none, usedT := s.usedT - 1 }
  | none => s

/-- The deletion job deletes the cluster on the server on record. -/
def State.dropRow (s : State) : State :=
  if s.rowT then { s with cp := .none } else { s with src := .none }

/-- The deletion job. -/
def State.delJob (s : State) : State :=
  { s.freeRow.releaseAll.dropRow with route := .none, status := .deleted }

/-- The status a put-back's end writes: Active over the maintenance its run set, nothing else. -/
def State.backStatus (s : State) (x : Body) (to : St) : St :=
  if 1 ≤ x.stage.rank ∧ s.status = .maintenance then to else s.status

/-- A database of class `c` on the source, Active, its share booked there; the target's
encryption ready or not; no action yet. -/
def init (c : Cls) (ready : Bool) : State where
  status := .active
  rowT := false
  held := true
  recCls := c
  src := .running
  cp := .none
  cpCls := c
  route := .src
  resv := none
  usedS := 1
  usedT := 0
  ready := ready
  served := false
  acts := fun _ => .success
  n := 0
  q := fun _ => false
  run := none

/-- One step of the code, or of what happens around it. -/
inductive Step (G : Guards) : State → State → Prop
  /- Requests and jobs. -/
  | request {s : State} :
      Step G s { s with n := s.n + 1, acts := upd s.acts s.n .running, q := upd s.q s.n true }
  | refuse {s : State} (j : Nat) : s.q j = true →
      Step G s { s with q := upd s.q j false, acts := upd s.acts j .failure }
  | start {s : State} (j : Nat) : s.q j = true → s.status = .active →
      (∀ k, k < s.n → k ≠ j → s.acts k ≠ .running) → s.rowT = false →
      (s.recCls = .enc → s.ready = true) → (∀ k, s.resv = some k → k = j ∨ s.acts k ≠ .running) →
      Step G s { s with
        q := upd s.q j false
        run := some (Body.mk j .stop .reserved false)
        resv := some j
        usedT := if s.resv = none then s.usedT + 1 else s.usedT }
  | cut {s : State} (x : Body) : s.run = some x →
      Step G s { s with run := none, q := upd s.q x.act true }
  /- The move. -/
  | stopOk {s : State} (x : Body) : s.run = some x → x.pc = .stop → s.status = .active →
      Step G s { s with status := .maintenance, run := some { x with pc := .clear, stage := .stopped } }
  | stopFail {s : State} (x : Body) : s.run = some x → x.pc = .stop → Step G s (s.toPb x)
  | clearOk {s : State} (x : Body) : s.run = some x → x.pc = .clear →
      Step G s { s with route := .none, run := some { x with pc := .archive } }
  | clearFail {s : State} (x : Body) (applied : Bool) : s.run = some x → x.pc = .clear →
      Step G s { s with route := if applied then .none else s.route, run := some { x with pc := .pbRead } }
  | archiveOk {s : State} (x : Body) : s.run = some x → x.pc = .archive → Step G s (s.goto x .hib)
  | archiveFail {s : State} (x : Body) : s.run = some x → x.pc = .archive → Step G s (s.toPb x)
  | hibOk {s : State} (x : Body) : s.run = some x → x.pc = .hib → s.src ≠ .none →
      Step G s { s with src := .hibernated, run := some { x with pc := .deploy, stage := .hibernated } }
  | hibFail {s : State} (x : Body) (applied : Bool) : s.run = some x → x.pc = .hib →
      Step G s { s with
          src := if applied ∧ s.src = .running then .hibernated else s.src
          run := some { x with pc := .pbRead, stage := .hibernated } }
  | deployOk {s : State} (x : Body) : s.run = some x → x.pc = .deploy →
      Step G s { s with
          cp := .recovering
          cpCls := moved G s.recCls s.ready
          run := some { x with pc := .verify, stage := .recovering } }
  | deployFail {s : State} (x : Body) (applied : Bool) : s.run = some x → x.pc = .deploy →
      Step G s { s with
          cp := if applied then .recovering else .none
          cpCls := moved G s.recCls s.ready
          run := some { x with pc := .pbRead, stage := .recovering } }
  | verifyOk {s : State} (x : Body) : s.run = some x → x.pc = .verify → s.cp = .recovering →
      (s.cpCls = .enc → s.ready = true) →
      Step G s { s with cp := .ready, run := some { x with pc := .still } }
  | verifyFail {s : State} (x : Body) : s.run = some x → x.pc = .verify → Step G s (s.toPb x)
  | stillOk {s : State} (x : Body) : s.run = some x → x.pc = .still → s.status = .maintenance →
      Step G s (s.goto x .route)
  | stillFail {s : State} (x : Body) : s.run = some x → x.pc = .still → s.status ≠ .maintenance →
      Step G s (s.toPb x)
  | routeOk {s : State} (x : Body) : s.run = some x → x.pc = .route →
      Step G s { s with route := .tgt, run := some { x with pc := .record, stage := .routed } }
  /- `SetRoute` done, `SetEndpointRoutes` fails: in the code the stage is still Recovering, so the
  put-back runs; routed early, the job ends as a half-finished move. -/
  | routeHalf {s : State} (x : Body) : s.run = some x → x.pc = .route →
      Step G s (if G.routedEarly then ({ s with route := .tgt }).endRun x .failure
        else { s with route := .tgt, run := some { x with pc := .pbRead } })
  | record {s : State} (x : Body) : s.run = some x → x.pc = .record → s.status = .maintenance →
      Step G s { s with
          status := .active
          usedS := s.usedS - 1
          resv := none
          rowT := true
          recCls := s.cpCls
          run := some { x with pc := .delOrig } }
  | recordGone {s : State} (x : Body) : s.run = some x → x.pc = .record →
      (s.status = .deleting ∨ s.status = .deleted) → Step G s (s.toPb x)
  | recordOther {s : State} (x : Body) : s.run = some x → x.pc = .record →
      s.status ≠ .maintenance → s.status ≠ .deleting → s.status ≠ .deleted →
      Step G s (s.endRun x .failure)
  | recordFail {s : State} (x : Body) : s.run = some x → x.pc = .record →
      Step G s (s.endRun x .failure)
  | delOrigOk {s : State} (x : Body) : s.run = some x → x.pc = .delOrig →
      Step G s { s with src := .none, run := some { x with pc := .finish } }
  | delOrigFail {s : State} (x : Body) : s.run = some x → x.pc = .delOrig →
      Step G s (s.goto x .finish)
  | finish {s : State} (x : Body) : s.run = some x → x.pc = .finish →
      Step G s (s.endRun x .success)
  | finishFail {s : State} (x : Body) : s.run = some x → x.pc = .finish →
      Step G s (s.endRun x .failure)
  /- The put-back. -/
  | pbRead {s : State} (x : Body) : s.run = some x → x.pc = .pbRead →
      Step G s { s with
          run := some { x with pc := .pbCopy, gone := decide (s.status = .deleting ∨ s.status = .deleted) } }
  | pbCopy {s : State} (x : Body) : s.run = some x → x.pc = .pbCopy →
      Step G s { s with cp := if 3 ≤ x.stage.rank then .none else s.cp, run := some { x with pc := .pbWake } }
  | pbWake {s : State} (x : Body) : s.run = some x → x.pc = .pbWake →
      (2 ≤ x.stage.rank ∧ x.gone = false → s.src ≠ .none) →
      Step G s { s with
          src := if 2 ≤ x.stage.rank ∧ x.gone = false then .running else s.src
          run := some { x with pc := .pbRoute } }
  | pbRoute {s : State} (x : Body) : s.run = some x → x.pc = .pbRoute →
      Step G s { s with
          route := if 1 ≤ x.stage.rank ∧ x.gone = false then .src else s.route
          run := some { x with pc := .pbClear } }
  | pbClear {s : State} (x : Body) : s.run = some x → x.pc = .pbClear →
      Step G s { s with
          route := if 4 ≤ x.stage.rank ∧ x.gone = true then .none else s.route
          run := some { x with pc := .pbRelease } }
  | pbRelease {s : State} (x : Body) : s.run = some x → x.pc = .pbRelease →
      Step G s ((s.release x).goto x .pbStatus)
  | pbStatus {s : State} (x : Body) : s.run = some x → x.pc = .pbStatus →
      Step G s ({ s with status := s.backStatus x .active }.endRun x .failure)
  | pbFail {s : State} (x : Body) : s.run = some x →
      (x.pc = .pbCopy ∨ x.pc = .pbWake ∨ x.pc = .pbRoute ∨ x.pc = .pbClear ∨ x.pc = .pbRelease ∨
        x.pc = .pbStatus) →
      Step G s ({ s with status := s.backStatus x .error }.endRun x .failure)
  /- Around the move. -/
  | delReq {s : State} : s.status ≠ .deleting → s.status ≠ .deleted →
      Step G s { s with status := .deleting }
  | delJob {s : State} : s.status = .deleting → Step G s s.delJob
  | flip {s : State} : Step G s { s with ready := !s.ready }
  | write {s : State} : s.route = .tgt → s.cp = .ready → Step G s { s with served := true }

/-- The states reachable from a database of class `c` with the target's encryption `ready` or
not. -/
inductive Reachable (G : Guards) (c : Cls) (ready : Bool) : State → Prop
  | init : Reachable G c ready (init c ready)
  | step {s t : State} : Reachable G c ready s → Step G s t → Reachable G c ready t


/-! ## Where the code breaks a rule -/

/-- The states a state leads to. -/
inductive After (G : Guards) (s : State) : State → Prop
  | refl : After G s s
  | step {t u : State} : After G s t → Step G t u → After G s u

/-- A deleted database with no run stays as it is: no step starts a run on it, and no step
touches its copy, its reservation, its counters or its route. -/
theorem deleted_step {G : Guards} {s t : State} (h : s.status = .deleted) (hr : s.run = none)
    (hst : Step G s t) : t.status = .deleted ∧ t.run = none ∧ t.resv = s.resv ∧ t.cp = s.cp ∧
      t.usedT = s.usedT ∧ t.route = s.route := by
  cases hst <;> simp_all

/-- **A deleted database with no run stays as it is, for good.** -/
theorem deleted_staysAsIs {G : Guards} {s t : State} (h : s.status = .deleted) (hr : s.run = none)
    (ha : After G s t) : t.status = .deleted ∧ t.run = none ∧ t.resv = s.resv ∧ t.cp = s.cp ∧
      t.usedT = s.usedT ∧ t.route = s.route := by
  induction ha with
  | refl => exact ⟨h, hr, rfl, rfl, rfl, rfl⟩
  | step _ hst ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := deleted_step h1 h2 hst
    exact ⟨k1, k2, k3.trans h3, k4.trans h4, k5.trans h5, k6.trans h6⟩

/-- No action but the first is Running after one request. -/
theorem first_only {s : State} (h : s.n = 1) : ∀ k, k < s.n → k ≠ 0 → s.acts k ≠ .running := by
  intro k hk hne; omega

/-- **Before #439, an encrypted database could move onto plaintext (timing only).** The check
accepts the move while the target's encryption is ready; it stops being ready; the copy is made
with the target's class then, the plain pool, checked, routed and recorded. Thirteen steps. Since
#439 (`ForMovedAsync`) an encrypted database's copy stays encrypted: on a target that isn't ready
it doesn't come up and the move is put back (`encStays`). -/
theorem encLost_before439 :
    ∃ s, Reachable before439 .enc true s ∧ s.recCls = .plain ∧ s.cp = .ready ∧
      s.status = .active ∧ s.rowT = true := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
    (.step .init
    Step.request)
    (Step.start 0 rfl rfl (first_only rfl) rfl (fun _ => rfl) (fun _ h => by cases h)))
    Step.flip)
    (Step.stopOk _ rfl rfl rfl))
    (Step.clearOk _ rfl rfl))
    (Step.archiveOk _ rfl rfl))
    (Step.hibOk _ rfl rfl (by decide)))
    (Step.deployOk _ rfl rfl))
    (Step.verifyOk _ rfl rfl rfl (by decide)))
    (Step.stillOk _ rfl rfl rfl))
    (Step.routeOk _ rfl rfl))
    (Step.record _ rfl rfl rfl))
    (Step.delOrigOk _ rfl rfl), rfl, rfl, rfl, rfl⟩

/-- **Writes to the copy can be lost when the route moves half way (the code; timing only).**
`SetRoute` points the edge at the copy, ready and promoted; `SetEndpointRoutes` fails. The stage
is still Recovering, so the put-back runs: it deletes the copy, with every write a client made
through the new route meanwhile, and wakes the original. Thirteen steps. Setting the stage to
Routed as soon as `SetRoute` returns makes this a half-finished move instead, the copy kept
(`copyKept_fixed`). -/
theorem servedCopyDeleted_byPutBack :
    ∃ s, Reachable code .plain true s ∧ s.served = true ∧ s.cp = .none ∧
      s.status = .maintenance := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
    (.step .init
    Step.request)
    (Step.start 0 rfl rfl (first_only rfl) rfl (fun h => by cases h) (fun _ h => by cases h)))
    (Step.stopOk _ rfl rfl rfl))
    (Step.clearOk _ rfl rfl))
    (Step.archiveOk _ rfl rfl))
    (Step.hibOk _ rfl rfl (by decide)))
    (Step.deployOk _ rfl rfl))
    (Step.verifyOk _ rfl rfl rfl (fun _ => rfl)))
    (Step.stillOk _ rfl rfl rfl))
    (Step.routeHalf _ rfl rfl))
    (Step.write rfl rfl))
    (Step.pbRead _ rfl rfl))
    (Step.pbCopy _ rfl rfl), rfl, rfl, rfl⟩

/-- **A restart mid-move leaves the database down (by design; timing only).** The job is cut off
after the original was hibernated; Hangfire runs it again, its check finds the database under
maintenance and refuses, and the move ends failed: no route, the original asleep, no job coming.
The push asks for a hand. Eight steps. -/
theorem cutOff_leavesDown :
    ∃ s, Reachable code .plain true s ∧ s.status = .maintenance ∧ s.route = .none ∧
      s.src = .hibernated ∧ s.run = none ∧ (∀ j, s.q j = false) ∧ s.acts 0 = .failure := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step .init
    Step.request)
    (Step.start 0 rfl rfl (first_only rfl) rfl (fun h => by cases h) (fun _ h => by cases h)))
    (Step.stopOk _ rfl rfl rfl))
    (Step.clearOk _ rfl rfl))
    (Step.archiveOk _ rfl rfl))
    (Step.hibOk _ rfl rfl (by decide)))
    (Step.cut _ rfl))
    (Step.refuse 0 rfl), rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j; by_cases h : j = 0 <;> simp [upd, h, init, State.goto]

/-- **A copy can outlive its database with nothing booked for it (the code; timing only).** A
restart after the copy was deployed, the run again refused, then a deletion (dunning deletes
under maintenance too): the deletion job frees the source, gives back the target's reservation
(its action no longer runs) and deletes the cluster on the server on record, the source. The copy
keeps running on the target, booked nowhere, and nothing removes it (`deleted_staysAsIs`). Eleven
steps. -/
theorem orphanCopy_afterDeletion :
    ∃ s, Reachable code .plain true s ∧ s.status = .deleted ∧ s.cp = .recovering ∧
      s.usedT = 0 ∧ s.resv = none ∧ s.run = none := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step .init
    Step.request)
    (Step.start 0 rfl rfl (first_only rfl) rfl (fun h => by cases h) (fun _ h => by cases h)))
    (Step.stopOk _ rfl rfl rfl))
    (Step.clearOk _ rfl rfl))
    (Step.archiveOk _ rfl rfl))
    (Step.hibOk _ rfl rfl (by decide)))
    (Step.deployOk _ rfl rfl))
    (Step.cut _ rfl))
    (Step.refuse 0 rfl))
    (Step.delReq (by decide) (by decide)))
    (Step.delJob rfl), rfl, rfl, rfl, rfl, rfl⟩

/-- **The same with the deletion first: the copy and its reservation stay for good (the code;
timing only).** Cut off after the deploy, the database deleted while the move's action still
runs (its reservation is the move's to give back), then the job's re-run refused: the copy runs
on the target and the target's share stays booked for a deleted database, for good
(`deleted_staysAsIs`). Eleven steps. -/
theorem reservationKept_afterDeletion :
    ∃ s, Reachable code .plain true s ∧ s.status = .deleted ∧ s.cp = .recovering ∧
      s.usedT = 1 ∧ s.resv = some 0 ∧ s.run = none := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step .init
    Step.request)
    (Step.start 0 rfl rfl (first_only rfl) rfl (fun h => by cases h) (fun _ h => by cases h)))
    (Step.stopOk _ rfl rfl rfl))
    (Step.clearOk _ rfl rfl))
    (Step.archiveOk _ rfl rfl))
    (Step.hibOk _ rfl rfl (by decide)))
    (Step.deployOk _ rfl rfl))
    (Step.cut _ rfl))
    (Step.delReq (by decide) (by decide)))
    (Step.delJob rfl))
    (Step.refuse 0 rfl), rfl, rfl, rfl, rfl, rfl⟩

/-- **A put-back can route a deleted database (the code; timing only).** The put-back reads the
database as not deleted; a deletion lands; the put-back then routes the database to the source
again. The route points at a deleted database, for good. Thirteen steps. -/
theorem routeToDeleted :
    ∃ s, Reachable code .plain true s ∧ s.status = .deleted ∧ s.route = .src ∧ s.run = none := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
    (.step .init
    Step.request)
    (Step.start 0 rfl rfl (first_only rfl) rfl (fun h => by cases h) (fun _ h => by cases h)))
    (Step.stopOk _ rfl rfl rfl))
    (Step.clearFail _ true rfl rfl))
    (Step.pbRead _ rfl rfl))
    (Step.delReq (by decide) (by decide)))
    (Step.delJob rfl))
    (Step.pbCopy _ rfl rfl))
    (Step.pbWake _ rfl rfl (by decide)))
    (Step.pbRoute _ rfl rfl))
    (Step.pbClear _ rfl rfl))
    (Step.pbRelease _ rfl rfl))
    (Step.pbStatus _ rfl rfl), rfl, rfl, rfl⟩


/-! ## The rules -/

/-- Not being deleted: no deletion asked for. -/
def Live (s : State) : Prop := s.status ≠ .deleting ∧ s.status ≠ .deleted

/-- Each server's counter is the database's share there, exactly: the share of the server on
record while `CapacityHeld`, and the target's reservation. Nothing booked twice, nothing freed
twice. -/
def CapExact (s : State) : Prop :=
  s.usedS = (if s.held = true ∧ s.rowT = false then 1 else 0) ∧
    s.usedT = (if s.held = true ∧ s.rowT = true then 1 else 0) + (if s.resv.isSome then 1 else 0)

/-- Never both missing: until the database is deleted, the server on record is booked, and so is
the target while a copy is on it. -/
def NeverBothMissing (s : State) : Prop :=
  s.status ≠ .deleted → (s.rowT = false → 1 ≤ s.usedS) ∧ (s.rowT = true → 1 ≤ s.usedT) ∧
    (s.cp ≠ .none → 1 ≤ s.usedT)

/-- The source is freed only after the move: until the database is deleted, a source with nothing
booked means the record names the target, whose copy is ready and routed. -/
def SourceFreedAfter (s : State) : Prop :=
  s.status ≠ .deleted → s.usedS = 0 → s.rowT = true ∧ s.cp = .ready ∧ s.route = .tgt

/-- The original is deleted only after the move: until the database is deleted, an original gone
means the record names the target, whose copy is ready and routed. -/
def OldKept (s : State) : Prop :=
  s.status ≠ .deleted → s.src = .none → s.rowT = true ∧ s.cp = .ready ∧ s.route = .tgt

/-- The copy is kept once it may hold data the original doesn't: until a deletion, a copy that is
routed to, has taken writes, or is on record is ready. -/
def CopyKept (s : State) : Prop :=
  Live s → (s.rowT = true ∨ s.route = .tgt ∨ s.served = true) → s.cp = .ready

/-- Encrypted stays encrypted: a database on record as encrypted has any copy encrypted. -/
def EncKept (s : State) : Prop := s.recCls = .enc → s.cp ≠ .none → s.cpCls = .enc

/-! ## The invariant -/

/-- Where the put-back is: `k` counts its steps done (0 at `pbRead` and `pbCopy`, 5 at
`pbStatus`). -/
def PB (G : Guards) (s : State) (x : Body) (k : Nat) : Prop :=
  s.rowT = false ∧ (k ≤ 4 → s.resv = some x.act) ∧ (k = 5 → s.resv = none) ∧
    (x.stage.rank < 1 → s.status ≠ .maintenance) ∧ (x.stage.rank < 3 → s.cp = .none) ∧
    (s.status ≠ .deleted → x.stage.rank < 2 → s.src = .running) ∧
    (s.status ≠ .deleted → x.stage.rank < 1 → s.route = .src) ∧
    (G.routedEarly = true → s.route = .tgt → s.status = .deleting ∨ s.status = .deleted) ∧
    (1 ≤ x.stage.rank → s.status ≠ .active) ∧
    (G.routedEarly = true → s.served = true → s.status = .deleting ∨ s.status = .deleted) ∧
    (1 ≤ k → s.cp = .none) ∧ (2 ≤ k → s.status ≠ .deleted → x.gone = false → s.src = .running) ∧
    (3 ≤ k → s.status ≠ .deleted → x.gone = false → s.route = .src)

/-- What holds where a run is. -/
def Sit (G : Guards) (s : State) (x : Body) : Prop :=
  (x.gone = true → s.status = .deleting ∨ s.status = .deleted) ∧
  match x.pc with
  | .stop => x.stage = .reserved ∧ s.route ≠ .tgt ∧ (G.routedEarly = true → s.served = true → s.status = .deleting ∨ s.status = .deleted) ∧ s.status ≠ .maintenance ∧ s.rowT = false ∧
      s.resv = some x.act ∧ s.cp = .none ∧ (s.status ≠ .deleted → s.src = .running ∧ s.route = .src)
  | .clear => s.status ≠ .active ∧ s.route ≠ .tgt ∧ (G.routedEarly = true → s.served = true → s.status = .deleting ∨ s.status = .deleted) ∧ x.stage = .stopped ∧ s.rowT = false ∧ s.resv = some x.act ∧ s.cp = .none ∧
      (s.status ≠ .deleted → s.src = .running ∧ s.route = .src)
  | .archive => s.status ≠ .active ∧ s.route ≠ .tgt ∧ (G.routedEarly = true → s.served = true → s.status = .deleting ∨ s.status = .deleted) ∧ x.stage = .stopped ∧ s.rowT = false ∧ s.resv = some x.act ∧ s.cp = .none ∧
      (s.status ≠ .deleted → s.src = .running ∧ s.route = .none)
  | .hib => s.status ≠ .active ∧ s.route ≠ .tgt ∧ (G.routedEarly = true → s.served = true → s.status = .deleting ∨ s.status = .deleted) ∧ x.stage = .stopped ∧ s.rowT = false ∧ s.resv = some x.act ∧ s.cp = .none ∧
      (s.status ≠ .deleted → s.src = .running ∧ s.route = .none)
  | .deploy => s.status ≠ .active ∧ s.route ≠ .tgt ∧ (G.routedEarly = true → s.served = true → s.status = .deleting ∨ s.status = .deleted) ∧ x.stage = .hibernated ∧ s.rowT = false ∧ s.resv = some x.act ∧ s.cp = .none ∧
      (s.status ≠ .deleted → s.src = .hibernated ∧ s.route = .none)
  | .verify => s.status ≠ .active ∧ s.route ≠ .tgt ∧ (G.routedEarly = true → s.served = true → s.status = .deleting ∨ s.status = .deleted) ∧ x.stage = .recovering ∧ s.rowT = false ∧ s.resv = some x.act ∧
      s.cp = .recovering ∧ (s.status ≠ .deleted → s.src = .hibernated ∧ s.route = .none)
  | .still => s.status ≠ .active ∧ s.route ≠ .tgt ∧ (G.routedEarly = true → s.served = true → s.status = .deleting ∨ s.status = .deleted) ∧ x.stage = .recovering ∧ s.rowT = false ∧ s.resv = some x.act ∧ s.cp = .ready ∧
      (s.status ≠ .deleted → s.src = .hibernated ∧ s.route = .none)
  | .route => s.status ≠ .active ∧ s.route ≠ .tgt ∧ (G.routedEarly = true → s.served = true → s.status = .deleting ∨ s.status = .deleted) ∧ x.stage = .recovering ∧ s.rowT = false ∧ s.resv = some x.act ∧ s.cp = .ready ∧
      (s.status ≠ .deleted → s.src = .hibernated ∧ s.route = .none)
  | .record => s.status ≠ .active ∧ x.stage = .routed ∧ s.rowT = false ∧ s.resv = some x.act ∧ s.cp = .ready ∧
      (s.status ≠ .deleted → s.src = .hibernated ∧ s.route = .tgt)
  | .delOrig => s.recCls = s.cpCls ∧ x.stage = .routed ∧ s.rowT = true ∧ s.resv = none ∧ s.status ≠ .maintenance ∧
      (s.status ≠ .deleted → s.cp = .ready ∧ s.route = .tgt)
  | .finish => s.recCls = s.cpCls ∧ x.stage = .routed ∧ s.rowT = true ∧ s.resv = none ∧ s.status ≠ .maintenance ∧
      (s.status ≠ .deleted → s.cp = .ready ∧ s.route = .tgt)
  | .pbRead => PB G s x 0
  | .pbCopy => PB G s x 0
  | .pbWake => PB G s x 1
  | .pbRoute => PB G s x 2
  | .pbClear => PB G s x 3
  | .pbRelease => PB G s x 4
  | .pbStatus => PB G s x 5

/-- What holds in every reachable state. -/
structure Inv (G : Guards) (c : Cls) (s : State) : Prop where
  runAct : ∀ x, s.run = some x → x.act < s.n ∧ s.acts x.act = .running ∧ s.q x.act = false
  queued : ∀ j, s.q j = true → j < s.n ∧ s.acts j = .running
  cap : CapExact s
  held : s.held = false → s.status = .deleted
  noErr : ∀ x, s.run = some x → s.status ≠ .error
  idle : s.status = .active → s.rowT = false → s.src = .running ∧ s.route = .src ∧ s.cp = .none
  moved : s.rowT = true → s.status ≠ .deleted → s.cp = .ready ∧ s.route = .tgt
  oldKept : s.status ≠ .deleted → s.rowT = false → s.src ≠ .none
  recInit : s.rowT = false → s.recCls = c
  tgtBooked : s.status ≠ .deleted → s.cp ≠ .none → s.resv.isSome = true ∨ s.rowT = true
  enc : G.keepEnc = true → EncKept s
  early : G.routedEarly = true → s.route = .tgt →
    s.cp = .ready ∨ s.status = .deleting ∨ s.status = .deleted
  served : G.routedEarly = true → s.served = true →
    (s.cp = .ready ∧ s.route = .tgt) ∨ s.status = .deleting ∨ s.status = .deleted
  sit : ∀ x, s.run = some x → Sit G s x

/-- The invariant holds at the start. -/
theorem inv_init (G : Guards) (c : Cls) (r : Bool) : Inv G c (init c r) := by
  constructor <;> simp [init, CapExact, EncKept]

set_option linter.unusedSimpArgs false in
/-- What the deletion job leaves of the fields a run's situation reads. -/
theorem delJob_fields (s : State) :
    s.delJob.run = s.run ∧ s.delJob.rowT = s.rowT ∧ s.delJob.recCls = s.recCls ∧
      s.delJob.cpCls = s.cpCls ∧ (s.rowT = false → s.delJob.cp = s.cp) ∧
      s.delJob.status = .deleted ∧ s.delJob.route = .none ∧ (s.resv = none → s.delJob.resv = none) ∧
      (∀ k, s.resv = some k → s.acts k = .running → s.delJob.resv = some k) := by
  unfold State.delJob State.dropRow State.releaseAll State.freeRow
  cases hh : s.held <;> cases hr : s.rowT <;> cases hv : s.resv <;> simp only [hh, hr, hv] <;>
    (repeat' split) <;> simp_all

/-- A run's situation survives the deletion: what it says outside a deletion is vacuous then. -/
theorem sit_deleted {G : Guards} {s t : State} {x : Body} (hs : Sit G s x)
    (h1 : t.rowT = s.rowT) (h2 : t.recCls = s.recCls) (h3 : t.cpCls = s.cpCls)
    (h4 : s.rowT = false → t.cp = s.cp) (h5 : t.status = .deleted) (h6 : t.route = .none)
    (h7 : s.resv = none → t.resv = none) (h8 : s.resv = some x.act → t.resv = some x.act) :
    Sit G t x := by
  unfold Sit at hs ⊢
  refine ⟨fun _ => .inr h5, ?_⟩
  have h := hs.2
  cases hpc : x.pc <;> rw [hpc] at h <;> (try unfold PB at h ⊢) <;> simp only [h5, h6] <;> simp_all

/-- The deletion job keeps every run's situation. -/
theorem sit_delJob {G : Guards} {s : State} {x : Body} (hs : Sit G s x)
    (ha : s.acts x.act = .running) : Sit G s.delJob x :=
  have ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩ := delJob_fields s
  sit_deleted hs h1 h2 h3 h4 h5 h6 h7 (fun h => h8 _ h ha)

/-- Closes a step's case of the invariant by rewriting. -/
macro "sv_auto" : tactic => `(tactic| (constructor <;> intros <;> (try simp_all [CapExact, EncKept, Sit, PB, State.goto, State.toPb, State.endRun, State.release, State.delJob, State.freeRow, State.releaseAll, State.dropRow, State.backStatus, upd, moved, forNode, Stage.rank]) <;>
  (try subst_vars) <;> (try simp_all [CapExact, EncKept, Sit, PB, State.goto, State.toPb, State.endRun, State.release, State.delJob, State.freeRow, State.releaseAll, State.dropRow, State.backStatus, upd, moved, forNode, Stage.rank]) <;> (try (repeat' split)) <;>
  (try simp_all [CapExact, EncKept, Sit, PB, State.goto, State.toPb, State.endRun, State.release, State.delJob, State.freeRow, State.releaseAll, State.dropRow, State.backStatus, upd, moved, forNode, Stage.rank])))

/-- `sv_auto` without the split into the invariant's fields. -/
macro "sv_rest" : tactic => `(tactic| (intros <;> (try simp_all [CapExact, EncKept, Sit, PB, State.goto, State.toPb, State.endRun, State.release, State.delJob, State.freeRow, State.releaseAll, State.dropRow, State.backStatus, upd, moved, forNode, Stage.rank]) <;>
  (try subst_vars) <;> (try simp_all [CapExact, EncKept, Sit, PB, State.goto, State.toPb, State.endRun, State.release, State.delJob, State.freeRow, State.releaseAll, State.dropRow, State.backStatus, upd, moved, forNode, Stage.rank]) <;> (try (repeat' split)) <;>
  (try simp_all [CapExact, EncKept, Sit, PB, State.goto, State.toPb, State.endRun, State.release, State.delJob, State.freeRow, State.releaseAll, State.dropRow, State.backStatus, upd, moved, forNode, Stage.rank])))

set_option maxHeartbeats 0 in
/-- Each step keeps the invariant. -/
theorem Inv.step {G : Guards} {c : Cls} {s t : State} (hI : Inv G c s) (hst : Step G s t) :
    Inv G c t := by
  have ⟨hra, hq, hcap, hheld, hnoe, hidle, hmov, hold, hrec, htb, henc, hearly, hserv, hsit⟩ := hI
  clear hI
  unfold CapExact at hcap
  cases hst with
  | stopOk x hx hpc _ =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | stopFail x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | clearOk x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | clearFail x ap hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    cases ap <;> sv_auto
  | archiveOk x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | archiveFail x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | hibOk x hx hpc _ =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | hibFail x ap hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    cases ap <;> sv_auto
  | deployOk x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | deployFail x ap hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    cases ap <;> sv_auto
  | verifyOk x hx hpc _ _ =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | verifyFail x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | stillOk x hx hpc _ =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | stillFail x hx hpc _ =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | routeOk x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | routeHalf x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    rcases Bool.eq_false_or_eq_true G.routedEarly with hG | hG <;>
      simp only [hG, Bool.false_eq_true, ↓reduceIte] <;> sv_auto
  | record x hx hpc _ =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | recordGone x hx hpc _ =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | recordOther x hx hpc _ _ _ =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | recordFail x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | delOrigOk x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | delOrigFail x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | finish x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | finishFail x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | pbRead x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    sv_auto
  | pbCopy x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    have hg := (hsit x hx).1
    have hp : PB G s x 0 := by have h := hsit x hx; unfold Sit at h; rw [hpc] at h; exact h.2
    unfold PB at hp
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hp
    simp only [Sit, hpc] at hs
    have hcp : (if 3 ≤ x.stage.rank then Cp.none else s.cp) = .none := by
      split
      · rfl
      · next hc => exact p5 (Nat.lt_of_not_le hc)
    constructor
    case sit =>
      intro y hy
      injection hy with hy
      subst hy
      show _ ∧ PB G _ _ 1
      refine ⟨hg, ?_⟩
      unfold PB
      exact ⟨p1, fun _ => p2 (by decide), fun h => absurd h (by decide), p4, fun _ => hcp, p6, p7, p8,
        p9, p10, fun _ => hcp, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    all_goals sv_rest
  | pbWake x hx hpc _ =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    have hg := (hsit x hx).1
    have hp : PB G s x 1 := by have h := hsit x hx; unfold Sit at h; rw [hpc] at h; exact h.2
    unfold PB at hp
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hp
    simp only [Sit, hpc] at hs
    have hsrc : s.status ≠ .deleted → (x.stage.rank < 2 ∨ x.gone = false) →
        (if 2 ≤ x.stage.rank ∧ x.gone = false then Src.running else s.src) = .running := by
      intro hd hc'
      split
      · rfl
      · next hc =>
        refine p6 hd (Nat.lt_of_not_le fun h2 => ?_)
        rcases hc' with hc' | hc'
        · omega
        · exact hc ⟨h2, hc'⟩
    constructor
    case sit =>
      intro y hy
      injection hy with hy
      subst hy
      show _ ∧ PB G _ _ 2
      refine ⟨hg, ?_⟩
      unfold PB
      exact ⟨p1, fun _ => p2 (by decide), fun h => absurd h (by decide), p4, p5,
        fun hd hr => hsrc hd (.inl hr), p7, p8, p9, p10, fun _ => p11 (by decide),
        fun _ hd hg' => hsrc hd (.inr hg'), fun h => absurd h (by decide)⟩
    case oldKept =>
      intro hd _
      show (if 2 ≤ x.stage.rank ∧ x.gone = false then Src.running else s.src) ≠ .none
      split
      · intro h; cases h
      · exact hold hd p1
    all_goals sv_rest
  | pbRoute x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    have hg := (hsit x hx).1
    have hp : PB G s x 2 := by have h := hsit x hx; unfold Sit at h; rw [hpc] at h; exact h.2
    unfold PB at hp
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hp
    simp only [Sit, hpc] at hs
    have hrt : s.status ≠ .deleted → (x.stage.rank < 1 ∨ x.gone = false) →
        (if 1 ≤ x.stage.rank ∧ x.gone = false then Rt.src else s.route) = .src := by
      intro hd hc'
      split
      · rfl
      · next hc =>
        refine p7 hd (Nat.lt_of_not_le fun h2 => ?_)
        rcases hc' with hc' | hc'
        · omega
        · exact hc ⟨h2, hc'⟩
    have hte : G.routedEarly = true →
        (if 1 ≤ x.stage.rank ∧ x.gone = false then Rt.src else s.route) = .tgt →
        s.status = .deleting ∨ s.status = .deleted := by
      intro he h
      split at h
      · cases h
      · exact p8 he h
    constructor
    case sit =>
      intro y hy
      injection hy with hy
      subst hy
      show _ ∧ PB G _ _ 3
      refine ⟨hg, ?_⟩
      unfold PB
      exact ⟨p1, fun _ => p2 (by decide), fun h => absurd h (by decide), p4, p5, p6,
        fun hd hr => hrt hd (.inl hr), hte, p9, p10, fun _ => p11 (by decide),
        fun _ => p12 (by decide), fun _ hd hg' => hrt hd (.inr hg')⟩
    all_goals sv_rest
  | pbClear x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    by_cases hc : 4 ≤ x.stage.rank ∧ x.gone = true <;> simp only [hc, ↓reduceIte] <;> sv_auto
  | pbRelease x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    have hr : s.resv = some x.act := by simp only [PB] at hs; exact hs.2.2.1 (by decide)
    have hrel : s.release x = { s with resv := none, usedT := s.usedT - 1 } := by
      simp [State.release, hr]
    rw [State.goto, hrel]
    sv_auto
  | pbStatus x hx hpc =>
    have hs := hsit x hx; have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    simp only [Sit, hpc] at hs
    by_cases hc : 1 ≤ x.stage.rank ∧ s.status = .maintenance <;>
      simp only [State.backStatus, hc, ↓reduceIte] <;> sv_auto
  | pbFail x hx hpc =>
    have ha := hra x hx
    have hne : ∀ j, s.q j = true → j ≠ x.act := fun j hj h => by rw [h, ha.2.2] at hj; cases hj
    by_cases hc : 1 ≤ x.stage.rank ∧ s.status = .maintenance <;>
      simp only [State.backStatus, hc, ↓reduceIte] <;> sv_auto
  | cut x hx =>
    have ha := hra x hx
    constructor
    case queued =>
      intro j hj
      simp only [upd] at hj
      split at hj
      · subst_vars; exact ⟨ha.1, ha.2.1⟩
      · exact hq j hj
    all_goals sv_rest
  | start j hj hst hk hr he hres => sv_auto
  | request =>
    constructor
    case runAct =>
      intro y hy
      have h := hra y hy
      have hne : y.act ≠ s.n := by omega
      exact ⟨by show y.act < s.n + 1; omega, by simp [upd, hne, h.2.1], by simp [upd, hne, h.2.2]⟩
    case queued =>
      intro j hj
      show j < s.n + 1 ∧ upd s.acts s.n .running j = .running
      change upd s.q s.n true j = true at hj
      by_cases e : j = s.n
      · subst e; exact ⟨by omega, by simp [upd]⟩
      · simp only [upd, e, ↓reduceIte] at hj ⊢
        exact ⟨by have := (hq j hj).1; omega, (hq j hj).2⟩
    all_goals sv_rest
  | refuse j hj =>
    constructor
    case runAct =>
      intro y hy
      have h := hra y hy
      have hne : y.act ≠ j := fun e => by rw [e] at h; rw [h.2.2] at hj; cases hj
      exact ⟨h.1, by simp [upd, hne, h.2.1], by simp [upd, hne, h.2.2]⟩
    all_goals sv_rest
  | delReq h1 h2 => sv_auto
  | delJob h1 =>
    constructor
    case sit =>
      intro y hy
      have hy' : s.run = some y := (delJob_fields s).1 ▸ hy
      exact sit_delJob (hsit y hy') (hra y hy').2.1
    all_goals sv_rest
  | flip => sv_auto
  | write h1 h2 =>
    constructor
    case sit =>
      intro y hy
      have hs := hsit y hy
      unfold Sit at hs ⊢
      refine ⟨hs.1, ?_⟩
      have h := hs.2
      cases hpc : y.pc <;> rw [hpc] at h <;> first
        | exact absurd h1 h.2.1
        | exact h
        | (unfold PB at h ⊢
           obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11, a12, a13⟩ := h
           exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun he _ => a8 he h1, a11, a12, a13⟩)
    all_goals sv_rest

/-- The invariant holds in every reachable state. -/
theorem inv_reachable {G : Guards} {c : Cls} {r : Bool} {s : State} (h : Reachable G c r s) :
    Inv G c s := by
  induction h with
  | init => exact inv_init G c r
  | step _ hst ih => exact ih.step hst

/-- Until the database is deleted, its share stays held (`CapacityHeld`). -/
theorem held_of_live {G : Guards} {c : Cls} {s : State} (hI : Inv G c s) (hd : s.status ≠ .deleted) :
    s.held = true := by
  cases hx : s.held
  · exact absurd (hI.held hx) hd
  · rfl

/-! ## The rules that hold -/

/-- **One move at a time.** In every reachable state, a job whose check passes (no other action
of the database Running) finds no run under way: two moves of one database never run at once,
also when two requests race and both make an action, or a cut-off run's job comes again. -/
theorem oneMove {G : Guards} {c : Cls} {r : Bool} {s : State} (h : Reachable G c r s) {j : Nat}
    (hj : s.q j = true) (hk : ∀ k, k < s.n → k ≠ j → s.acts k ≠ .running) : s.run = none := by
  cases hr : s.run with
  | none => rfl
  | some x =>
    obtain ⟨h1, h2, h3⟩ := (inv_reachable h).runAct x hr
    have hne : x.act ≠ j := fun e => by rw [e, hj] at h3; cases h3
    exact absurd h2 (hk _ h1 hne)

/-- **Capacity is exact.** In every reachable state each server's counter is the database's share
there: the server on record's while `CapacityHeld`, and the target's reservation. A share is
never booked twice or freed twice, through failures, restarts, re-runs and deletions. -/
theorem capExact_invariant {G : Guards} {c : Cls} {r : Bool} {s : State}
    (h : Reachable G c r s) : CapExact s :=
  (inv_reachable h).cap

/-- **Never both missing.** Until the database is deleted, the server on record is booked, and so
is the target while a copy is on it: the target is booked before the copy is made, and the
source freed only in the save that puts the target on record. -/
theorem neverBothMissing_invariant {G : Guards} {c : Cls} {r : Bool} {s : State}
    (h : Reachable G c r s) : NeverBothMissing s := by
  have hI := inv_reachable h
  intro hd
  have hh := held_of_live hI hd
  obtain ⟨h1, h2⟩ := hI.cap
  refine ⟨fun hr => ?_, fun hr => ?_, fun hc => ?_⟩
  · rw [h1]; simp [hh, hr]
  · rw [h2]; simp only [hh, hr, and_self, ↓reduceIte]; split <;> omega
  · rw [h2]
    rcases hI.tgtBooked hd hc with hb | hb
    · simp only [hb, ↓reduceIte]; split <;> omega
    · simp only [hh, hb, and_self, ↓reduceIte]; split <;> omega

/-- **The source is freed only after the move.** Until the database is deleted, nothing booked
on the source means the record names the target, and the copy there is ready and routed. -/
theorem sourceFreedAfter_invariant {G : Guards} {c : Cls} {r : Bool} {s : State}
    (h : Reachable G c r s) : SourceFreedAfter s := by
  have hI := inv_reachable h
  intro hd h0
  have hh := held_of_live hI hd
  have hr : s.rowT = true := by
    cases hx : s.rowT
    · have := hI.cap.1; simp [hh, hx, h0] at this
    · rfl
  exact ⟨hr, hI.moved hr hd⟩

/-- **The original is deleted only after the move.** Until the database is deleted, an original
gone means the record names the target, and the copy there is ready and routed: the original is
deleted after the copy was checked complete, routed to and put on record. -/
theorem oldKept_invariant {G : Guards} {c : Cls} {r : Bool} {s : State}
    (h : Reachable G c r s) : OldKept s := by
  have hI := inv_reachable h
  intro hd hs
  have hr : s.rowT = true := by
    cases hx : s.rowT
    · exact absurd hs (hI.oldKept hd hx)
    · rfl
  exact ⟨hr, hI.moved hr hd⟩

/-- **The copy is kept once it may hold data, with the stage Routed as soon as the route
moves.** Until a deletion, a copy that is on record, routed to, or has taken writes is ready: no
put-back deletes it. (The code sets Routed only after `SetEndpointRoutes`; see
`servedCopyDeleted_byPutBack`.) -/
theorem copyKept_fixed {c : Cls} {r : Bool} {s : State} (h : Reachable fixed c r s) :
    CopyKept s := by
  have hI := inv_reachable h
  intro ⟨hd1, hd2⟩ hc
  rcases hc with hc | hc | hc
  · exact (hI.moved hc hd2).1
  · rcases hI.early rfl hc with he | he | he
    · exact he
    · exact absurd he hd1
    · exact absurd he hd2
  · rcases hI.served rfl hc with he | he | he
    · exact he.1
    · exact absurd he hd1
    · exact absurd he hd2

/-- **An encrypted database's copy is encrypted (since #439).** In every reachable state a
database on record as encrypted has any copy on the target encrypted. -/
theorem encKept_invariant {G : Guards} {c : Cls} {r : Bool} {s : State} (hk : G.keepEnc = true)
    (h : Reachable G c r s) : EncKept s :=
  (inv_reachable h).enc hk

/-- From a database on the encrypted dataset, the record keeps saying encrypted (since #439). -/
theorem encRec {G : Guards} {r : Bool} {s : State} (hk : G.keepEnc = true)
    (h : Reachable G .enc r s) : s.recCls = .enc := by
  induction h with
  | init => rfl
  | step hr hst ih =>
    cases hst with
    | record x hx hpc _ =>
      have hI := inv_reachable hr
      have hp := hI.sit x hx
      unfold Sit at hp
      rw [hpc] at hp
      exact hI.enc hk ih (by rw [hp.2.2.2.2.2.1]; decide)
    | delJob _ => exact ((delJob_fields _).2.2.1).trans ih
    | pbRelease x _ _ =>
      show (State.goto (State.release _ x) x _).recCls = _
      unfold State.goto State.release
      split
      · split <;> exact ih
      · exact ih
    | routeHalf x _ _ => split <;> exact ih
    | _ => exact ih

/-- **An encrypted database stays encrypted (since #439).** From a database on the encrypted
dataset, every reachable state has it on record as encrypted and any copy encrypted, whatever
the target's encryption does meanwhile. -/
theorem encStays {G : Guards} {r : Bool} {s : State} (hk : G.keepEnc = true)
    (h : Reachable G .enc r s) : s.recCls = .enc ∧ (s.cp ≠ .none → s.cpCls = .enc) :=
  ⟨encRec hk h, (inv_reachable h).enc hk (encRec hk h)⟩

/-- **A put-back leaves the database on its source, on record as such.** When a put-back that
found the database not deleted reaches its end and no deletion has landed since, the original
runs, no copy is left, the route is the source's, the record names the source with the class it
had, the target's reservation is given back, and the status it writes is Active (or Deleting,
if a deletion was asked for meanwhile). -/
theorem putBack_leavesOld {G : Guards} {c : Cls} {r : Bool} {s : State} (h : Reachable G c r s)
    {x : Body} (hx : s.run = some x) (hpc : x.pc = .pbStatus) (hg : x.gone = false)
    (hd : s.status ≠ .deleted) :
    s.src = .running ∧ s.cp = .none ∧ s.route = .src ∧ s.rowT = false ∧ s.recCls = c ∧
      s.resv = none ∧ (s.backStatus x .active = .active ∨ s.backStatus x .active = .deleting) := by
  have hI := inv_reachable h
  have hp : PB G s x 5 := by
    have h' := hI.sit x hx
    unfold Sit at h'
    rw [hpc] at h'
    exact h'.2
  unfold PB at hp
  obtain ⟨h1, _, h3, h4, _, _, _, _, _, _, h9, h10, h11⟩ := hp
  have he := hI.noErr x hx
  refine ⟨h10 (by decide) hd hg, h9 (by decide), h11 (by decide) hd hg, h1, hI.recInit h1,
    h3 rfl, ?_⟩
  unfold State.backStatus
  split
  · exact .inl rfl
  · next hc =>
    cases hst : s.status
    · exact .inl rfl
    · exact absurd ⟨Nat.le_of_not_lt fun hlt => h4 hlt hst, hst⟩ hc
    · exact .inr rfl
    · exact absurd hst hd
    · exact absurd hst he

/-- **A finished move matches its record.** While a move that recorded itself is deleting the
original or finishing, and the database isn't deleted: the record names the target with the
copy's class, the copy is ready and routed, the reservation is ended, the source holds nothing
and the target the plan's share, and the status is Active (or Deleting). -/
theorem recordMatches {G : Guards} {c : Cls} {r : Bool} {s : State} (h : Reachable G c r s)
    {x : Body} (hx : s.run = some x) (hpc : x.pc = .delOrig ∨ x.pc = .finish)
    (hd : s.status ≠ .deleted) :
    s.rowT = true ∧ s.recCls = s.cpCls ∧ s.cp = .ready ∧ s.route = .tgt ∧ s.resv = none ∧
      s.usedS = 0 ∧ s.usedT = 1 ∧ (s.status = .active ∨ s.status = .deleting) := by
  have hI := inv_reachable h
  have hh := held_of_live hI hd
  have he := hI.noErr x hx
  have ⟨c1, c2⟩ := hI.cap
  have hp : s.recCls = s.cpCls ∧ x.stage = .routed ∧ s.rowT = true ∧ s.resv = none ∧
      s.status ≠ .maintenance ∧ (s.status ≠ .deleted → s.cp = .ready ∧ s.route = .tgt) := by
    have h' := hI.sit x hx
    unfold Sit at h'
    rcases hpc with hpc | hpc <;> rw [hpc] at h' <;> exact h'.2
  obtain ⟨h1, _, h2, h3, h4, h5⟩ := hp
  refine ⟨h2, h1, (h5 hd).1, (h5 hd).2, h3, by simp [c1, hh, h2], by simp [c2, hh, h2, h3], ?_⟩
  cases hst : s.status
  · exact .inl rfl
  · exact absurd hst h4
  · exact .inr rfl
  · exact absurd hst hd
  · exact absurd hst he

end ZektorVerified.Processes.ServerMove
