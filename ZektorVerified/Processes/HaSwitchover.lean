/-!
# HA databases: placement, capacity, switchover and deletion

High-availability databases (three copies, one per node of an HA cluster) beside ordinary ones,
from the order to the deletion, with HA nodes failing one at a time. This follows the backend's
TLA+ model `verification/ha-switchover/HaSwitchover.tla`, with the code's capacity and status
fixes. It keeps what Zektor has on record apart from what runs:
* on record: the status, `CapacityHeld`, the pool and `ServerId`, what each node can still sell,
  and the proxy route;
* what runs: each database's pods, the node of its primary, and which nodes are up.

Every HA database takes all three nodes of the cluster, so the three nodes' capacity moves
together: `avail .ha` stands for each of them, `avail .ord` for the ordinary node. A unit is one
database's share.

TLC checks two databases and one node failing at a time. Here there are `n` databases, any number,
each HA or not, with any capacities.

The code has moved on since the TLA+ model. Where they differ, this model follows the code
(commit `61ea5f3`):
* Placement and booking are one step: `PlaceAndBookAsync` writes the booking only while each node
  still has room (`AppDbContext.MustFit`), and places again otherwise. The TLA+ model books later,
  from a read.
* With no room, `ERROR` is written only over `CREATING` (`JobStatus.TrySetAsync`); a database
  deleted meanwhile gets a teardown queued. The TLA+ model writes `ERROR` whatever the status.
* A job that finds the database deleted when it starts does nothing.
* The deletion job's release of the capacity is saved on its own. When a failing provisioning
  gave the share back first, the save fails and the deletion goes on to `DELETED`. The TLA+
  model runs the deletion job again.
* Between routing and its final save, a provisioning can find the database deleted after all.
  The route is then left for the queued teardown to clear.

The backend code each step models:

* `order`: `InstanceService.CreateInstance` saves `CREATING` and queues the job.
* `skip`: `ProvisionInstanceAsync` finds it deleted before it ran.
* `placeBooks`, `placeRefused`: `PlaceAndBookAsync`, and its failure in the job's catch.
* `deployOk`, `startFails`, `startFailsDeleted`: the strategy's `ProvisionAsync`, and a failure:
  - `GiveBackCapacityAsync` deletes what it deployed (`TearDownAsync`, `torn`) before the capacity
    goes back;
  - deleted meanwhile, `LeaveToOthersAsync` instead.
* `routes`, `leaves`: `JobStatus.StillAsync`, then `ProxyService.SetRoute` to every copy's node.
* `saves`, `savesLeaves`: `TrySetAsync(CREATING → ACTIVE)` in the final save, or
  `LeaveToOthersAsync`.
* `deleteRequest`: `InstanceDeletion.DeleteInstanceById`.
* `delLoad`, `delSave`: `TearDownInstanceAsync`. It loads the instance, clears the route and
  deletes the cluster. It frees the capacity only if `CapacityHeld` was set and still is, then
  writes `DELETED`.
* `queuedTeardown`: a teardown a provisioning queued, once the first deletion job has ended.
* `nodeFails`, `nodeRecovers`, `promote`: an HA node; CNPG promotes a copy on a node that is up.
* `tick`: a few seconds pass. CNPG's promise is assumed, not checked: a primary within `k` ticks.
* `checkHa`: `HaMonitorService.CheckAsync` moves `ServerId` to the primary's node.
-/

namespace ZektorVerified.Processes.HaSwitchover

/-- Overwrite one entry of a map indexed by `Nat`. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun k => if k = i then v else f k

/-- Reading the entry just written gives the value written. -/
@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by
  simp [upd]

/-- Reading another entry after a write gives the old value. -/
theorem upd_other {α : Type} (f : Nat → α) {i k : Nat} (v : α) (h : k ≠ i) : upd f i v k = f k := by
  simp [upd, h]

/-- A node: the three of the HA cluster, and the ordinary one. -/
inductive Node
  | h1
  | h2
  | h3
  | o1
  deriving DecidableEq, Repr

/-- Where a database's copies go: nowhere yet, the HA nodes, or the ordinary node. -/
inductive Pool
  | none
  | ha
  | ord
  deriving DecidableEq, Repr

/-- The nodes of a pool. -/
def nodesOf : Pool → Node → Bool
  | .ha, .h1 => true
  | .ha, .h2 => true
  | .ha, .h3 => true
  | .ord, .o1 => true
  | _, _ => false

/-- The node placement records as `ServerId`: the first copy's. -/
def firstNode : Pool → Node
  | .ord => .o1
  | _ => .h1

/-- An instance's status. -/
inductive St
  | none
  | creating
  | active
  | error
  | deleting
  | deleted
  deriving DecidableEq, Repr

/-- Where the provisioning job is. -/
inductive Prov
  | idle
  | place
  | start
  | deployed
  | routed
  deriving DecidableEq, Repr

/-- Where the deletion job is. -/
inductive Del
  | idle
  | load
  | teardown
  | done
  deriving DecidableEq, Repr

/-- One database: its record, what runs, and its jobs. -/
structure Db where
  st : St
  held : Bool
  pool : Pool
  serverId : Option Node
  route : Node → Bool
  running : Node → Bool
  /-- A deletion job marked it deleted. -/
  gone : Bool
  prov : Prov
  del : Del
  /-- `CapacityHeld` as the deletion job loaded it. -/
  dheld : Bool
  /-- The pool as the deletion job loaded it (`none`: no server, nothing to delete). -/
  dpool : Pool
  /-- A provisioning that found it deleted queued a teardown. -/
  queued : Bool
  primary : Option Node
  /-- Ticks writes have waited for a primary. -/
  blocked : Nat

/-- A database before its order. -/
def Db.empty : Db where
  st := .none
  held := false
  pool := .none
  serverId := none
  route := fun _ => false
  running := fun _ => false
  gone := false
  prov := .idle
  del := .idle
  dheld := false
  dpool := .none
  queued := false
  primary := none
  blocked := 0

/-- Some node of `r` is up. -/
def anyUp (r u : Node → Bool) : Bool :=
  (r .h1 && u .h1) || (r .h2 && u .h2) || (r .h3 && u .h3) || (r .o1 && u .o1)

/-- Some pod runs. -/
def nonempty (r : Node → Bool) : Bool := r .h1 || r .h2 || r .h3 || r .o1

/-- An active database with pods. -/
def serving (b : Db) : Bool := b.st == .active && nonempty b.running

/-- A write reaches the primary: it is up, and the route reaches a node that is up (any node's
NodePort forwards to the primary pod wherever it runs). -/
def reachable (u : Node → Bool) (b : Db) : Bool :=
  match b.primary with
  | some x => u x && anyUp b.route u
  | none => false

/-- The parameters: how many databases, which are HA, what each pool can sell, and CNPG's promise
in ticks. -/
structure Params where
  n : Nat
  ha : Nat → Bool
  cap : Pool → Int
  k : Nat

/-- The pool a database is ordered for. -/
def Params.poolFor (P : Params) (d : Nat) : Pool := if P.ha d then .ha else .ord

/-- The state: every database, what each pool can still sell, and which nodes are up. -/
structure State where
  dbs : Nat → Db
  avail : Pool → Int
  up : Node → Bool

/-- Nothing ordered, every node up. -/
def init (P : Params) : State where
  dbs := fun _ => Db.empty
  avail := P.cap
  up := fun _ => true

/-- Replace one database. -/
def setDb (s : State) (d : Nat) (b : Db) : State := { s with dbs := upd s.dbs d b }

/-- Add `v` to what pool `p` can sell. -/
def addAvail (a : Pool → Int) (p : Pool) (v : Int) : Pool → Int :=
  fun q => if q = p then a q + v else a q

/-- One step of the system. -/
inductive Step (P : Params) : State → State → Prop
  | order {s : State} (d : Nat) : d < P.n → (s.dbs d).st = .none →
      Step P s (setDb s d { s.dbs d with st := .creating, prov := .place })
  | skip {s : State} (d : Nat) : d < P.n → (s.dbs d).prov = .place →
      ((s.dbs d).st = .deleting ∨ (s.dbs d).st = .deleted) →
      Step P s (setDb s d { s.dbs d with prov := .idle })
  | placeBooks {s : State} (d : Nat) : d < P.n → (s.dbs d).prov = .place →
      1 ≤ s.avail (P.poolFor d) →
      Step P s { setDb s d { s.dbs d with
          pool := P.poolFor d
          serverId := some (firstNode (P.poolFor d))
          held := true
          prov := .start } with
        avail := addAvail s.avail (P.poolFor d) (-1) }
  | placeRefused {s : State} (d : Nat) : d < P.n → (s.dbs d).prov = .place →
      s.avail (P.poolFor d) < 1 →
      Step P s (setDb s d { s.dbs d with
        st := if (s.dbs d).st = .creating then .error else (s.dbs d).st
        queued := (s.dbs d).queued || decide ((s.dbs d).st ≠ .creating)
        prov := .idle })
  | deployOk {s : State} (d : Nat) (x : Node) : d < P.n → (s.dbs d).prov = .start →
      nodesOf (s.dbs d).pool x = true → s.up x = true →
      Step P s (setDb s d { s.dbs d with
        running := nodesOf (s.dbs d).pool
        primary := some x
        prov := .deployed })
  | startFails {s : State} (d : Nat) (landed torn : Bool) : d < P.n → (s.dbs d).prov = .start →
      (s.dbs d).st = .creating →
      Step P s { setDb s d { s.dbs d with
          running := if torn then (fun _ => false)
            else if landed then nodesOf (s.dbs d).pool else (s.dbs d).running
          primary := if torn then none
            else if landed && !P.ha d then some .o1 else (s.dbs d).primary
          held := if torn then false else (s.dbs d).held
          st := .error
          prov := .idle } with
        avail := addAvail s.avail (s.dbs d).pool (if torn && (s.dbs d).held then 1 else 0) }
  | startFailsDeleted {s : State} (d : Nat) (landed torn : Bool) : d < P.n →
      (s.dbs d).prov = .start → (s.dbs d).st ≠ .creating →
      Step P s (setDb s d { s.dbs d with
        running := if torn && (s.dbs d).st == .deleted then (fun _ => false)
          else if landed then nodesOf (s.dbs d).pool else (s.dbs d).running
        primary := if torn && (s.dbs d).st == .deleted then none
          else if landed && !P.ha d then some .o1 else (s.dbs d).primary
        queued := true
        prov := .idle })
  | routes {s : State} (d : Nat) : d < P.n → (s.dbs d).prov = .deployed →
      (s.dbs d).st = .creating →
      Step P s (setDb s d { s.dbs d with route := nodesOf (s.dbs d).pool, prov := .routed })
  | leaves {s : State} (d : Nat) (torn : Bool) : d < P.n → (s.dbs d).prov = .deployed →
      (s.dbs d).st ≠ .creating →
      Step P s (setDb s d { s.dbs d with
        running := if torn then (fun _ => false) else (s.dbs d).running
        primary := if torn then none else (s.dbs d).primary
        queued := true
        prov := .idle })
  | saves {s : State} (d : Nat) : d < P.n → (s.dbs d).prov = .routed → (s.dbs d).st = .creating →
      Step P s (setDb s d { s.dbs d with st := .active, prov := .idle })
  | savesLeaves {s : State} (d : Nat) (torn : Bool) : d < P.n → (s.dbs d).prov = .routed →
      (s.dbs d).st ≠ .creating →
      Step P s (setDb s d { s.dbs d with
        running := if torn then (fun _ => false) else (s.dbs d).running
        primary := if torn then none else (s.dbs d).primary
        queued := true
        prov := .idle })
  | deleteRequest {s : State} (d : Nat) : d < P.n →
      ((s.dbs d).st = .creating ∨ (s.dbs d).st = .active ∨ (s.dbs d).st = .error) →
      (s.dbs d).del = .idle →
      Step P s (setDb s d { s.dbs d with st := .deleting, del := .load })
  | delLoad {s : State} (d : Nat) : d < P.n → (s.dbs d).del = .load →
      Step P s (setDb s d { s.dbs d with
        dheld := (s.dbs d).held
        dpool := (s.dbs d).pool
        del := .teardown })
  | delSave {s : State} (d : Nat) : d < P.n → (s.dbs d).del = .teardown →
      Step P s { setDb s d { s.dbs d with
          route := fun _ => false
          running := if (s.dbs d).dpool = .none then (s.dbs d).running else (fun _ => false)
          primary := if (s.dbs d).dpool = .none then (s.dbs d).primary else none
          held := if (s.dbs d).dpool ≠ .none && (s.dbs d).dheld then false else (s.dbs d).held
          st := .deleted
          gone := true
          del := .done } with
        avail := addAvail s.avail (s.dbs d).dpool
          (if (s.dbs d).dpool ≠ .none && (s.dbs d).dheld && (s.dbs d).held then 1 else 0) }
  | queuedTeardown {s : State} (d : Nat) : d < P.n → (s.dbs d).queued = true →
      (s.dbs d).del = .done →
      Step P s (setDb s d { s.dbs d with del := .load, queued := false })
  | promote {s : State} (d : Nat) (x : Node) : d < P.n → P.ha d = true →
      (s.dbs d).primary = none → (s.dbs d).running x = true → s.up x = true →
      Step P s (setDb s d { s.dbs d with
        primary := some x
        blocked := if anyUp (s.dbs d).route s.up then 0 else (s.dbs d).blocked })
  | nodeFails {s : State} (x : Node) : x ≠ .o1 → (∀ y, s.up y = true) →
      Step P s { s with
        up := fun y => if y = x then false else s.up y
        dbs := fun d => { s.dbs d with
          primary := if (s.dbs d).primary = some x then none else (s.dbs d).primary } }
  | nodeRecovers {s : State} (x : Node) : s.up x = false →
      Step P s { s with up := fun y => if y = x then true else s.up y }
  | tick {s : State} :
      (∀ d, serving (s.dbs d) = true → (s.dbs d).primary = none → (s.dbs d).blocked < P.k) →
      Step P s { s with
        dbs := fun d => { s.dbs d with
          blocked := if serving (s.dbs d) && !reachable s.up (s.dbs d)
            then (s.dbs d).blocked + 1 else 0 } }
  | checkHa {s : State} :
      Step P s { s with
        dbs := fun d => { s.dbs d with
          serverId := if P.ha d && (s.dbs d).pool == .ha && (s.dbs d).primary.isSome
            then (s.dbs d).primary else (s.dbs d).serverId } }

/-- The states reachable from `init`. -/
inductive Reachable (P : Params) : State → Prop
  | init : Reachable P (init P)
  | step {s t : State} : Reachable P s → Step P s t → Reachable P t

/-- How many of the first `n` entries `f` holds for. -/
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt f k + if f k then 1 else 0

/-- The databases holding a share of pool `p`. -/
def heldIn (s : State) (p : Pool) (d : Nat) : Bool := (s.dbs d).held && decide ((s.dbs d).pool = p)

/-! ## The rules, as the TLA+ model states them -/

/-- Capacity is never double-booked nor given back twice: what a pool can still sell is what it
has, less one share for every database holding one there. -/
def CapacityExact (P : Params) (s : State) : Prop :=
  ∀ p, p ≠ .none → s.avail p = P.cap p - cnt (heldIn s p) P.n

/-- Capacity is never freed while a copy runs. -/
def NotFreedWhileRunning (P : Params) (s : State) : Prop :=
  ∀ d, d < P.n → nonempty (s.dbs d).running = true → (s.dbs d).held = true

/-- Single and HA never share nodes: HA copies only on HA nodes, ordinary databases never there. -/
def SeparateNodes (P : Params) (s : State) : Prop :=
  ∀ d, ((s.dbs d).pool = .none ∨ (s.dbs d).pool = P.poolFor d) ∧
    ∀ x, (s.dbs d).running x = true → nodesOf (s.dbs d).pool x = true

/-- Writes never wait longer than the switchover target for a primary. -/
def WritesReachPrimary (P : Params) (s : State) : Prop := ∀ d, (s.dbs d).blocked ≤ P.k

/-- The route of an active HA database lists every copy's node, and `ServerId` is one of them. -/
def RouteIsCopies (P : Params) (s : State) : Prop :=
  ∀ d, (P.ha d = true → (s.dbs d).st = .active → ∀ x, (s.dbs d).route x = nodesOf (s.dbs d).pool x) ∧
    ∀ x, (s.dbs d).serverId = some x → nodesOf (s.dbs d).pool x = true

/-- A deleted database stays deleted: no status but `DELETED`, no pods. -/
def DeletedStaysDeleted (P : Params) (s : State) : Prop :=
  ∀ d, d < P.n → (s.dbs d).gone = true →
    (s.dbs d).st = .deleted ∧ nonempty (s.dbs d).running = false


/-- What stands in for the TLA+ liveness rule `DeletedEventuallyClean`, as a safety rule: a
deleted database that still has pods or a share of capacity always has a job still coming that
takes them (a provisioning that will queue a teardown, a queued teardown, or the deletion job
itself). -/
def CleanupPending (P : Params) (s : State) : Prop :=
  ∀ d, d < P.n → (s.dbs d).gone = true →
    (nonempty (s.dbs d).running = true ∨ (s.dbs d).held = true) →
    ((s.dbs d).queued = true ∨ (s.dbs d).prov ≠ .idle ∨ (s.dbs d).del = .load ∨
      (s.dbs d).del = .teardown)

/-! ## One invariant for all of them -/

/-- What holds of each database. -/
structure DbOk (P : Params) (u : Node → Bool) (d : Nat) (b : Db) : Prop where
  pool : b.pool = .none ∨ b.pool = P.poolFor d
  run : ∀ x, b.running x = true → nodesOf b.pool x = true
  prim : ∀ x, b.primary = some x → b.running x = true ∧ u x = true
  sid : ∀ x, b.serverId = some x → nodesOf b.pool x = true
  act : b.st = .active → (∀ x, b.route x = nodesOf b.pool x) ∧ b.pool ≠ .none ∧ b.prov = .idle
  routed : b.prov = .routed → b.st = .creating → (∀ x, b.route x = nodesOf b.pool x) ∧ b.pool ≠ .none
  place : b.prov = .place → b.pool = .none ∧ b.held = false ∧ b.st ≠ .active
  started : (b.prov = .start ∨ b.prov = .deployed ∨ b.prov = .routed) → b.pool ≠ .none
  dpool : b.dpool ≠ .none → b.dpool = b.pool
  heldPool : b.held = true → b.pool ≠ .none
  blocked : b.blocked ≤ P.k
  provSt : b.prov ≠ .idle → b.st ≠ .none
  fresh : b.st = .none → b.pool = .none ∧ b.held = false
  gone : b.gone = true → b.st = .deleted
  delSt : b.del ≠ .idle → b.st = .deleting ∨ b.st = .deleted
  tdHeld : b.del = .teardown → b.dpool ≠ .none → b.held = true → b.dheld = true
  tdNone : b.del = .teardown → b.dpool = .none →
    (b.prov ≠ .idle ∨ b.queued = true ∨ (nonempty b.running = false ∧ b.held = false))
  pend : b.gone = true → (nonempty b.running = true ∨ b.held = true) →
    (b.queued = true ∨ b.prov ≠ .idle ∨ b.del = .load ∨ b.del = .teardown)

/-- The invariant behind every rule. -/
structure Inv (P : Params) (s : State) : Prop where
  dbs : ∀ d, DbOk P s.up d (s.dbs d)
  cap : ∀ p, p ≠ .none → s.avail p + cnt (heldIn s p) P.n = P.cap p
  upOne : ∀ x y, s.up x = false → s.up y = false → x = y
  o1 : s.up .o1 = true

/-- Counting agrees on functions that agree below `n`. -/
theorem cnt_congr {f g : Nat → Bool} {n : Nat} (h : ∀ i, i < n → f i = g i) : cnt f n = cnt g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [cnt]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

/-- Changing one entry below `n` changes the count by what that entry counts. -/
theorem cnt_upd {f g : Nat → Bool} {n d : Nat} (hd : d < n) (h : ∀ i, i ≠ d → f i = g i) :
    (cnt g n : Int) + (if f d then 1 else 0) = cnt f n + (if g d then 1 else 0) := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [cnt]
    push_cast
    by_cases hk : d = k
    · subst hk
      rw [cnt_congr (f := g) (g := f) (fun i hi => (h i (by omega)).symm)]
      split <;> split <;> simp <;> omega
    · have := ih (by omega)
      rw [h k (Ne.symm hk)]
      split <;> simp <;> omega

/-- Nothing ordered satisfies the invariant. -/
theorem inv_init (P : Params) : Inv P (init P) where
  dbs := fun _ => {
    pool := .inl rfl
    run := fun _ h => by simp [init, Db.empty] at h
    prim := fun _ h => by simp [init, Db.empty] at h
    sid := fun _ h => by simp [init, Db.empty] at h
    act := fun h => by simp [init, Db.empty] at h
    routed := fun h => by simp [init, Db.empty] at h
    place := fun h => by simp [init, Db.empty] at h
    started := fun h => by simp [init, Db.empty] at h
    dpool := fun h => by simp [init, Db.empty] at h
    heldPool := fun h => by simp [init, Db.empty] at h
    blocked := by simp [init, Db.empty]
    provSt := fun h => by simp [init, Db.empty] at h
    fresh := fun _ => ⟨rfl, rfl⟩
    gone := fun h => by simp [init, Db.empty] at h
    delSt := fun h => by simp [init, Db.empty] at h
    tdHeld := fun h => by simp [init, Db.empty] at h
    tdNone := fun h => by simp [init, Db.empty] at h
    pend := fun h => by simp [init, Db.empty] at h }
  cap := fun p _ => by
    have : cnt (heldIn (init P) p) P.n = 0 := by
      have := cnt_congr (n := P.n) (f := heldIn (init P) p) (g := fun _ => false)
        (fun i _ => by simp [heldIn, init, Db.empty])
      rw [this]; clear this; induction P.n <;> simp_all [cnt]
    show P.cap p + (cnt (heldIn (init P) p) P.n : Int) = P.cap p
    rw [this]; simp
  upOne := fun _ _ h => by simp [init] at h
  o1 := rfl

/-- A step that replaces one database below `n`, and maybe what a pool can sell. -/
theorem Inv.set {P : Params} {s : State} (h : Inv P s) {d : Nat} (hd : d < P.n) {b : Db}
    {a : Pool → Int} (hb : DbOk P s.up d b)
    (hcap : ∀ p, p ≠ .none → a p + (if b.held && decide (b.pool = p) then 1 else 0) =
      s.avail p + (if (s.dbs d).held && decide ((s.dbs d).pool = p) then 1 else 0)) :
    Inv P { setDb s d b with avail := a } where
  dbs := fun e => by
    by_cases he : e = d
    · subst he; simpa [setDb] using hb
    · simpa [setDb, upd_other _ _ he] using h.dbs e
  cap := fun p hp => by
    have hc := cnt_upd (f := heldIn s p) (g := heldIn { setDb s d b with avail := a } p) hd
      (fun i hi => by simp [heldIn, setDb, upd_other _ _ hi])
    have h1 := h.cap p hp
    have h2 := hcap p hp
    have e1 : heldIn { setDb s d b with avail := a } p d = (b.held && decide (b.pool = p)) := by
      simp [heldIn, setDb]
    have e2 : heldIn s p d = ((s.dbs d).held && decide ((s.dbs d).pool = p)) := rfl
    rw [e1, e2] at hc
    show a p + (cnt (heldIn { setDb s d b with avail := a } p) P.n : Int) = P.cap p
    generalize (if b.held && decide (b.pool = p) then (1 : Int) else 0) = x at hc h2
    generalize (if (s.dbs d).held && decide ((s.dbs d).pool = p) then (1 : Int) else 0) = y at hc h2
    omega
  upOne := h.upOne
  o1 := h.o1

/-- A step that replaces one database below `n` and keeps its share. -/
theorem Inv.set' {P : Params} {s : State} (h : Inv P s) {d : Nat} (hd : d < P.n) {b : Db}
    (hb : DbOk P s.up d b) (hheld : b.held = (s.dbs d).held) (hpool : b.pool = (s.dbs d).pool) :
    Inv P (setDb s d b) :=
  h.set (a := s.avail) hd hb (fun _ _ => by rw [hheld, hpool])

/-- An active database with a primary that is up is reachable: its route lists every copy's
node, and at most one node is down. -/
theorem reach {P : Params} {u : Node → Bool} {d : Nat} {b : Db} (hb : DbOk P u d b)
    (hone : ∀ x y, u x = false → u y = false → x = y) (ho : u .o1 = true)
    (hs : serving b = true) {x : Node} (hx : b.primary = some x) : reachable u b = true := by
  have hact : b.st = .active := by simp [serving] at hs; exact hs.1
  obtain ⟨hr, hp, -⟩ := hb.act hact
  have hux := (hb.prim x hx).2
  simp only [reachable, hx, hux, Bool.true_and]
  simp only [anyUp, hr]
  cases hpool : b.pool
  · exact absurd hpool hp
  · cases h1 : u .h1 <;> cases h2 : u .h2 <;> simp [nodesOf]
    exact absurd (hone _ _ h1 h2) (by decide)
  · simp [nodesOf, ho]


/-- With no pool, no pod runs. -/
theorem noneEmpty {b : Db} (hr : ∀ x, b.running x = true → nodesOf b.pool x = true)
    (hp : b.pool = .none) : nonempty b.running = false := by
  have h : ∀ x, b.running x = false := fun x => by
    cases hx : b.running x
    · rfl
    · have := hr x hx; rw [hp] at this; simp [nodesOf] at this
  simp [nonempty, h]

/-- Every step keeps `Inv`. -/
theorem Inv.step {P : Params} {s t : State} (h : Inv P s) (hst : Step P s t) : Inv P t := by
  cases hst with
  | order d hd hnone =>
    have hb := h.dbs d
    have fr := hb.fresh hnone
    have ndel : (s.dbs d).del = .idle := by
      cases hdl : (s.dbs d).del
      · rfl
      all_goals (rcases hb.delSt (by rw [hdl]; simp) with h1 | h1 <;> rw [hnone] at h1 <;> cases h1)
    exact h.set' hd { hb with
      act := fun ha => by simp at ha
      routed := fun hp => by simp at hp
      place := fun _ => ⟨fr.1, fr.2, by simp⟩
      started := fun hp => by simp at hp
      provSt := fun _ => by simp
      fresh := fun hn => by simp at hn
      gone := fun hg => by have := hb.gone hg; rw [hnone] at this; cases this
      delSt := fun hdl => by simp [ndel] at hdl
      tdNone := fun hdl => by simp [ndel] at hdl
      pend := fun hg => by have := hb.gone hg; rw [hnone] at this; cases this } rfl rfl
  | skip d hd hpl hdel =>
    have hb := h.dbs d
    have hp := hb.place hpl
    exact h.set' hd { hb with
      act := fun ha => absurd ha (by rcases hdel with h1 | h1 <;> simp [h1])
      routed := fun hp => by simp at hp
      place := fun hp => by simp at hp
      started := fun hp => by simp at hp
      provSt := fun hp => by simp at hp
      tdNone := fun _ _ => .inr (.inr ⟨noneEmpty hb.run hp.1, hp.2.1⟩)
      pend := fun _ hh => by simp [noneEmpty hb.run hp.1, hp.2.1] at hh } rfl rfl
  | placeBooks d hd hpl hav =>
    have hb := h.dbs d
    have hp := hb.place hpl
    have hpf : P.poolFor d ≠ .none := by unfold Params.poolFor; split <;> simp
    exact h.set hd { hb with
      pool := .inr rfl
      run := fun x hx => by have := hb.run x hx; rw [hp.1] at this; simp [nodesOf] at this
      prim := fun x hx => by
        have := hb.run x (hb.prim x hx).1; rw [hp.1] at this; simp [nodesOf] at this
      sid := fun x hx => by
        simp at hx; subst hx
        unfold Params.poolFor; split <;> simp [firstNode, nodesOf]
      act := fun ha => absurd ha hp.2.2
      routed := fun hp => by simp at hp
      place := fun hp => by simp at hp
      started := fun _ => hpf
      dpool := fun hdp => absurd ((hb.dpool hdp).trans hp.1) hdp
      heldPool := fun _ => hpf
      provSt := fun _ => hb.provSt (by rw [hpl]; simp)
      fresh := fun hn => absurd hn (hb.provSt (by rw [hpl]; simp))
      tdHeld := fun _ hdp _ => absurd ((hb.dpool hdp).trans hp.1) hdp
      tdNone := fun _ _ => .inl (by simp)
      pend := fun _ _ => .inr (.inl (by simp)) }
      (fun q _ => by
        by_cases hq : P.poolFor d = q
        · subst hq; simp [addAvail, hp.2.1]; omega
        · have hq' : ¬ q = P.poolFor d := fun e => hq e.symm
          simp [addAvail, hq, hq', hp.2.1])
  | placeRefused d hd hpl _ =>
    have hb := h.dbs d
    have hp := hb.place hpl
    have hne := hb.provSt (by rw [hpl]; simp)
    exact h.set' hd { hb with
      act := fun ha => by
        by_cases hc : (s.dbs d).st = .creating
        · simp [hc] at ha
        · simp [hc] at ha; exact (hp.2.2 ha).elim
      routed := fun hp => by simp at hp
      place := fun hp => by simp at hp
      started := fun hp => by simp at hp
      provSt := fun hp => by simp at hp
      fresh := fun hn => by
        by_cases hc : (s.dbs d).st = .creating
        · simp [hc] at hn
        · simp [hc] at hn; exact absurd hn hne
      gone := fun hg => by have := hb.gone hg; simp [this]
      delSt := fun hdl => by rcases hb.delSt hdl with h1 | h1 <;> simp [h1]
      tdNone := fun _ _ => .inr (.inr ⟨noneEmpty hb.run hp.1, hp.2.1⟩)
      pend := fun _ hh => by simp [noneEmpty hb.run hp.1, hp.2.1] at hh } rfl rfl
  | deployOk d x hd hps hx hux =>
    have hb := h.dbs d
    have hpool := hb.started (.inl hps)
    exact h.set' hd { hb with
      run := fun y hy => hy
      prim := fun y hy => by simp at hy; subst hy; exact ⟨hx, hux⟩
      act := fun ha => absurd (hb.act ha).2.2 (by rw [hps]; simp)
      routed := fun hp => by simp at hp
      place := fun hp => by simp at hp
      started := fun _ => hpool
      provSt := fun _ => hb.provSt (by rw [hps]; simp)
      tdNone := fun _ _ => .inl (by simp)
      pend := fun _ _ => .inr (.inl (by simp)) } rfl rfl
  | startFails d landed torn hd hps hcr =>
    have hb := h.dbs d
    have hpool := hb.started (.inl hps)
    have ndel : (s.dbs d).del = .idle := by
      cases hdl : (s.dbs d).del
      · rfl
      all_goals (rcases hb.delSt (by rw [hdl]; simp) with h1 | h1 <;> rw [hcr] at h1 <;> cases h1)
    have ngone : (s.dbs d).gone = false := by
      cases hg : (s.dbs d).gone
      · rfl
      · have := hb.gone hg; rw [hcr] at this; cases this
    exact h.set hd { hb with
      run := fun y hy => by
        cases torn <;> cases landed <;> simp at hy ⊢
        · exact hb.run y hy
        · exact hy
      prim := fun y hy => by
        cases torn
        · cases landed
          · simp at hy ⊢; exact hb.prim y hy
          · cases hha : P.ha d
            · simp [hha] at hy; subst hy
              have hpo : (s.dbs d).pool = .ord := by
                rcases hb.pool with h1 | h1
                · exact absurd h1 hpool
                · simp [h1, Params.poolFor, hha]
              simp [hpo, nodesOf, h.o1]
            · simp [hha] at hy ⊢
              obtain ⟨h1, h2⟩ := hb.prim y hy
              exact ⟨hb.run y h1, h2⟩
        · simp at hy
      act := fun ha => by simp at ha
      routed := fun hp => by simp at hp
      place := fun hp => by simp at hp
      started := fun hp => by simp at hp
      heldPool := fun _ => hpool
      provSt := fun hp => by simp at hp
      fresh := fun hn => by simp at hn
      gone := fun hg => by simp [ngone] at hg
      delSt := fun hdl => by simp [ndel] at hdl
      tdHeld := fun hdl => by simp [ndel] at hdl
      tdNone := fun hdl => by simp [ndel] at hdl
      pend := fun hg => by simp [ngone] at hg }
      (fun q _ => by
        by_cases hq : (s.dbs d).pool = q
        · subst hq; cases torn <;> simp [addAvail]
        · have hq' : ¬ q = (s.dbs d).pool := fun e => hq e.symm
          cases torn <;> simp [addAvail, hq, hq'])
  | startFailsDeleted d landed torn hd hps hncr =>
    have hb := h.dbs d
    have hpool := hb.started (.inl hps)
    exact h.set' hd { hb with
      run := fun y hy => by
        cases hc : (torn && (s.dbs d).st == .deleted) <;> cases landed <;> simp [hc] at hy ⊢
        · exact hb.run y hy
        · exact hy
      prim := fun y hy => by
        cases hc : (torn && (s.dbs d).st == .deleted)
        · cases landed
          · simp [hc] at hy ⊢; exact hb.prim y hy
          · cases hha : P.ha d
            · simp [hc, hha] at hy; subst hy
              have hpo : (s.dbs d).pool = .ord := by
                rcases hb.pool with h1 | h1
                · exact absurd h1 hpool
                · simp [h1, Params.poolFor, hha]
              simp [hpo, nodesOf, h.o1]
            · simp [hc, hha] at hy ⊢
              obtain ⟨h1, h2⟩ := hb.prim y hy
              exact ⟨hb.run y h1, h2⟩
        · simp [hc] at hy
      act := fun ha => absurd (hb.act ha).2.2 (by rw [hps]; simp)
      routed := fun hp => by simp at hp
      place := fun hp => by simp at hp
      started := fun hp => by simp at hp
      provSt := fun hp => by simp at hp
      tdNone := fun _ _ => .inr (.inl rfl)
      pend := fun _ _ => .inl rfl } rfl rfl
  | routes d hd hpd hcr =>
    have hb := h.dbs d
    have hpool := hb.started (.inr (.inl hpd))
    exact h.set' hd { hb with
      act := fun ha => absurd (ha.symm.trans hcr) (by decide)
      routed := fun _ _ => ⟨fun _ => rfl, hpool⟩
      place := fun hp => by simp at hp
      started := fun _ => hpool
      provSt := fun _ => by rw [hcr]; simp
      tdNone := fun _ _ => .inl (by simp)
      pend := fun _ _ => .inr (.inl (by simp)) } rfl rfl
  | leaves d torn hd hpd hncr =>
    have hb := h.dbs d
    exact h.set' hd { hb with
      run := fun y hy => by cases torn <;> simp at hy ⊢; exact hb.run y hy
      prim := fun y hy => by cases torn <;> simp at hy ⊢; exact hb.prim y hy
      act := fun ha => absurd (hb.act ha).2.2 (by rw [hpd]; simp)
      routed := fun hp => by simp at hp
      place := fun hp => by simp at hp
      started := fun hp => by simp at hp
      provSt := fun hp => by simp at hp
      tdNone := fun _ _ => .inr (.inl rfl)
      pend := fun _ _ => .inl rfl } rfl rfl
  | saves d hd hpr hcr =>
    have hb := h.dbs d
    have ndel : (s.dbs d).del = .idle := by
      cases hdl : (s.dbs d).del
      · rfl
      all_goals (rcases hb.delSt (by rw [hdl]; simp) with h1 | h1 <;> rw [hcr] at h1 <;> cases h1)
    have ngone : (s.dbs d).gone = false := by
      cases hg : (s.dbs d).gone
      · rfl
      · have := hb.gone hg; rw [hcr] at this; cases this
    exact h.set' hd { hb with
      act := fun _ => ⟨(hb.routed hpr hcr).1, (hb.routed hpr hcr).2, rfl⟩
      routed := fun hp => by simp at hp
      place := fun hp => by simp at hp
      started := fun hp => by simp at hp
      provSt := fun hp => by simp at hp
      fresh := fun hn => by simp at hn
      gone := fun hg => by simp [ngone] at hg
      delSt := fun hdl => by simp [ndel] at hdl
      tdNone := fun hdl => by simp [ndel] at hdl
      pend := fun hg => by simp [ngone] at hg } rfl rfl
  | savesLeaves d torn hd hpr hncr =>
    have hb := h.dbs d
    exact h.set' hd { hb with
      run := fun y hy => by cases torn <;> simp at hy ⊢; exact hb.run y hy
      prim := fun y hy => by cases torn <;> simp at hy ⊢; exact hb.prim y hy
      act := fun ha => absurd (hb.act ha).2.2 (by rw [hpr]; simp)
      routed := fun hp => by simp at hp
      place := fun hp => by simp at hp
      started := fun hp => by simp at hp
      provSt := fun hp => by simp at hp
      tdNone := fun _ _ => .inr (.inl rfl)
      pend := fun _ _ => .inl rfl } rfl rfl
  | deleteRequest d hd hst hdi =>
    have hb := h.dbs d
    have ngone : (s.dbs d).gone = false := by
      cases hg : (s.dbs d).gone
      · rfl
      · have := hb.gone hg; rcases hst with h1 | h1 | h1 <;> rw [h1] at this <;> cases this
    exact h.set' hd { hb with
      act := fun ha => by simp at ha
      routed := fun _ hc => by simp at hc
      place := fun hp => ⟨(hb.place hp).1, (hb.place hp).2.1, by simp⟩
      provSt := fun _ => by simp
      fresh := fun hn => by simp at hn
      gone := fun hg => by simp [ngone] at hg
      delSt := fun _ => .inl rfl
      tdHeld := fun hdl => by simp at hdl
      tdNone := fun hdl => by simp at hdl
      pend := fun _ _ => .inr (.inr (.inl rfl)) } rfl rfl
  | delLoad d hd hdl =>
    have hb := h.dbs d
    exact h.set' hd { hb with
      dpool := fun _ => rfl
      delSt := fun _ => hb.delSt (by rw [hdl]; simp)
      tdHeld := fun _ _ hh => hh
      tdNone := fun _ hdp => .inr (.inr ⟨noneEmpty hb.run hdp, by
        cases hh : (s.dbs d).held
        · rfl
        · exact absurd hdp (hb.heldPool hh)⟩)
      pend := fun _ _ => .inr (.inr (.inr rfl)) } rfl rfl
  | delSave d hd hdt =>
    have hb := h.dbs d
    exact h.set hd { hb with
      run := fun y hy => by
        by_cases hdp : (s.dbs d).dpool = .none <;> simp [hdp] at hy ⊢; exact hb.run y hy
      prim := fun y hy => by
        by_cases hdp : (s.dbs d).dpool = .none <;> simp [hdp] at hy ⊢; exact hb.prim y hy
      act := fun ha => by simp at ha
      routed := fun _ hc => by simp at hc
      place := fun hp => by
        refine ⟨(hb.place hp).1, ?_, by simp⟩
        have := (hb.place hp).2.1
        by_cases hdp : (s.dbs d).dpool = .none <;> simp [hdp, this]
      heldPool := fun hh => by
        apply hb.heldPool
        by_cases hdp : (s.dbs d).dpool = .none <;> simp [hdp] at hh
        · exact hh
        · exact hh.2
      provSt := fun _ => by simp
      fresh := fun hn => by simp at hn
      gone := fun _ => rfl
      delSt := fun _ => .inr rfl
      tdHeld := fun hdl => by simp at hdl
      tdNone := fun hdl => by simp at hdl
      pend := fun _ hh => by
        by_cases hdp : (s.dbs d).dpool = .none
        · rcases hb.tdNone hdt hdp with h1 | h1 | ⟨h1, h2⟩
          · exact .inr (.inl h1)
          · exact .inl h1
          · simp [hdp, h1, h2] at hh
        · have hth := hb.tdHeld hdt hdp
          cases hh2 : (s.dbs d).held
          · simp [hdp, hh2, nonempty] at hh
          · simp [hdp, hth hh2, nonempty] at hh }
      (fun q hq0 => by
        by_cases hdp : (s.dbs d).dpool = .none
        · simp [addAvail, hdp]
        · have hpe := hb.dpool hdp
          by_cases hq : (s.dbs d).pool = q
          · subst hq
            cases (s.dbs d).dheld <;> cases (s.dbs d).held <;> simp [addAvail, hpe, hq0]
          · have hq' : ¬ q = (s.dbs d).dpool := by rw [hpe]; exact fun e => hq e.symm
            simp [addAvail, hdp, hq, hq'])
  | queuedTeardown d hd _ hdone =>
    have hb := h.dbs d
    exact h.set' hd { hb with
      delSt := fun _ => hb.delSt (by rw [hdone]; simp)
      tdHeld := fun hdl => by simp at hdl
      tdNone := fun hdl => by simp at hdl
      pend := fun _ _ => .inr (.inr (.inl rfl)) } rfl rfl
  | promote d x hd _ _ hrun hux =>
    have hb := h.dbs d
    exact h.set' hd { hb with
      prim := fun y hy => by simp at hy; subst hy; exact ⟨hrun, hux⟩
      blocked := by
        show (if anyUp (s.dbs d).route s.up then 0 else (s.dbs d).blocked) ≤ P.k
        split
        · exact Nat.zero_le _
        · exact hb.blocked } rfl rfl
  | nodeFails x hx hall =>
    exact {
      dbs := fun d => { h.dbs d with
        prim := fun y hy => by
          by_cases hp : (s.dbs d).primary = some x
          · simp [hp] at hy
          · simp [hp] at hy
            have hyx : y ≠ x := fun e => hp (e ▸ hy)
            obtain ⟨h1, h2⟩ := (h.dbs d).prim y hy
            exact ⟨h1, by simp [hyx, h2]⟩ }
      cap := h.cap
      upOne := fun a b ha hb => by
        by_cases hax : a = x <;> by_cases hbx : b = x
        · rw [hax, hbx]
        · simp [hbx, hall b] at hb
        · simp [hax, hall a] at ha
        · simp [hax, hall a] at ha
      o1 := by simp [Ne.symm hx, hall] }
  | nodeRecovers x _ =>
    exact {
      dbs := fun d => { h.dbs d with
        prim := fun y hy => by
          obtain ⟨h1, h2⟩ := (h.dbs d).prim y hy
          exact ⟨h1, by simp [h2]⟩ }
      cap := h.cap
      upOne := fun a b ha hb => by
        by_cases hax : a = x <;> by_cases hbx : b = x
        · rw [hax, hbx]
        · simp [hax] at ha
        · simp [hbx] at hb
        · simp [hax] at ha; simp [hbx] at hb; exact h.upOne a b ha hb
      o1 := by simp [h.o1] }
  | tick hguard =>
    exact {
      dbs := fun d => { h.dbs d with
        blocked := by
          show (if serving (s.dbs d) && !reachable s.up (s.dbs d)
            then (s.dbs d).blocked + 1 else 0) ≤ P.k
          split
          · rename_i hc
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            cases hpr : (s.dbs d).primary with
            | none => have := hguard d hc.1 hpr; omega
            | some x =>
              have := reach (h.dbs d) h.upOne h.o1 hc.1 hpr
              rw [this] at hc; cases hc.2
          · exact Nat.zero_le _ }
      cap := h.cap
      upOne := h.upOne
      o1 := h.o1 }
  | checkHa =>
    exact {
      dbs := fun d => { h.dbs d with
        sid := fun y hy => by
          by_cases hc : (P.ha d && (s.dbs d).pool == .ha && (s.dbs d).primary.isSome) = true
          · simp only [hc, ite_true] at hy
            exact (h.dbs d).run y ((h.dbs d).prim y hy).1
          · simp only [hc] at hy
            exact (h.dbs d).sid y (by simpa using hy) }
      cap := h.cap
      upOne := h.upOne
      o1 := h.o1 }


/-- Every reachable state satisfies the invariant. -/
theorem inv_reachable {P : Params} {s : State} (hr : Reachable P s) : Inv P s := by
  induction hr with
  | init => exact inv_init P
  | step _ hst ih => exact ih.step hst

/-! ## The rules that hold -/

/-- Capacity is exact: each pool can still sell what it has, less one share for every database
holding one there. No booking is made twice, and no share is given back twice. This holds
however the provisioning job interleaves with the deletion job and the teardowns it queues, with
one deletion job at a time. -/
theorem capacityExact_invariant {P : Params} {s : State} (hr : Reachable P s) :
    CapacityExact P s := fun p hp => by
  have := (inv_reachable hr).cap p hp
  omega

/-- HA copies run only on HA nodes and ordinary databases only on the ordinary node, and each is
placed only in the pool it was ordered for. -/
theorem separateNodes_invariant {P : Params} {s : State} (hr : Reachable P s) :
    SeparateNodes P s := fun d => ⟨((inv_reachable hr).dbs d).pool, ((inv_reachable hr).dbs d).run⟩

/-- An active database's route lists every node of its copies, and `ServerId` is always one of
its copies' nodes, also after the HA monitor moves it to a new primary. -/
theorem routeIsCopies_invariant {P : Params} {s : State} (hr : Reachable P s) :
    RouteIsCopies P s := fun d =>
  ⟨fun _ ha => (((inv_reachable hr).dbs d).act ha).1, ((inv_reachable hr).dbs d).sid⟩

/-- Writes never wait longer than the switchover target: with one HA node down at a time and the
route listing every copy, a write waits only while CNPG has no primary, which its promise bounds
by `k` ticks. -/
theorem writesReachPrimary_invariant {P : Params} {s : State} (hr : Reachable P s) :
    WritesReachPrimary P s := fun d => ((inv_reachable hr).dbs d).blocked

/-- A deleted database that still has pods or a share of capacity always has a job still coming
that removes them: the provisioning that will queue a teardown, the queued teardown, or the
deletion job. -/
theorem cleanupPending_invariant {P : Params} {s : State} (hr : Reachable P s) :
    CleanupPending P s := fun d _ hg hx => ((inv_reachable hr).dbs d).pend hg hx

/-! ## The rules that break for a while, as the code is -/

/-- One ordinary database, one share on each pool. -/
def cexParams : Params where
  n := 1
  ha := fun _ => false
  cap := fun _ => 1
  k := 1

/-- A deploy that lands after the deletion job: the order, placement and booking, a delete while
it is `CREATING`, the deletion job (which frees the share and writes `DELETED`), and then the
provisioning's deploy. The pods run, the database is `DELETED` and holds no capacity, until the
provisioning sees the status and queues the teardown. -/
theorem deployAfterDelete : ∃ s, Reachable cexParams s ∧
    nonempty (s.dbs 0).running = true ∧ (s.dbs 0).held = false ∧ (s.dbs 0).gone = true := by
  refine ⟨_, .step (.step (.step (.step (.step (.step .init
    (Step.order 0 (by decide) (by rfl)))
    (Step.placeBooks 0 (by decide) (by rfl) (by decide)))
    (Step.deleteRequest 0 (by decide) (.inl (by rfl)) (by rfl)))
    (Step.delLoad 0 (by decide) (by rfl)))
    (Step.delSave 0 (by decide) (by rfl)))
    (Step.deployOk 0 .o1 (by decide) (by rfl) (by rfl) (by rfl)), by rfl, by rfl, by rfl⟩

/-- Capacity can be free while a copy runs, for a while: after `deployAfterDelete` the pods of a
deleted database run on a share the deletion job already gave back. The TLA+ model breaks the
same way with the code's settings (`status-fixed.cfg`). The queued teardown ends it
(`cleanupPending_invariant`). -/
theorem notFreedWhileRunning_breaks :
    ∃ s, Reachable cexParams s ∧ ¬ NotFreedWhileRunning cexParams s := by
  obtain ⟨s, hr, hrun, hheld, _⟩ := deployAfterDelete
  exact ⟨s, hr, fun h => by rw [h 0 (by decide) hrun] at hheld; cases hheld⟩

/-- A deleted database can have pods again, for a while: the same run as `deployAfterDelete`.
Also as in the TLA+ model with the code's settings; the queued teardown removes them. -/
theorem deletedStaysDeleted_breaks :
    ∃ s, Reachable cexParams s ∧ ¬ DeletedStaysDeleted cexParams s := by
  obtain ⟨s, hr, hrun, _, hg⟩ := deployAfterDelete
  exact ⟨s, hr, fun h => by rw [(h 0 (by decide) hg).2] at hrun; cases hrun⟩

end ZektorVerified.Processes.HaSwitchover
