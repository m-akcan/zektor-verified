/-!
# Free trials

A free trial, as the backend's TLA+ model `verification/trial-lifecycle/TrialLifecycle.tla`
describes it (`Services/Trials/`). A trial is a database and a role in the shared pool instance.
A customer can claim it into an ordinary instance, which is billed from the claim. A signed-up
customer can keep one trial free without a card, once (`Trials:ExtendDays`). The reaper drops a
trial when its time is up.

TLC checks one trial, at most two claims, two copy jobs and two customers. Here the trial claimed
has any number of claim requests, customers, copy jobs, admin retries and reaper runs. Other trials
appear only through keep-free (`OneFreeTrial` is about all of them). Claims of different trials
never meet in the code, and each copy job holds its own trial's gate.

Time is the trial's phase against its `ConnectUntil` and `ClaimUntil`:
* open;
* no logins, still claimable;
* the claim window over;
* a day after that.

A request is split where the code saves between its reads. "Claimed by" and `ClaimUntil` are
concurrency tokens on `TrialDatabase`: a save that changes the trial goes through only if neither
token changed since that request read it. `stale` and `reapStale` record which reads are out of
date.

The backend code each step models (`Services/Trials/`):

* `start`: `TrialCreation.CreateAsync`.
* `keepFree`: `KeptTrials.ExtendAsync` under `CreateGate`, and the second half of `StartMineAsync`.
* `addsCard`: a mandate or credit, what `BillingGate` asks for.
* `timePasses`: `ConnectUntil`, `ClaimUntil` and `ClaimUntil` plus a day pass.
* `claimFinds`: `TrialClaims.FindByTokenAsync` and `FindMineAsync`.
* `claimMarks`: the save of "claimed by" in `ClaimTrialAsync`, conditional on both tokens. Without
  the condition (`claimChecks := false`) it is the code before #323.
* `claimCreates`: `InstanceService.CreateInstance` behind `BillingGate`, which starts billing, then
  the copy job. If it throws, the claim is undone: refused without a card, or for any other reason.
* `instanceUp`, `instanceFails`: the claimed instance's provisioning.
* `jobIdle`, `jobUndo`, `jobStarts`, `jobChecks`, `jobCopies`, `jobCopyFails`:
  `TrialCopy.CopyIntoClaimedInstanceAsync`, one job per trial at a time (`CopyGates`). Each run is
  one of these:
  * nothing to do;
  * the instance failed, and the claim is undone;
  * `pg_dump`, then the claim is read again;
  * `pg_restore`, then `ClaimedAt` and the drop;
  * the dump or the restore fails.
* `adminRetries`: `TrialCopy.RetryCopyAsync`.
* `reapLoads`, `reapTakes`, `reapDrops`, `reapDropFails`, `reapEnds`: `TrialReaper.ReapAsync`. It
  loads the live trials and picks those past their time. It takes one it loaded unclaimed by moving
  `ClaimUntil`, a conditional save. It drops it from the pool, and tells a claimer whose copy never
  finished, by what it loaded.
-/

namespace ZektorVerified.Processes.TrialLifecycle

/-- Overwrite one entry of a map indexed by `Nat`. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun k => if k = i then v else f k

/-- Reading the entry just written gives the value written. -/
@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by
  simp [upd]

/-- Reading an entry after a write: the value written there, the old one elsewhere. -/
theorem upd_apply {α : Type} (f : Nat → α) (i : Nat) (v : α) (k : Nat) :
    upd f i v k = if k = i then v else f k := rfl

/-- The trial's row: not started, live, or dropped (`DeletedAt`). -/
inductive Row | none | live | deleted
  deriving DecidableEq, Repr

/-- The trial's time: open; no logins but claimable; the claim window over; a day after that. -/
inductive Phase | «open» | connectOver | claimOver | graceOver
  deriving DecidableEq, Repr

/-- Still claimable: `ClaimUntil` not passed. -/
def Phase.claimable : Phase → Bool
  | .«open» | .connectOver => true
  | _ => false

/-- What `TimePasses` moves the phase to. -/
def Phase.next : Phase → Phase
  | .«open» => .connectOver
  | .connectOver => .claimOver
  | _ => .graceOver

/-- A claim request: found the trial, saved "claimed by", or finished. -/
inductive Pc | found | marked | done
  deriving DecidableEq, Repr

/-- One claim request. `stale`: a token changed since it read the trial. -/
structure Req where
  who : Nat
  pc : Pc
  stale : Bool
  deriving DecidableEq, Repr

/-- The claimed instance's provisioning. -/
inductive ISt | creating | active | error
  deriving DecidableEq, Repr

/-- An instance a claim created. `data`: how many times the trial's data was restored into it;
`wrongOwner`: a restore into it was for someone else's claim; `freeLeft`: it was created while the
trial was kept free and still open. -/
structure Inst where
  owner : Nat
  st : ISt
  data : Nat
  wrongOwner : Bool
  freeLeft : Bool
  deriving DecidableEq, Repr

/-- A copy job: queued, dumping, past its second read, or finished. -/
inductive JSt | pending | copying | checked | done
  deriving DecidableEq, Repr

/-- Between its first read and its last save: holding the trial's gate. -/
def JSt.busy : JSt → Bool
  | .copying | .checked => true
  | _ => false

/-- A copy job, with the instance and the claimer it read when it started dumping. -/
structure Job where
  st : JSt
  target : Nat
  claimer : Nat
  deriving DecidableEq, Repr

/-- The fixed facts of a run. -/
structure Params where
  /-- Customers with a mandate or credit from the start. -/
  card : Nat → Bool
  /-- `Trials:ExtendDays > 0`. -/
  keepFreeOn : Bool
  /-- The claim's save is conditional on both tokens (the fix of #323). -/
  claimChecks : Bool

/-- The trial claimed here, its instances, requests and jobs, the reaper's run, and the other
trials' keep-free. -/
structure State where
  row : Row
  phase : Phase
  /-- Who keeps each trial free; trial 0 is the one claimed here. -/
  ext : Nat → Option Nat
  cby : Option Nat
  cinst : Option Nat
  /-- `ClaimedAt` is set: the data arrived. -/
  copied : Bool
  /-- A claimer whose copy never finished was told the trial was deleted. -/
  told : Bool
  insts : Nat → Option Inst
  ninst : Nat
  canPay : Nat → Bool
  reqs : Nat → Option Req
  nreq : Nat
  jobs : Nat → Option Job
  njob : Nat
  /-- The reaper is between its load and its end. -/
  rpc : Bool
  /-- The trial is in the run's list, past its time as loaded. -/
  due : Bool
  seenCby : Option Nat
  seenCopied : Bool
  /-- A token changed since the reaper's load. -/
  reapStale : Bool
  /-- The run took the trial (moved `ClaimUntil`). -/
  taken : Bool

/-- Nothing started. -/
def init (P : Params) : State :=
  ⟨.none, .«open», fun _ => none, none, none, false, false, fun _ => none, 0, P.card,
    fun _ => none, 0, fun _ => none, 0, false, false, none, false, false, false⟩

/-- A token of the trial changes: every read of it from before is out of date. -/
def tokens (s : State) : State :=
  { s with reqs := fun k => (s.reqs k).map fun r => { r with stale := true }, reapStale := true }

/-- The copy waits for this claim: claimed into an instance, not copied, not dropped. -/
def waiting (s : State) : Bool := s.cinst.isSome && s.cby.isSome && !s.copied && s.row == .live

/-- Past its time, as the reaper's list says (`TrialReaper.cs:46-49`). -/
def pastTime (s : State) : Bool :=
  s.copied || (s.cby.isNone && !s.phase.claimable) || (s.cby.isSome && s.phase == .graceOver)

/-- The copy's second read, once its dump is up: the trial still waits for this job's instance,
and it is the claimer's. -/
def stillOurs (s : State) (b : Job) : Bool :=
  waiting s && s.cinst == some b.target && s.cby == (s.insts b.target).map Inst.owner

/-- One step: a request, a job, the reaper, or time. -/
inductive Step (P : Params) : State → State → Prop
  | start {s : State} : s.row = .none → Step P s { s with row := .live }
  | keepFree {s : State} (c t : Nat) : P.keepFreeOn = true → s.ext t = none →
      (∀ u, s.ext u ≠ some c) →
      (t = 0 → s.row = .live ∧ s.cby = none ∧ s.phase.claimable = true) →
      Step P s (if t = 0 then tokens { s with ext := upd s.ext 0 (some c), phase := Phase.«open» }
        else { s with ext := upd s.ext t (some c) })
  | addsCard {s : State} (c : Nat) : Step P s { s with canPay := upd s.canPay c true }
  | timePasses {s : State} : s.row ≠ .none → s.phase ≠ .graceOver →
      Step P s { s with phase := s.phase.next }
  | claimFinds {s : State} (c : Nat) : s.row = .live → s.cby = none →
      (s.ext 0 = none ∨ s.ext 0 = some c) → s.phase.claimable = true →
      Step P s { s with reqs := upd s.reqs s.nreq (some ⟨c, .found, false⟩), nreq := s.nreq + 1 }
  | claimMarks {s : State} (k : Nat) (r : Req) : s.reqs k = some r → r.pc = .found →
      Step P s (if r.stale && P.claimChecks then { s with reqs := upd s.reqs k (some { r with pc := .done }) }
        else let t := tokens { s with cby := some r.who }
          { t with reqs := upd t.reqs k (some { r with pc := .marked, stale := true }) })
  | claimCreates {s : State} (k : Nat) (r : Req) : s.reqs k = some r → r.pc = .marked →
      s.canPay r.who = true →
      Step P s { s with
        insts := upd s.insts s.ninst
          (some ⟨r.who, .creating, 0, false, (s.ext 0).isSome && s.phase == Phase.«open»⟩)
        ninst := s.ninst + 1
        cinst := some s.ninst
        jobs := upd s.jobs s.njob (some ⟨.pending, 0, 0⟩)
        njob := s.njob + 1
        reqs := upd s.reqs k (some { r with pc := .done }) }
  | claimRefused {s : State} (k : Nat) (r : Req) : s.reqs k = some r → r.pc = .marked →
      Step P (s) (let t := tokens { s with cby := none }
        { t with reqs := upd t.reqs k (some { r with pc := .done, stale := true }) })
  | instanceUp {s : State} (i : Nat) (v : Inst) : s.insts i = some v → v.st = .creating →
      Step P s { s with insts := upd s.insts i (some { v with st := .active }) }
  | instanceFails {s : State} (i : Nat) (v : Inst) : s.insts i = some v → v.st = .creating →
      Step P s { s with insts := upd s.insts i (some { v with st := .error }) }
  | jobIdle {s : State} (j : Nat) (b : Job) : s.jobs j = some b → b.st = .pending →
      (∀ k b', s.jobs k = some b' → b'.st.busy = false) → waiting s = false →
      Step P s { s with jobs := upd s.jobs j (some { b with st := .done }) }
  | jobUndo {s : State} (j : Nat) (b : Job) (c : Nat) (v : Inst) : s.jobs j = some b →
      b.st = .pending → (∀ k b', s.jobs k = some b' → b'.st.busy = false) → waiting s = true →
      s.cinst = some c → s.insts c = some v → v.st = .error →
      Step P s (tokens { s with
        jobs := upd s.jobs j (some { b with st := .done })
        cby := none
        cinst := none })
  | jobStarts {s : State} (j : Nat) (b : Job) (c w : Nat) (v : Inst) : s.jobs j = some b →
      b.st = .pending → (∀ k b', s.jobs k = some b' → b'.st.busy = false) → waiting s = true →
      s.cinst = some c → s.cby = some w → s.insts c = some v → v.st = .active →
      Step P s { s with jobs := upd s.jobs j (some ⟨.copying, c, w⟩) }
  | jobChecks {s : State} (j : Nat) (b : Job) : s.jobs j = some b → b.st = .copying →
      Step P s { s with jobs := upd s.jobs j (some { b with st := if stillOurs s b then .checked else .done }) }
  | jobCopies {s : State} (j : Nat) (b : Job) (v : Inst) (dropped : Bool) : s.jobs j = some b →
      b.st = .checked → s.insts b.target = some v → v.data = 0 →
      Step P s { s with
        insts := upd s.insts b.target
          (some { v with data := v.data + 1, wrongOwner := v.wrongOwner || v.owner != b.claimer })
        copied := true
        row := if dropped then .deleted else s.row
        jobs := upd s.jobs j (some { b with st := .done }) }
  | jobCopyFails {s : State} (j : Nat) (b : Job) : s.jobs j = some b → b.st.busy = true →
      Step P s { s with jobs := upd s.jobs j (some { b with st := .done }) }
  | adminRetries {s : State} : waiting s = true →
      Step P s { s with jobs := upd s.jobs s.njob (some ⟨.pending, 0, 0⟩), njob := s.njob + 1 }
  | reapLoads {s : State} : s.rpc = false → s.row = .live →
      Step P s { s with
        rpc := true
        due := pastTime s
        seenCby := s.cby
        seenCopied := s.copied
        reapStale := false
        taken := false }
  | reapTakes {s : State} : s.rpc = true → s.due = true → s.taken = false → s.seenCby = none →
      Step P s (if s.reapStale then { s with due := false } else tokens { s with taken := true })
  | reapDrops {s : State} : s.rpc = true → s.due = true → (s.seenCby.isSome || s.taken) = true →
      Step P s { s with
        row := .deleted
        due := false
        told := s.told || (s.seenCby.isSome && !s.seenCopied) }
  | reapDropFails {s : State} : s.rpc = true → s.due = true → (s.seenCby.isSome || s.taken) = true →
      Step P s { s with due := false }
  | reapEnds {s : State} : s.rpc = true → s.due = false → Step P s { s with rpc := false, taken := false }

/-- The states reachable from `init`. -/
inductive Reachable (P : Params) : State → Prop
  | init : Reachable P (init P)
  | step {s t : State} : Reachable P s → Step P s t → Reachable P t

/-! ## The rules -/

/-- Billing starts only at a claim, for a customer with a card or credit. -/
def BilledOnlyWithCard (s : State) : Prop := ∀ i v, s.insts i = some v → s.canPay v.owner = true

/-- The trial is claimed into one instance (an errored one aside): the customer is billed once. -/
def OneClaimInstance (s : State) : Prop :=
  ∀ i j v w, s.insts i = some v → s.insts j = some w → v.st ≠ .error → w.st ≠ .error → i = j

/-- The trial's data is restored once, into one instance. -/
def DataMovedOnce (s : State) : Prop :=
  (∀ i v, s.insts i = some v → v.data ≤ 1) ∧
  ∀ i j v w, s.insts i = some v → s.insts j = some w → 0 < v.data → 0 < w.data → i = j

/-- The data goes into the instance of whoever the trial is claimed by. -/
def DataToClaimer (s : State) : Prop := ∀ i v, s.insts i = some v → v.wrongOwner = false

/-- A copy never goes on to restore into an instance its data already arrived in. -/
def NoRestoreOverData (s : State) : Prop :=
  ∀ j b, s.jobs j = some b → b.st = .checked → ∃ v, s.insts b.target = some v ∧ v.data = 0

/-- A customer billed for a claim gets the data, or is told the trial was deleted. -/
def ClaimedNotLost (s : State) : Prop :=
  ∀ i v, s.insts i = some v → v.st ≠ .error → s.row = .deleted → v.data = 0 → s.told = true

/-- A customer never keeps two trials free. -/
def OneFreeTrial (s : State) : Prop := ∀ c t u, s.ext t = some c → s.ext u = some c → t = u

/-- As first worded: nothing is billed while the trial is kept free and still open. -/
def BilledOnlyAfterFreeEndsAsWorded (s : State) : Prop :=
  ∀ i v, s.insts i = some v → v.freeLeft = false

/-! ## Reading the maps -/

/-- An entry found after a write is the one written, or an old one at another index. -/
theorem upd_some {α : Type} {f : Nat → Option α} {i k : Nat} {v : Option α} {r : α}
    (h : upd f i v k = some r) : (k = i ∧ v = some r) ∨ (k ≠ i ∧ f k = some r) := by
  unfold upd at h; split at h <;> simp_all

/-- After a token changes, each request is the one before, now out of date. -/
theorem tokens_reqs {s : State} {k : Nat} {r : Req} (h : (tokens s).reqs k = some r) :
    ∃ r0, s.reqs k = some r0 ∧ r = { r0 with stale := true } := by
  simp only [tokens, Option.map_eq_some_iff] at h
  obtain ⟨r0, h0, rfl⟩ := h
  exact ⟨r0, h0, rfl⟩

/-- Time never makes a trial claimable again. -/
theorem Phase.next_late {p : Phase} (h : p.claimable = false) : p.next.claimable = false := by
  cases p <;> simp_all [Phase.next, Phase.claimable]

/-! ## The invariant -/

/-- What holds in every reachable state, with the claim's conditional save. -/
structure Inv (s : State) : Prop where
  card : BilledOnlyWithCard s
  free : OneFreeTrial s
  data1 : ∀ i v, s.insts i = some v → v.data ≤ 1
  wrong : DataToClaimer s
  /-- A request that read the trial with no token changed since saw it unclaimed. -/
  fresh : ∀ k r, s.reqs k = some r → r.pc = .found → r.stale = false → s.cby = none
  /-- A request between its save of "claimed by" and `CreateInstance` is the claimer. -/
  marked : ∀ k r, s.reqs k = some r → r.pc = .marked → s.cby = some r.who ∧ s.cinst = none
  oneMarked : ∀ k k' r r', s.reqs k = some r → s.reqs k' = some r' → r.pc = .marked →
    r'.pc = .marked → k = k'
  cbyNone : s.cby = none → s.cinst = none
  /-- An instance that didn't fail is the one the claim records. -/
  live : ∀ i v, s.insts i = some v → v.st ≠ .error → s.cby ≠ none ∧ s.cinst = some i
  oneBusy : ∀ j j' b b', s.jobs j = some b → s.jobs j' = some b' → b.st.busy = true →
    b'.st.busy = true → j = j'
  /-- A job holding the gate copies for the claim as it stands, into an instance that is up. -/
  busy : ∀ j b, s.jobs j = some b → b.st.busy = true → s.cinst = some b.target ∧
    s.cby = some b.claimer ∧ s.copied = false ∧ ∃ v, s.insts b.target = some v ∧ v.st = .active
  checked : ∀ j b, s.jobs j = some b → b.st = .checked →
    ∃ v, s.insts b.target = some v ∧ v.owner = b.claimer
  dataCopied : ∀ i v, s.insts i = some v → 0 < v.data → s.copied = true ∧ s.cinst = some i
  copied : s.copied = true → s.cby ≠ none ∧
    ∃ c v, s.cinst = some c ∧ s.insts c = some v ∧ 0 < v.data
  /-- A dropped trial: its claimer was told, or its data arrived, or nobody can claim it. -/
  deleted : s.row = .deleted → s.told = true ∨ s.copied = true ∨
    (s.cby = none ∧ ∀ k r, s.reqs k = some r → r.pc = .found → r.stale = true)
  seenCopied : s.rpc = true → s.seenCopied = true → s.copied = true
  seenFresh : s.rpc = true → s.reapStale = false → s.cby = s.seenCby
  due : s.rpc = true → s.due = true → s.seenCby = none → s.phase.claimable = false
  taken : s.rpc = true → s.taken = true → s.cby = none ∧ s.phase.claimable = false ∧
    ∀ k r, s.reqs k = some r → r.pc = .found → r.stale = true

/-- `Inv` holds before the trial starts. -/
theorem inv_init (P : Params) : Inv (init P) where
  card := by intro i v h; simp [init] at h
  free := by intro c t u h; simp [init] at h
  data1 := by intro i v h; simp [init] at h
  wrong := by intro i v h; simp [init] at h
  fresh := by intro k r h; simp [init] at h
  marked := by intro k r h; simp [init] at h
  oneMarked := by intro k k' r r' h; simp [init] at h
  cbyNone := fun _ => rfl
  live := by intro i v h; simp [init] at h
  oneBusy := by intro j j' b b' h; simp [init] at h
  busy := by intro j b h; simp [init] at h
  checked := by intro j b h; simp [init] at h
  dataCopied := by intro i v h; simp [init] at h
  copied := by intro h; simp [init] at h
  deleted := by intro h; simp [init] at h
  seenCopied := by intro h; simp [init] at h
  seenFresh := by intro h; simp [init] at h
  due := by intro h; simp [init] at h
  taken := by intro h; simp [init] at h

/-- With no claim being marked or recorded, no instance is live, no job holds the gate, and
nothing was copied. -/
theorem Inv.unclaimed {s : State} (h : Inv s) (hc : s.cinst = none) :
    (∀ i v, s.insts i = some v → v.st = .error) ∧ (∀ j b, s.jobs j = some b → b.st.busy = false) ∧
    s.copied = false ∧ (∀ i v, s.insts i = some v → v.data = 0) := by
  refine ⟨fun i v hv => ?_, fun j b hb => ?_, ?_, fun i v hv => ?_⟩
  · cases hst : v.st
    all_goals first | rfl | (have := (h.live i v hv (by simp [hst])).2; simp_all)
  · cases hbs : b.st.busy
    · rfl
    · have := (h.busy j b hb hbs).1; simp_all
  · cases hcp : s.copied
    · rfl
    · obtain ⟨_, c, v, hc', _⟩ := h.copied hcp; simp_all
  · cases hd : v.data
    · rfl
    · have := (h.dataCopied i v hv (by omega)).2; simp_all



/-- After a token changes, every request is out of date. -/
theorem tokens_stale {s : State} {k : Nat} {r : Req} (h : (tokens s).reqs k = some r) :
    r.stale = true := by
  obtain ⟨r0, _, rfl⟩ := tokens_reqs h; rfl

/-- Keeping trial `t` free for a customer who keeps no trial free keeps `OneFreeTrial`. -/
theorem free_upd {ext : Nat → Option Nat} {t c : Nat}
    (hf : ∀ c t u, ext t = some c → ext u = some c → t = u)
    (hn : ∀ u, ext u ≠ some c) : ∀ c' a b, upd ext t (some c) a = some c' →
      upd ext t (some c) b = some c' → a = b := by
  intro c' a b ha hb
  rcases upd_some ha with ⟨rfl, ha1⟩ | ⟨hat, ha1⟩ <;> rcases upd_some hb with ⟨rfl, hb1⟩ | ⟨hbt, hb1⟩
  · rfl
  · simp only [Option.some.injEq] at ha1; subst ha1; exact absurd hb1 (hn b)
  · simp only [Option.some.injEq] at hb1; subst hb1; exact absurd ha1 (hn a)
  · exact hf c' a b ha1 hb1

/-- Every step keeps `Inv`, with the claim's conditional save. -/
theorem Inv.step {P : Params} (hP : P.claimChecks = true) {s t : State} (h : Inv s)
    (hst : Step P s t) : Inv t := by
  cases hst with
  | start hr => exact { h with deleted := by intro hd; simp at hd }
  | keepFree c t0 _ hnone hn hguard =>
    split
    · rename_i ht0
      subst ht0
      obtain ⟨hrow, hcby, hcl⟩ := hguard rfl
      exact { h with
        free := free_upd h.free hn
        fresh := fun k r hk _ hs => by simp [tokens_stale hk] at hs
        marked := fun k r hk hm => by
          obtain ⟨r0, h0, rfl⟩ := tokens_reqs hk; exact h.marked k r0 h0 hm
        oneMarked := fun k k' r r' hk hk' hm hm' => by
          obtain ⟨r0, h0, rfl⟩ := tokens_reqs hk; obtain ⟨r1, h1, rfl⟩ := tokens_reqs hk'
          exact h.oneMarked k k' r0 r1 h0 h1 hm hm'
        deleted := by intro hd; simp_all [tokens]
        seenFresh := by intro _ hs; simp [tokens] at hs
        due := by intro hr hd hsc; have := h.due hr hd hsc; simp_all
        taken := by intro hr htk; have := (h.taken hr htk).2.1; simp_all }
    · exact { h with free := free_upd h.free hn }
  | addsCard c =>
    exact { h with
      card := fun i v hv => by
        have := h.card i v hv; simp only [upd_apply]; split <;> simp_all }
  | timePasses _ _ =>
    exact { h with
      due := fun hr hd hs => Phase.next_late (h.due hr hd hs)
      taken := fun hr htk => by
        obtain ⟨a, b, c⟩ := h.taken hr htk; exact ⟨a, Phase.next_late b, c⟩ }
  | claimFinds c hrow hcby _ hcl =>
    have reqs_of : ∀ k r, (upd s.reqs s.nreq (some ⟨c, .found, false⟩)) k = some r →
        (r = ⟨c, .found, false⟩) ∨ s.reqs k = some r := by
      intro k r hk
      rcases upd_some hk with ⟨_, hk⟩ | ⟨_, hk⟩
      · left; simpa using hk.symm
      · right; exact hk
    exact { h with
      fresh := fun k r hk hf hs => by
        rcases reqs_of k r hk with rfl | hk
        · exact hcby
        · exact h.fresh k r hk hf hs
      marked := fun k r hk hm => by
        rcases reqs_of k r hk with rfl | hk
        · simp at hm
        · exact h.marked k r hk hm
      oneMarked := fun k k' r r' hk hk' hm hm' => by
        rcases reqs_of k r hk with rfl | hk
        · simp at hm
        rcases reqs_of k' r' hk' with rfl | hk'
        · simp at hm'
        exact h.oneMarked k k' r r' hk hk' hm hm'
      deleted := by intro hd; simp_all
      taken := by intro hr htk; have := (h.taken hr htk).2.1; simp_all }
  | claimMarks k r hk hf =>
    split
    · rename_i hs
      have reqs_of : ∀ k' r', (upd s.reqs k (some { r with pc := .done })) k' = some r' →
          (r'.pc = .done) ∨ s.reqs k' = some r' := by
        intro k' r' hk'
        rcases upd_some hk' with ⟨_, hk'⟩ | ⟨_, hk'⟩
        · left; simp only [Option.some.injEq] at hk'; rw [← hk']
        · right; exact hk'
      exact { h with
        fresh := fun k' r' hk' hf' hs' => by
          rcases reqs_of k' r' hk' with hd | hk'
          · simp_all
          · exact h.fresh k' r' hk' hf' hs'
        marked := fun k' r' hk' hm => by
          rcases reqs_of k' r' hk' with hd | hk'
          · simp_all
          · exact h.marked k' r' hk' hm
        oneMarked := fun k1 k2 r1 r2 h1 h2 hm1 hm2 => by
          rcases reqs_of k1 r1 h1 with hd | h1
          · simp_all
          rcases reqs_of k2 r2 h2 with hd | h2
          · simp_all
          exact h.oneMarked k1 k2 r1 r2 h1 h2 hm1 hm2
        deleted := fun hd => by
          rcases h.deleted hd with ht | hc | ⟨hc, hall⟩
          · exact .inl ht
          · exact .inr (.inl hc)
          · refine .inr (.inr ⟨hc, fun k' r' hk' hf' => ?_⟩)
            rcases reqs_of k' r' hk' with hd' | hk'
            · simp_all
            · exact hall k' r' hk' hf'
        taken := fun hr htk => by
          obtain ⟨a, b, hall⟩ := h.taken hr htk
          refine ⟨a, b, fun k' r' hk' hf' => ?_⟩
          rcases reqs_of k' r' hk' with hd' | hk'
          · simp_all
          · exact hall k' r' hk' hf' }
    · rename_i hs
      have hfresh : r.stale = false := by simp_all
      have hcby : s.cby = none := h.fresh k r hk hf hfresh
      have hci : s.cinst = none := h.cbyNone hcby
      obtain ⟨hdead, hidle, hnc, hnodata⟩ := h.unclaimed hci
      have reqs_of : ∀ k' r', (upd (tokens { s with cby := some r.who }).reqs k
          (some { r with pc := .marked, stale := true })) k' = some r' →
          (k' = k ∧ r' = { r with pc := .marked, stale := true }) ∨
          (k' ≠ k ∧ ∃ r0, s.reqs k' = some r0 ∧ r' = { r0 with stale := true }) := by
        intro k' r' hk'
        rcases upd_some hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; simp only [Option.some.injEq] at h2; exact ⟨h1, h2.symm⟩
        · right; exact ⟨h1, tokens_reqs h2⟩
      exact {
        card := h.card
        free := h.free
        data1 := h.data1
        wrong := h.wrong
        fresh := fun k' r' hk' _ hs' => by
          rcases reqs_of k' r' hk' with ⟨_, rfl⟩ | ⟨_, r0, _, rfl⟩ <;> simp at hs'
        marked := fun k' r' hk' hm => by
          rcases reqs_of k' r' hk' with ⟨_, rfl⟩ | ⟨_, r0, h0, rfl⟩
          · exact ⟨rfl, hci⟩
          · have := (h.marked k' r0 h0 hm).1; simp_all
        oneMarked := fun k1 k2 r1 r2 h1 h2 hm1 hm2 => by
          rcases reqs_of k1 r1 h1 with ⟨rfl, _⟩ | ⟨_, r0, h0, rfl⟩
          · rcases reqs_of k2 r2 h2 with ⟨rfl, _⟩ | ⟨_, r3, h3, rfl⟩
            · rfl
            · have := (h.marked k2 r3 h3 hm2).1; simp_all
          · have := (h.marked k1 r0 h0 hm1).1; simp_all
        cbyNone := by intro hc; simp [tokens] at hc
        live := fun i v hv hne => absurd (hdead i v hv) hne
        oneBusy := fun j j' b b' hb _ hbb _ => by have := hidle j b hb; simp_all [tokens]
        busy := fun j b hb hbb => by have := hidle j b hb; simp_all [tokens]
        checked := fun j b hb hc => by have := hidle j b hb; simp_all [JSt.busy, tokens]
        dataCopied := fun i v hv hd => by have := hnodata i v hv; simp_all [tokens]
        copied := fun hc => by simp_all [tokens]
        deleted := fun hd => by
          rcases h.deleted hd with ht | hc | ⟨_, hall⟩
          · exact .inl ht
          · exact .inr (.inl hc)
          · have := hall k r hk hf; simp_all
        seenCopied := fun hr hsc => h.seenCopied hr hsc
        seenFresh := by intro _ hs'; simp [tokens] at hs'
        due := fun hr hd hsc => h.due hr hd hsc
        taken := fun hr htk => by
          have := (h.taken hr htk).2.2 k r hk hf; simp_all }
  | claimCreates k r hk hm hpay =>
    obtain ⟨hcby, hci⟩ := h.marked k r hk hm
    obtain ⟨hdead, hidle, hnc, hnodata⟩ := h.unclaimed hci
    have reqs_of : ∀ k' r', (upd s.reqs k (some { r with pc := .done })) k' = some r' →
        (r'.pc = .done) ∨ (k' ≠ k ∧ s.reqs k' = some r') := by
      intro k' r' hk'
      rcases upd_some hk' with ⟨_, hk'⟩ | ⟨h1, hk'⟩
      · left; simp only [Option.some.injEq] at hk'; rw [← hk']
      · right; exact ⟨h1, hk'⟩
    have insts_of : ∀ i v, (upd s.insts s.ninst
        (some ⟨r.who, .creating, 0, false, (s.ext 0).isSome && s.phase == Phase.«open»⟩)) i = some v →
        (i = s.ninst ∧ v = ⟨r.who, .creating, 0, false, (s.ext 0).isSome && s.phase == Phase.«open»⟩) ∨
        (i ≠ s.ninst ∧ s.insts i = some v) := by
      intro i v hv
      rcases upd_some hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp only [Option.some.injEq] at h2; exact ⟨h1, h2.symm⟩
      · right; exact ⟨h1, h2⟩
    have jobs_of : ∀ j b, (upd s.jobs s.njob (some ⟨.pending, 0, 0⟩)) j = some b →
        b.st = .pending ∨ s.jobs j = some b := by
      intro j b hb
      rcases upd_some hb with ⟨_, h2⟩ | ⟨_, h2⟩
      · left; simp only [Option.some.injEq] at h2; rw [← h2]
      · right; exact h2
    exact {
      card := fun i v hv => by
        rcases insts_of i v hv with ⟨_, rfl⟩ | ⟨_, hv⟩
        · exact hpay
        · exact h.card i v hv
      free := h.free
      data1 := fun i v hv => by
        rcases insts_of i v hv with ⟨_, rfl⟩ | ⟨_, hv⟩
        · simp
        · exact h.data1 i v hv
      wrong := fun i v hv => by
        rcases insts_of i v hv with ⟨_, rfl⟩ | ⟨_, hv⟩
        · rfl
        · exact h.wrong i v hv
      fresh := fun k' r' hk' hf' hs' => by
        rcases reqs_of k' r' hk' with hd | ⟨_, hk'⟩
        · simp_all
        · have := h.fresh k' r' hk' hf' hs'; simp_all
      marked := fun k' r' hk' hm' => by
        rcases reqs_of k' r' hk' with hd | ⟨hne, hk'⟩
        · simp_all
        · exact absurd (h.oneMarked k' k r' r hk' hk hm' hm) hne
      oneMarked := fun k1 k2 r1 r2 h1 h2 hm1 hm2 => by
        rcases reqs_of k1 r1 h1 with hd | ⟨hne, h1⟩
        · simp_all
        · exact absurd (h.oneMarked k1 k r1 r h1 hk hm1 hm) hne
      cbyNone := by intro hc; simp_all
      live := fun i v hv hne => by
        rcases insts_of i v hv with ⟨rfl, rfl⟩ | ⟨_, hv⟩
        · exact ⟨by simp [hcby], rfl⟩
        · exact absurd (hdead i v hv) hne
      oneBusy := fun j j' b b' hb hb' hbb hbb' => by
        rcases jobs_of j b hb with hp | hb
        · simp [hp, JSt.busy] at hbb
        · have := hidle j b hb; simp_all
      busy := fun j b hb hbb => by
        rcases jobs_of j b hb with hp | hb
        · simp [hp, JSt.busy] at hbb
        · have := hidle j b hb; simp_all
      checked := fun j b hb hc => by
        rcases jobs_of j b hb with hp | hb
        · simp_all
        · have := hidle j b hb; simp_all [JSt.busy]
      dataCopied := fun i v hv hd => by
        rcases insts_of i v hv with ⟨_, rfl⟩ | ⟨_, hv⟩
        · simp at hd
        · have := hnodata i v hv; omega
      copied := fun hc => by simp_all
      deleted := fun hd => by
        rcases h.deleted hd with ht | hc | ⟨hc, _⟩
        · exact .inl ht
        · simp_all
        · simp_all
      seenCopied := fun hr hsc => h.seenCopied hr hsc
      seenFresh := fun hr hs' => h.seenFresh hr hs'
      due := fun hr hd hsc => h.due hr hd hsc
      taken := fun hr htk => by have := (h.taken hr htk).1; simp_all }
  | claimRefused k r hk hm =>
    obtain ⟨hcby, hci⟩ := h.marked k r hk hm
    obtain ⟨hdead, hidle, hnc, hnodata⟩ := h.unclaimed hci
    have reqs_of : ∀ k' r', (upd (tokens { s with cby := none }).reqs k
        (some { r with pc := .done, stale := true })) k' = some r' →
        (r'.pc = .done ∧ r'.stale = true) ∨
        (k' ≠ k ∧ ∃ r0, s.reqs k' = some r0 ∧ r' = { r0 with stale := true }) := by
      intro k' r' hk'
      rcases upd_some hk' with ⟨_, h2⟩ | ⟨h1, h2⟩
      · left; simp only [Option.some.injEq] at h2; rw [← h2]; exact ⟨rfl, rfl⟩
      · right; exact ⟨h1, tokens_reqs h2⟩
    exact {
      card := h.card
      free := h.free
      data1 := h.data1
      wrong := h.wrong
      fresh := fun k' r' hk' _ hs' => by
        rcases reqs_of k' r' hk' with ⟨_, h2⟩ | ⟨_, r0, _, rfl⟩ <;> simp_all
      marked := fun k' r' hk' hm' => by
        rcases reqs_of k' r' hk' with ⟨h1, _⟩ | ⟨hne, r0, h0, rfl⟩
        · simp_all
        · exact absurd (h.oneMarked k' k r0 r h0 hk hm' hm) hne
      oneMarked := fun k1 k2 r1 r2 h1 h2 hm1 hm2 => by
        rcases reqs_of k1 r1 h1 with ⟨h3, _⟩ | ⟨hne, r0, h0, rfl⟩
        · simp_all
        · exact absurd (h.oneMarked k1 k r0 r h0 hk hm1 hm) hne
      cbyNone := fun _ => hci
      live := fun i v hv hne => absurd (hdead i v hv) hne
      oneBusy := fun j j' b b' hb _ hbb _ => by have := hidle j b hb; simp_all [tokens]
      busy := fun j b hb hbb => by have := hidle j b hb; simp_all [tokens]
      checked := fun j b hb hc => by have := hidle j b hb; simp_all [JSt.busy, tokens]
      dataCopied := fun i v hv hd => by have := hnodata i v hv; simp_all [tokens]
      copied := fun hc => by simp_all [tokens]
      deleted := fun hd => by
        rcases h.deleted hd with ht | hc | ⟨hc, _⟩
        · exact .inl ht
        · simp_all
        · simp_all
      seenCopied := fun hr hsc => h.seenCopied hr hsc
      seenFresh := by intro _ hs'; simp [tokens] at hs'
      due := fun hr hd hsc => h.due hr hd hsc
      taken := fun hr htk => by have := (h.taken hr htk).1; simp_all }
  | instanceUp i v hv hc =>
    have insts_of : ∀ i' v', (upd s.insts i (some { v with st := .active })) i' = some v' →
        (i' = i ∧ v' = { v with st := .active }) ∨ (i' ≠ i ∧ s.insts i' = some v') := by
      intro i' v' hv'
      rcases upd_some hv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp only [Option.some.injEq] at h2; exact ⟨h1, h2.symm⟩
      · right; exact ⟨h1, h2⟩
    exact { h with
      card := fun i' v' hv' => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.card i' v hv
        · exact h.card i' v' hv'
      data1 := fun i' v' hv' => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.data1 i' v hv
        · exact h.data1 i' v' hv'
      wrong := fun i' v' hv' => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.wrong i' v hv
        · exact h.wrong i' v' hv'
      live := fun i' v' hv' hne => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.live i' v hv (by simp [hc])
        · exact h.live i' v' hv' hne
      busy := fun j b hb hbb => by
        obtain ⟨a1, a2, a3, w, hw, hwa⟩ := h.busy j b hb hbb
        refine ⟨a1, a2, a3, ?_⟩
        by_cases he : b.target = i
        · subst he; simp_all
        · exact ⟨w, by simp [upd_apply, he, hw], hwa⟩
      checked := fun j b hb hcb => by
        obtain ⟨w, hw, hwo⟩ := h.checked j b hb hcb
        by_cases he : b.target = i
        · subst he; simp_all
        · exact ⟨w, by simp [upd_apply, he, hw], hwo⟩
      dataCopied := fun i' v' hv' hd => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.dataCopied i' v hv hd
        · exact h.dataCopied i' v' hv' hd
      copied := fun hcp => by
        obtain ⟨a, c, w, hcw, hw, hd⟩ := h.copied hcp
        refine ⟨a, c, ?_⟩
        by_cases he : c = i
        · subst he; simp_all
        · exact ⟨w, hcw, by simp [upd_apply, he, hw], hd⟩ }
  | instanceFails i v hv hc =>
    have insts_of : ∀ i' v', (upd s.insts i (some { v with st := .error })) i' = some v' →
        (i' = i ∧ v' = { v with st := .error }) ∨ (i' ≠ i ∧ s.insts i' = some v') := by
      intro i' v' hv'
      rcases upd_some hv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp only [Option.some.injEq] at h2; exact ⟨h1, h2.symm⟩
      · right; exact ⟨h1, h2⟩
    exact { h with
      card := fun i' v' hv' => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.card i' v hv
        · exact h.card i' v' hv'
      data1 := fun i' v' hv' => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.data1 i' v hv
        · exact h.data1 i' v' hv'
      wrong := fun i' v' hv' => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.wrong i' v hv
        · exact h.wrong i' v' hv'
      live := fun i' v' hv' hne => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · simp at hne
        · exact h.live i' v' hv' hne
      busy := fun j b hb hbb => by
        obtain ⟨a1, a2, a3, w, hw, hwa⟩ := h.busy j b hb hbb
        refine ⟨a1, a2, a3, ?_⟩
        by_cases he : b.target = i
        · subst he; simp_all
        · exact ⟨w, by simp [upd_apply, he, hw], hwa⟩
      checked := fun j b hb hcb => by
        obtain ⟨w, hw, hwo⟩ := h.checked j b hb hcb
        by_cases he : b.target = i
        · subst he; simp_all
        · exact ⟨w, by simp [upd_apply, he, hw], hwo⟩
      dataCopied := fun i' v' hv' hd => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.dataCopied i' v hv hd
        · exact h.dataCopied i' v' hv' hd
      copied := fun hcp => by
        obtain ⟨a, c, w, hcw, hw, hd⟩ := h.copied hcp
        refine ⟨a, c, ?_⟩
        by_cases he : c = i
        · subst he; simp_all
        · exact ⟨w, hcw, by simp [upd_apply, he, hw], hd⟩ }
  | jobIdle j b hb hp hfree _ =>
    have jobs_of : ∀ j' b', (upd s.jobs j (some { b with st := .done })) j' = some b' →
        b'.st = .done ∨ s.jobs j' = some b' := by
      intro j' b' hb'
      rcases upd_some hb' with ⟨_, h2⟩ | ⟨_, h2⟩
      · left; simp only [Option.some.injEq] at h2; rw [← h2]
      · right; exact h2
    exact { h with
      oneBusy := fun j1 j2 b1 b2 h1 h2 hb1 hb2 => by
        rcases jobs_of j1 b1 h1 with hd | h1
        · simp [hd, JSt.busy] at hb1
        rcases jobs_of j2 b2 h2 with hd | h2
        · simp [hd, JSt.busy] at hb2
        exact h.oneBusy j1 j2 b1 b2 h1 h2 hb1 hb2
      busy := fun j' b' hb' hbb => by
        rcases jobs_of j' b' hb' with hd | hb'
        · simp [hd, JSt.busy] at hbb
        · exact h.busy j' b' hb' hbb
      checked := fun j' b' hb' hc => by
        rcases jobs_of j' b' hb' with hd | hb'
        · simp_all
        · exact h.checked j' b' hb' hc }
  | jobUndo j b c v hb hp hfree hw hc hv he =>
    have hcopied : s.copied = false := by simp_all [waiting]
    have hdead : ∀ i v', s.insts i = some v' → v'.st = .error := by
      intro i v' hv'
      cases hst : v'.st
      all_goals first | rfl | (have := (h.live i v' hv' (by simp [hst])).2; simp_all)
    have hnodata : ∀ i v', s.insts i = some v' → v'.data = 0 := by
      intro i v' hv'
      cases hd : v'.data
      · rfl
      · have := (h.dataCopied i v' hv' (by omega)).1; simp_all
    have nomarked : ∀ k r, s.reqs k = some r → r.pc ≠ .marked := by
      intro k r hk hm; have := (h.marked k r hk hm).2; simp_all
    exact {
      card := h.card
      free := h.free
      data1 := h.data1
      wrong := h.wrong
      fresh := fun k r hk _ hs => by simp [tokens_stale hk] at hs
      marked := fun k r hk hm => by
        obtain ⟨r0, h0, rfl⟩ := tokens_reqs hk; exact absurd hm (nomarked k r0 h0)
      oneMarked := fun k k' r r' hk _ hm _ => by
        obtain ⟨r0, h0, rfl⟩ := tokens_reqs hk; exact absurd hm (nomarked k r0 h0)
      cbyNone := fun _ => rfl
      live := fun i v' hv' hne => absurd (hdead i v' hv') hne
      oneBusy := fun j1 j2 b1 b2 h1 _ hb1 _ => by
        simp only [tokens] at h1
        rcases upd_some h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · simp only [Option.some.injEq] at h1; rw [← h1] at hb1; simp [JSt.busy] at hb1
        · have := hfree j1 b1 h1; simp_all
      busy := fun j1 b1 h1 hb1 => by
        simp only [tokens] at h1
        rcases upd_some h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · simp only [Option.some.injEq] at h1; rw [← h1] at hb1; simp [JSt.busy] at hb1
        · have := hfree j1 b1 h1; simp_all
      checked := fun j1 b1 h1 hc1 => by
        simp only [tokens] at h1
        rcases upd_some h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · simp only [Option.some.injEq] at h1; rw [← h1] at hc1; simp at hc1
        · have := hfree j1 b1 h1; simp_all [JSt.busy]
      dataCopied := fun i v' hv' hd => by have := hnodata i v' hv'; simp_all [tokens]
      copied := fun hcp => by simp_all [tokens]
      deleted := fun hd => by simp_all [tokens, waiting]
      seenCopied := fun hr hsc => by have := h.seenCopied hr hsc; simp_all
      seenFresh := by intro _ hs; simp [tokens] at hs
      due := fun hr hd hsc => h.due hr hd hsc
      taken := fun hr htk => by
        obtain ⟨_, b2, _⟩ := h.taken hr htk
        exact ⟨rfl, b2, fun k r hk _ => tokens_stale hk⟩ }
  | jobStarts j b c w v hb hp hfree hw hc hcw hv hva =>
    have hcopied : s.copied = false := by simp_all [waiting]
    have jobs_of : ∀ j' b', (upd s.jobs j (some ⟨.copying, c, w⟩)) j' = some b' →
        (j' = j ∧ b' = ⟨.copying, c, w⟩) ∨ (j' ≠ j ∧ s.jobs j' = some b') := by
      intro j' b' hb'
      rcases upd_some hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp only [Option.some.injEq] at h2; exact ⟨h1, h2.symm⟩
      · right; exact ⟨h1, h2⟩
    exact { h with
      oneBusy := fun j1 j2 b1 b2 h1 h2 hb1 hb2 => by
        rcases jobs_of j1 b1 h1 with ⟨rfl, _⟩ | ⟨_, h1⟩
        · rcases jobs_of j2 b2 h2 with ⟨rfl, _⟩ | ⟨_, h2⟩
          · rfl
          · have := hfree j2 b2 h2; simp_all
        · have := hfree j1 b1 h1; simp_all
      busy := fun j1 b1 h1 hb1 => by
        rcases jobs_of j1 b1 h1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
        · exact ⟨hc, hcw, hcopied, v, hv, hva⟩
        · have := hfree j1 b1 h1; simp_all
      checked := fun j1 b1 h1 hc1 => by
        rcases jobs_of j1 b1 h1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
        · simp at hc1
        · have := hfree j1 b1 h1; simp_all [JSt.busy] }
  | jobChecks j b hb hcp =>
    have hbusy := h.busy j b hb (by simp [hcp, JSt.busy])
    have jobs_of : ∀ j' b',
        (upd s.jobs j (some { b with st := if stillOurs s b then .checked else .done })) j' = some b' →
        (j' = j ∧ b' = { b with st := if stillOurs s b then .checked else .done }) ∨
        (j' ≠ j ∧ s.jobs j' = some b') := by
      intro j' b' hb'
      rcases upd_some hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp only [Option.some.injEq] at h2; exact ⟨h1, h2.symm⟩
      · right; exact ⟨h1, h2⟩
    exact { h with
      oneBusy := fun j1 j2 b1 b2 h1 h2 hb1 hb2 => by
        rcases jobs_of j1 b1 h1 with ⟨rfl, rfl⟩ | ⟨hne1, g1⟩
        · rcases jobs_of j2 b2 h2 with ⟨rfl, rfl⟩ | ⟨hne2, g2⟩
          · rfl
          · exact (h.oneBusy _ _ b2 b g2 hb hb2 (by simp [hcp, JSt.busy])).symm
        · rcases jobs_of j2 b2 h2 with ⟨rfl, rfl⟩ | ⟨hne2, g2⟩
          · exact h.oneBusy _ _ b1 b g1 hb hb1 (by simp [hcp, JSt.busy])
          · exact h.oneBusy j1 j2 b1 b2 g1 g2 hb1 hb2
      busy := fun j1 b1 h1 hb1 => by
        rcases jobs_of j1 b1 h1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
        · exact hbusy
        · exact h.busy j1 b1 h1 hb1
      checked := fun j1 b1 h1 hc1 => by
        rcases jobs_of j1 b1 h1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
        · obtain ⟨_, hcl, _, v, hv, _⟩ := hbusy
          refine ⟨v, hv, ?_⟩
          by_cases hs : stillOurs s b = true
          · simp only [stillOurs, Bool.and_eq_true, beq_iff_eq, hv, Option.map_some, hcl,
              Option.some.injEq] at hs
            exact hs.2.symm
          · simp [hs] at hc1
        · exact h.checked j1 b1 h1 hc1 }
  | jobCopies j b v dropped hb hc hv hd0 =>
    obtain ⟨hci, hcl, hnc, w, hw, hwa⟩ := h.busy j b hb (by simp [hc, JSt.busy])
    obtain ⟨w', hw', hown⟩ := h.checked j b hb hc
    have hvw : v = w := by rw [hv] at hw; exact Option.some.inj hw
    subst hvw
    have hvw' : v = w' := by rw [hv] at hw'; exact Option.some.inj hw'
    subst hvw'
    have hnodata : ∀ i v', s.insts i = some v' → v'.data = 0 := by
      intro i v' hv'
      cases hd : v'.data
      · rfl
      · have := (h.dataCopied i v' hv' (by omega)).1; simp_all
    have insts_of : ∀ i' v', (upd s.insts b.target (some { v with
          data := v.data + 1
          wrongOwner := v.wrongOwner || v.owner != b.claimer })) i' = some v' →
        (i' = b.target ∧ v' = { v with
          data := v.data + 1
          wrongOwner := v.wrongOwner || v.owner != b.claimer }) ∨
        (i' ≠ b.target ∧ s.insts i' = some v') := by
      intro i' v' hv'
      rcases upd_some hv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp only [Option.some.injEq] at h2; exact ⟨h1, h2.symm⟩
      · right; exact ⟨h1, h2⟩
    have jobs_of : ∀ j' b', (upd s.jobs j (some { b with st := .done })) j' = some b' →
        b'.st = .done ∨ (j' ≠ j ∧ s.jobs j' = some b') := by
      intro j' b' hb'
      rcases upd_some hb' with ⟨_, h2⟩ | ⟨h1, h2⟩
      · left; simp only [Option.some.injEq] at h2; rw [← h2]
      · right; exact ⟨h1, h2⟩
    have otherIdle : ∀ j' b', j' ≠ j → s.jobs j' = some b' → b'.st.busy = false := by
      intro j' b' hne hb'
      cases hbb : b'.st.busy
      · rfl
      · exact absurd (h.oneBusy j' j b' b hb' hb hbb (by simp [hc, JSt.busy])) hne
    exact {
      card := fun i' v' hv' => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.card _ v hv
        · exact h.card i' v' hv'
      free := h.free
      data1 := fun i' v' hv' => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · simp [hd0]
        · exact h.data1 i' v' hv'
      wrong := fun i' v' hv' => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · simp [h.wrong _ v hv, hown]
        · exact h.wrong i' v' hv'
      fresh := h.fresh
      marked := h.marked
      oneMarked := h.oneMarked
      cbyNone := h.cbyNone
      live := fun i' v' hv' hne => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact h.live _ v hv (by simp [hwa])
        · exact h.live i' v' hv' hne
      oneBusy := fun j1 j2 b1 b2 h1 h2 hb1 hb2 => by
        rcases jobs_of j1 b1 h1 with hd | ⟨hne, h1⟩
        · simp [hd, JSt.busy] at hb1
        · exact absurd (otherIdle j1 b1 hne h1) (by simp [hb1])
      busy := fun j1 b1 h1 hb1 => by
        rcases jobs_of j1 b1 h1 with hd | ⟨hne, h1⟩
        · simp [hd, JSt.busy] at hb1
        · exact absurd (otherIdle j1 b1 hne h1) (by simp [hb1])
      checked := fun j1 b1 h1 hc1 => by
        rcases jobs_of j1 b1 h1 with hd | ⟨hne, h1⟩
        · simp_all
        · have := otherIdle j1 b1 hne h1; simp_all [JSt.busy]
      dataCopied := fun i' v' hv' hd => by
        rcases insts_of i' v' hv' with ⟨rfl, rfl⟩ | ⟨_, hv'⟩
        · exact ⟨rfl, hci⟩
        · have := hnodata i' v' hv'; omega
      copied := fun _ => ⟨by simp [hcl], b.target, _, hci, upd_same _ _ _, by simp⟩
      deleted := fun _ => .inr (.inl rfl)
      seenCopied := fun _ _ => rfl
      seenFresh := h.seenFresh
      due := h.due
      taken := h.taken }
  | jobCopyFails j b hb hbb =>
    have jobs_of : ∀ j' b', (upd s.jobs j (some { b with st := .done })) j' = some b' →
        b'.st = .done ∨ s.jobs j' = some b' := by
      intro j' b' hb'
      rcases upd_some hb' with ⟨_, h2⟩ | ⟨_, h2⟩
      · left; simp only [Option.some.injEq] at h2; rw [← h2]
      · right; exact h2
    exact { h with
      oneBusy := fun j1 j2 b1 b2 h1 h2 hb1 hb2 => by
        rcases jobs_of j1 b1 h1 with hd | h1
        · simp [hd, JSt.busy] at hb1
        rcases jobs_of j2 b2 h2 with hd | h2
        · simp [hd, JSt.busy] at hb2
        exact h.oneBusy j1 j2 b1 b2 h1 h2 hb1 hb2
      busy := fun j' b' hb' hbb' => by
        rcases jobs_of j' b' hb' with hd | hb'
        · simp [hd, JSt.busy] at hbb'
        · exact h.busy j' b' hb' hbb'
      checked := fun j' b' hb' hc => by
        rcases jobs_of j' b' hb' with hd | hb'
        · simp_all
        · exact h.checked j' b' hb' hc }
  | adminRetries _ =>
    have jobs_of : ∀ j' b', (upd s.jobs s.njob (some ⟨.pending, 0, 0⟩)) j' = some b' →
        b'.st = .pending ∨ s.jobs j' = some b' := by
      intro j' b' hb'
      rcases upd_some hb' with ⟨_, h2⟩ | ⟨_, h2⟩
      · left; simp only [Option.some.injEq] at h2; rw [← h2]
      · right; exact h2
    exact { h with
      oneBusy := fun j1 j2 b1 b2 h1 h2 hb1 hb2 => by
        rcases jobs_of j1 b1 h1 with hd | h1
        · simp [hd, JSt.busy] at hb1
        rcases jobs_of j2 b2 h2 with hd | h2
        · simp [hd, JSt.busy] at hb2
        exact h.oneBusy j1 j2 b1 b2 h1 h2 hb1 hb2
      busy := fun j' b' hb' hbb' => by
        rcases jobs_of j' b' hb' with hd | hb'
        · simp [hd, JSt.busy] at hbb'
        · exact h.busy j' b' hb' hbb'
      checked := fun j' b' hb' hc => by
        rcases jobs_of j' b' hb' with hd | hb'
        · simp_all
        · exact h.checked j' b' hb' hc }
  | reapLoads hr hrow =>
    exact { h with
      deleted := by intro hd; simp_all
      seenCopied := fun _ hsc => hsc
      seenFresh := fun _ _ => rfl
      due := fun _ hd hsc => by
        simp only at hd hsc
        cases hc : s.copied
        · simp_all [pastTime]
        · have := (h.copied hc).1; simp_all
      taken := by intro _ htk; simp at htk }
  | reapTakes hr hd htk hsc =>
    split
    · exact { h with
        due := by intro _ hd'; simp at hd'
        taken := fun hr' htk' => h.taken hr' htk' }
    · rename_i hst
      have hcby : s.cby = none := by rw [h.seenFresh hr (by simpa using hst), hsc]
      exact { h with
        fresh := fun k r hk _ hs => by simp [tokens_stale hk] at hs
        marked := fun k r hk hm => by
          obtain ⟨r0, h0, rfl⟩ := tokens_reqs hk; exact h.marked k r0 h0 hm
        oneMarked := fun k k' r r' hk hk' hm hm' => by
          obtain ⟨r0, h0, rfl⟩ := tokens_reqs hk; obtain ⟨r1, h1, rfl⟩ := tokens_reqs hk'
          exact h.oneMarked k k' r0 r1 h0 h1 hm hm'
        deleted := fun hdl => by
          rcases h.deleted hdl with ht | hc | ⟨hc, _⟩
          · exact .inl ht
          · exact .inr (.inl hc)
          · exact .inr (.inr ⟨hc, fun k r hk _ => tokens_stale hk⟩)
        seenFresh := by intro _ hs; simp [tokens] at hs
        taken := fun _ _ => ⟨hcby, h.due hr hd hsc, fun k r hk _ => tokens_stale hk⟩ }
  | reapDrops hr hd hg =>
    exact { h with
      deleted := fun _ => by
        cases hsc : s.seenCby with
        | none =>
          have htk : s.taken = true := by simpa [hsc] using hg
          obtain ⟨a, _, c⟩ := h.taken hr htk
          exact .inr (.inr ⟨a, c⟩)
        | some w =>
          cases hcp : s.seenCopied with
          | false => exact .inl (by simp)
          | true => exact .inr (.inl (h.seenCopied hr hcp))
      due := by intro _ hd'; simp at hd' }
  | reapDropFails hr hd _ =>
    exact { h with due := by intro _ hd'; simp at hd' }
  | reapEnds hr hd =>
    exact { h with
      seenCopied := by intro hr'; simp at hr'
      seenFresh := by intro hr'; simp at hr'
      due := by intro hr'; simp at hr'
      taken := by intro hr'; simp at hr' }


/-- `Inv` holds in every reachable state, with the claim's conditional save. -/
theorem inv_reachable {P : Params} (hP : P.claimChecks = true) {s : State} (h : Reachable P s) :
    Inv s := by
  induction h with
  | init => exact inv_init P
  | step _ hst ih => exact ih.step hP hst

/-! ## The rules, for every run -/

/-- **Billed only with a card.** An instance is created by a claim only for a customer with a
mandate or credit (`BillingGate`), and a way to pay is never taken away here. -/
theorem billedOnlyWithCard_invariant {P : Params} (hP : P.claimChecks = true) {s : State}
    (h : Reachable P s) : BilledOnlyWithCard s :=
  (inv_reachable hP h).card

/-- **One instance per claim.** The trial is claimed into at most one instance that didn't fail,
however many requests claim it at once: the save of "claimed by" goes through for one of them,
and the others get a 409 before `CreateInstance`. -/
theorem oneClaimInstance_invariant {P : Params} (hP : P.claimChecks = true) {s : State}
    (h : Reachable P s) : OneClaimInstance s := by
  intro i j v w hv hw hve hwe
  have hi := ((inv_reachable hP h).live i v hv hve).2
  have hj := ((inv_reachable hP h).live j w hw hwe).2
  rw [hi] at hj; exact Option.some.inj hj

/-- **The data moves once.** The trial's data is restored at most once, into one instance: one
copy job holds the trial's gate at a time, and a job restores only while the data hasn't
arrived. -/
theorem dataMovedOnce_invariant {P : Params} (hP : P.claimChecks = true) {s : State}
    (h : Reachable P s) : DataMovedOnce s := by
  have I := inv_reachable hP h
  refine ⟨I.data1, fun i j v w hv hw hvd hwd => ?_⟩
  have hi := (I.dataCopied i v hv hvd).2
  have hj := (I.dataCopied j w hw hwd).2
  rw [hi] at hj; exact Option.some.inj hj

/-- **The data goes to the claimer.** Every restore is into the instance of the customer the
trial is claimed by: the copy job reads the claim again once its dump is up. -/
theorem dataToClaimer_invariant {P : Params} (hP : P.claimChecks = true) {s : State}
    (h : Reachable P s) : DataToClaimer s :=
  (inv_reachable hP h).wrong

/-- **No restore over the data.** A copy job past its second read always restores into an
instance the data hasn't reached, so no restore stops at the first table and tells the customer
moving failed. -/
theorem noRestoreOverData_invariant {P : Params} (hP : P.claimChecks = true) {s : State}
    (h : Reachable P s) : NoRestoreOverData s := by
  have I := inv_reachable hP h
  intro j b hb hc
  obtain ⟨v, hv, _⟩ := I.checked j b hb hc
  have hnc := (I.busy j b hb (by simp [hc, JSt.busy])).2.2.1
  refine ⟨v, hv, ?_⟩
  cases hd : v.data
  · rfl
  · have := (I.dataCopied _ v hv (by omega)).1; simp_all

/-- **A claim is not lost.** A customer billed for a claim whose trial was dropped got the data, or
was told it was deleted: the reaper takes an unclaimed trial with a conditional save before it
drops it, and tells a claimer whose copy never finished. -/
theorem claimedNotLost_invariant {P : Params} (hP : P.claimChecks = true) {s : State}
    (h : Reachable P s) : ClaimedNotLost s := by
  have I := inv_reachable hP h
  intro i v hv hne hrow hd
  obtain ⟨hcby, hci⟩ := I.live i v hv hne
  rcases I.deleted hrow with ht | hc | ⟨hc, _⟩
  · exact ht
  · obtain ⟨_, c, w, hcw, hw, hwd⟩ := I.copied hc
    rw [hci] at hcw
    cases hcw
    rw [hv] at hw; cases hw; omega
  · exact absurd hc hcby

/-- **One free trial per customer.** No customer keeps two trials free: `ExtendAsync` checks and
saves under `CreateGate`, one process-wide semaphore. -/
theorem oneFreeTrial_invariant {P : Params} (hP : P.claimChecks = true) {s : State}
    (h : Reachable P s) : OneFreeTrial s :=
  (inv_reachable hP h).free

/-! ## Where a rule breaks -/

/-- **Billed while kept free, by design.** A customer keeps a trial free, adds a card, and claims
it while the free week is still open: the instance is billed from then on. That is the rule as
first worded breaking; the claim is the customer's choice to pay, and `billedOnlyWithCard_invariant`
is the rule the code keeps. Six steps. -/
theorem billedOnlyAfterFreeEndsAsWorded_breaks :
    ∃ P s, Reachable P s ∧ ¬ BilledOnlyAfterFreeEndsAsWorded s := by
  let P : Params := ⟨fun _ => false, true, true⟩
  have r1 := Reachable.step (P := P) .init (.start rfl)
  have r2 := Reachable.step r1
    (.keepFree 1 0 rfl rfl (fun u => by simp [init]) (fun _ => ⟨rfl, rfl, rfl⟩))
  have r3 := Reachable.step r2 (.addsCard 1)
  have r4 := Reachable.step r3 (.claimFinds 1 rfl rfl (.inr rfl) rfl)
  have r5 := Reachable.step r4 (.claimMarks 0 ⟨1, .found, false⟩ rfl rfl)
  have r6 := Reachable.step r5 (.claimCreates 0 ⟨1, .marked, true⟩ rfl rfl rfl)
  refine ⟨P, _, r6, fun h => ?_⟩
  have := h 0 ⟨1, .creating, 0, false, true⟩ rfl
  simp at this

/-- **Without the conditional save, two claims create two instances (bug 1).** Two requests of
one customer find the trial unclaimed, both save "claimed by", and both create an instance: two
billed databases. Seven steps; with the save conditional on both tokens, the second gets a 409. -/
theorem oneClaimInstance_breaks_withoutClaimCheck :
    ∃ s, Reachable ⟨fun _ => true, true, false⟩ s ∧ ¬ OneClaimInstance s := by
  let P : Params := ⟨fun _ => true, true, false⟩
  have r1 := Reachable.step (P := P) .init (.start rfl)
  have r2 := Reachable.step r1 (.claimFinds 1 rfl rfl (.inl rfl) rfl)
  have r3 := Reachable.step r2 (.claimFinds 1 rfl rfl (.inl rfl) rfl)
  have r4 := Reachable.step r3 (.claimMarks 0 ⟨1, .found, false⟩ rfl rfl)
  have r5 := Reachable.step r4 (.claimCreates 0 ⟨1, .marked, true⟩ rfl rfl rfl)
  have r6 := Reachable.step r5 (.claimMarks 1 ⟨1, .found, true⟩ rfl rfl)
  have r7 := Reachable.step r6 (.claimCreates 1 ⟨1, .marked, true⟩ rfl rfl rfl)
  refine ⟨_, r7, fun h => ?_⟩
  have := h 0 1 ⟨1, .creating, 0, false, false⟩ ⟨1, .creating, 0, false, false⟩ rfl rfl
    (by simp) (by simp)
  simp at this

end ZektorVerified.Processes.TrialLifecycle
