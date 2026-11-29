import PerlLocal.TargetTopology

/-! A bounded typed parent-hash/array join. The root and bar contain actual
strong values; the old hash owns one unaliased bar cell regardless of its
incoming alias multiplicity. Replacement containers are retained catalogue
objects. There is no arbitrary graph or task-private view implementation here. -/
namespace PerlLocal.ParentRelease
open WeakSlots

inductive Object where
  | oldHash | newHash | oldArray | newArray
  deriving DecidableEq, Repr

structure Config where
  handle : Object → Handle
  injective : Function.Injective handle

structure State where
  core : TargetLifetime.State
  root : WeakSlots.Value
  bar : Option WeakSlots.Value
  newBar : WeakSlots.Value
  newArray : List String
  aliases : Nat := 0
  hashCounter : OwnershipCounters.Table
  hashObserver : WeakSlots.Value

def hashOwners (cfg : Config) (state : State) : Nat :=
  (if state.root = .strong (cfg.handle .oldHash) then 1 else 0) + state.aliases

def HashCounted (cfg : Config) (state : State) : Prop :=
  OwnershipCounters.get TargetLifetime.encoding state.hashCounter () = hashOwners cfg state

/-- The root slot and hash entry determine the selected array; catalogue
identities alone never bypass liveness or an actual strong edge read. -/
def resolve (cfg : Config) (state : State) : Option Object :=
  match state.root with
  | .strong hash => if state.core.registry hash then
      let entry := if hash = cfg.handle .oldHash then state.bar
        else if hash = cfg.handle .newHash then some state.newBar else none
      match entry with
      | some (.strong array) => if state.core.registry array then
          if array = cfg.handle .oldArray then some .oldArray
          else if array = cfg.handle .newArray then some .newArray else none
        else none
      | _ => none
    else none
  | _ => none

def readPath (cfg : Config) (state : State) (index : Nat) : Option String :=
  match resolve cfg state with
  | some .oldArray => TargetLifetime.readAt state.core index
  | some .newArray => ArrayLocal.getAt state.newArray index
  | _ => none

def enterPath (cfg : Config) (selector : ArrayLocal.Selector) (text : String)
    (state : State) : Option State :=
  match resolve cfg state with
  | some .oldArray => (TargetLifetime.enter selector text state.core).map fun core => { state with core }
  | _ => none

/-- Final hash teardown reads the outgoing value before releasing it. The
bar cell is unaliased in this component; escaped bar-cell references are open. -/
def finalizeHash (cfg : Config) (observedIndex : Nat) (state : State) : Option State :=
  match state.bar with
  | some (.strong array) => if array = state.core.target then
      let retired := { state.core with registry := retire state.core.registry (cfg.handle .oldHash) }
      (TargetLifetime.rebindParent observedIndex retired).map fun core => { state with core, bar := none }
    else none
  | _ => none

def releaseHash (cfg : Config) (observedIndex : Nat) (state : State) : Option State :=
  (OwnershipCounters.release TargetLifetime.encoding state.hashCounter ()).bind fun (counter, last) =>
    let updated := { state with hashCounter := counter }
    if last then finalizeHash cfg observedIndex updated else some updated

def acquireHashValue (cfg : Config) (incoming : WeakSlots.Value) (state : State) : State :=
  if incoming = .strong (cfg.handle .oldHash) then
    { state with hashCounter := OwnershipCounters.acquire TargetLifetime.encoding state.hashCounter () }
  else state

/-- Incoming ownership is acquired before publication and outgoing release.
Only the old hash and a separately retained replacement are admitted. -/
def writeRoot (cfg : Config) (incoming : WeakSlots.Value) (index : Nat) (state : State) : Option State :=
  if (incoming = .strong (cfg.handle .oldHash) ∧ state.core.registry (cfg.handle .oldHash) = true) ∨
      (incoming = .strong (cfg.handle .newHash) ∧ state.core.registry (cfg.handle .newHash) = true) then
    let acquired := acquireHashValue cfg incoming state
    let updated := { acquired with root := incoming }
    if state.root = .strong (cfg.handle .oldHash) then releaseHash cfg index updated else some updated
  else none

/-- Shared assignment prefix for alternate cell-release policies. The Bool
records the actual outgoing old-hash occurrence, not an inferred path label. -/
def prepareRootWrite (cfg : Config) (incoming : WeakSlots.Value) (state : State) : Option (State × Bool) :=
  if (incoming = .strong (cfg.handle .oldHash) ∧ state.core.registry (cfg.handle .oldHash) = true) ∨
      (incoming = .strong (cfg.handle .newHash) ∧ state.core.registry (cfg.handle .newHash) = true) then
    some ({ acquireHashValue cfg incoming state with root := incoming },
      decide (state.root = .strong (cfg.handle .oldHash)))
  else none

def prepareHashRelease (state : State) : Option (State × Bool) :=
  (OwnershipCounters.release TargetLifetime.encoding state.hashCounter ()).map fun (counter, last) =>
    ({ state with hashCounter := counter }, last)

theorem root_assignment_factors_through_preparation (cfg : Config) (incoming : WeakSlots.Value)
    (index : Nat) (state : State) :
    writeRoot cfg incoming index state = (prepareRootWrite cfg incoming state).bind fun (updated, outgoing) =>
      if outgoing then releaseHash cfg index updated else some updated := by
  unfold writeRoot prepareRootWrite
  split
  · by_cases outgoing : state.root = .strong (cfg.handle .oldHash)
    · simp only [outgoing, decide_true, ↓reduceIte, Option.bind_some]
    · simp only [ite_eq_right outgoing, decide_eq_false outgoing, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
  · rfl

theorem hash_release_factors_through_preparation (cfg : Config) (index : Nat) (state : State) :
    releaseHash cfg index state = (prepareHashRelease state).bind fun (updated, last) =>
      if last then finalizeHash cfg index updated else some updated := by
  unfold releaseHash prepareHashRelease
  cases OwnershipCounters.release TargetLifetime.encoding state.hashCounter () <;> rfl

theorem prepared_root_write_keeps_core_and_bar (cfg : Config) (incoming : WeakSlots.Value)
    (state prepared : State) (outgoing : Bool)
    (completed : prepareRootWrite cfg incoming state = some (prepared, outgoing)) :
    prepared.core = state.core ∧ prepared.bar = state.bar := by
  unfold prepareRootWrite at completed
  split at completed
  · simp only [Option.some.injEq, Prod.mk.injEq] at completed
    rw [← completed.1]
    unfold acquireHashValue
    split <;> exact ⟨rfl, rfl⟩
  · cases completed

theorem prepared_hash_release_keeps_core_and_bar (state prepared : State) (last : Bool)
    (completed : prepareHashRelease state = some (prepared, last)) :
    prepared.core = state.core ∧ prepared.bar = state.bar := by
  unfold prepareHashRelease at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨⟨counter, flag⟩, _, same⟩
  cases same
  exact ⟨rfl, rfl⟩

def retainHashAlias (cfg : Config) (state : State) : Option State :=
  if state.core.registry (cfg.handle .oldHash) then some { state with
    aliases := state.aliases + 1
    hashCounter := OwnershipCounters.acquire TargetLifetime.encoding state.hashCounter () }
  else none

def dropHashAlias (cfg : Config) (index : Nat) (state : State) : Option State :=
  match state.aliases with
  | 0 => none
  | remaining + 1 => releaseHash cfg index { state with aliases := remaining }

def leave (index : Nat) (state : State) : Option State :=
  (TargetLifetime.leave index state.core).map fun core => { state with core }

def weakHash (state : State) : WeakSlots.Observed := WeakSlots.observe state.core.registry state.hashObserver

/-- Hash retirement changes the one shared registry without resetting target
liveness, counters, cells or the registry of replacement objects. -/
theorem retiring_a_distinct_hash_preserves_target_validity
    (core : TargetLifetime.State) (hash : Handle) (different : core.target ≠ hash)
    (valid : TargetTopology.Valid core) :
    TargetTopology.Valid { core with registry := retire core.registry hash } := by
  refine ⟨valid.counted, valid.arena, valid.shape, ?_⟩
  simp only [retire, ite_eq_right different]
  exact valid.live

theorem successful_hash_finalization_preserves_target_validity
    (cfg : Config) (state after : State) (index : Nat)
    (different : state.core.target ≠ cfg.handle .oldHash)
    (valid : TargetTopology.Valid state.core)
    (completed : finalizeHash cfg index state = some after) :
    TargetTopology.Valid after.core := by
  unfold finalizeHash at completed
  split at completed
  · split at completed
    · simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨core, executed, same⟩
      cases same
      exact TargetTopology.parent_rebind_preserves_validity _ _ index
        (retiring_a_distinct_hash_preserves_target_validity _ _ different valid) executed
    · cases completed
  · cases completed

theorem last_hash_release_reads_and_releases_its_actual_bar
    (cfg : Config) (state : State) (index : Nat)
    (one : OwnershipCounters.get TargetLifetime.encoding state.hashCounter () = 1) :
    releaseHash cfg index state = finalizeHash cfg index
      { state with hashCounter := Views.erase state.hashCounter (TargetLifetime.encoding.key ()) } := by
  simp only [releaseHash, OwnershipCounters.release, one, Option.bind_some, ↓reduceIte]

theorem retained_hash_owner_preserves_its_one_bar_edge (cfg : Config)
    (state after : State) (index : Nat)
    (many : 1 < OwnershipCounters.get TargetLifetime.encoding state.hashCounter ())
    (completed : releaseHash cfg index state = some after) :
    after.core = state.core ∧ after.bar = state.bar ∧
    OwnershipCounters.get TargetLifetime.encoding after.hashCounter () + 1 =
      OwnershipCounters.get TargetLifetime.encoding state.hashCounter () := by
  unfold releaseHash at completed
  cases released : OwnershipCounters.release TargetLifetime.encoding state.hashCounter () with
  | none => simp only [released, Option.bind_none] at completed; cases completed
  | some result =>
      rcases result with ⟨counter, last⟩
      have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
        TargetLifetime.encoding state.hashCounter counter () last released
      have notLast : last = false := by
        cases last with
        | false => rfl
        | true =>
            have one := delta.2.2.mp rfl
            have impossible : False := by omega
            exact False.elim impossible
      simp only [released, Option.bind_some, notLast, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at completed
      subst after
      exact ⟨rfl, rfl, by simpa only [↓reduceIte] using delta.2.1 ()⟩

theorem successful_finalization_detaches_bar (cfg : Config) (state after : State) (index : Nat)
    (completed : finalizeHash cfg index state = some after) : after.bar = none := by
  unfold finalizeHash at completed
  split at completed
  · split at completed
    · simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨_, _, same⟩
      cases same
      rfl
    · cases completed
  · cases completed

theorem finalization_preserves_hash_owner_metadata (cfg : Config) (state after : State) (index : Nat)
    (completed : finalizeHash cfg index state = some after) :
    after.root = state.root ∧ after.aliases = state.aliases ∧ after.hashCounter = state.hashCounter := by
  unfold finalizeHash at completed
  split at completed
  · split at completed
    · simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨_, _, same⟩
      cases same
      exact ⟨rfl, rfl, rfl⟩
    · cases completed
  · cases completed

theorem pending_hash_release_restores_exact_count (cfg : Config) (state after : State) (index : Nat)
    (pending : OwnershipCounters.get TargetLifetime.encoding state.hashCounter () = hashOwners cfg state + 1)
    (completed : releaseHash cfg index state = some after) : HashCounted cfg after := by
  unfold releaseHash at completed
  cases released : OwnershipCounters.release TargetLifetime.encoding state.hashCounter () with
  | none => simp only [released, Option.bind_none] at completed; cases completed
  | some result =>
      rcases result with ⟨counter, last⟩
      have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
        TargetLifetime.encoding state.hashCounter counter () last released
      have exactCount := delta.2.1 ()
      simp only [↓reduceIte] at exactCount
      have countEq : OwnershipCounters.get TargetLifetime.encoding counter () = hashOwners cfg state := by omega
      simp only [released, Option.bind_some] at completed
      cases last with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
          subst after
          exact countEq
      | true =>
          simp only [↓reduceIte] at completed
          have metadata := finalization_preserves_hash_owner_metadata cfg _ after index completed
          unfold HashCounted hashOwners
          rw [metadata.1, metadata.2.1, metadata.2.2]
          exact countEq

theorem acquired_hash_value_updates_its_one_occurrence (cfg : Config)
    (state : State) (incoming : WeakSlots.Value) :
    OwnershipCounters.get TargetLifetime.encoding (acquireHashValue cfg incoming state).hashCounter () =
      OwnershipCounters.get TargetLifetime.encoding state.hashCounter () +
        if incoming = .strong (cfg.handle .oldHash) then 1 else 0 := by
  by_cases same : incoming = .strong (cfg.handle .oldHash)
  · simp only [acquireHashValue, ite_eq_left same,
      OwnershipCounters.acquiring_updates_exactly_one_count, ↓reduceIte]
  · simp only [acquireHashValue, ite_eq_right same, Nat.add_zero]

theorem prepared_root_write_has_exact_pending_hash_count (cfg : Config) (incoming : WeakSlots.Value)
    (state prepared : State) (outgoing : Bool) (counted : HashCounted cfg state)
    (completed : prepareRootWrite cfg incoming state = some (prepared, outgoing)) :
    OwnershipCounters.get TargetLifetime.encoding prepared.hashCounter () =
      hashOwners cfg prepared + if outgoing then 1 else 0 := by
  unfold prepareRootWrite at completed
  split at completed
  · simp only [Option.some.injEq, Prod.mk.injEq] at completed
    rcases completed with ⟨preparedEq, outgoingEq⟩
    subst prepared; subst outgoing
    rw [acquired_hash_value_updates_its_one_occurrence, counted]
    unfold hashOwners acquireHashValue
    by_cases incomingOld : incoming = .strong (cfg.handle .oldHash)
    all_goals by_cases outgoingOld : state.root = .strong (cfg.handle .oldHash)
    all_goals simp only [incomingOld, outgoingOld, ↓reduceIte, decide_true, decide_false,
      Bool.false_eq_true] <;> omega
  · cases completed

theorem prepared_hash_release_decrements_count_and_keeps_owners (state prepared : State) (last : Bool)
    (completed : prepareHashRelease state = some (prepared, last)) :
    OwnershipCounters.get TargetLifetime.encoding prepared.hashCounter () + 1 =
      OwnershipCounters.get TargetLifetime.encoding state.hashCounter () ∧
      prepared.root = state.root ∧ prepared.aliases = state.aliases := by
  unfold prepareHashRelease at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨⟨counter, flag⟩, released, same⟩
  cases same
  have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
    TargetLifetime.encoding state.hashCounter counter () flag released
  exact ⟨by simpa only [↓reduceIte] using delta.2.1 (), rfl, rfl⟩

theorem root_write_preserves_hash_count (cfg : Config) (state after : State)
    (incoming : WeakSlots.Value) (index : Nat) (counted : HashCounted cfg state)
    (completed : writeRoot cfg incoming index state = some after) : HashCounted cfg after := by
  have acquired := acquired_hash_value_updates_its_one_occurrence cfg state incoming
  unfold writeRoot at completed
  split at completed
  · split at completed
    · rename_i outgoing
      apply pending_hash_release_restores_exact_count cfg _ after index _ completed
      change OwnershipCounters.get TargetLifetime.encoding (acquireHashValue cfg incoming state).hashCounter () = _
      rw [acquired, counted]
      unfold hashOwners acquireHashValue
      by_cases incomingOld : incoming = .strong (cfg.handle .oldHash)
      · simp only [ite_eq_left incomingOld, outgoing, ↓reduceIte] <;> omega
      · simp only [ite_eq_right incomingOld, outgoing, ↓reduceIte] <;> omega
    · rename_i outgoing
      simp only [Option.some.injEq] at completed
      subst after
      unfold HashCounted
      rw [acquired, counted]
      unfold hashOwners acquireHashValue
      by_cases incomingOld : incoming = .strong (cfg.handle .oldHash)
      · simp only [ite_eq_left incomingOld, ite_eq_right outgoing] <;> omega
      · simp only [ite_eq_right incomingOld, ite_eq_right outgoing] <;> omega
  · cases completed

theorem retaining_hash_alias_preserves_exact_count (cfg : Config) (state after : State)
    (counted : HashCounted cfg state) (completed : retainHashAlias cfg state = some after) :
    HashCounted cfg after ∧ after.core = state.core ∧ after.bar = state.bar := by
  unfold retainHashAlias at completed
  split at completed
  · simp only [Option.some.injEq] at completed
    subst after
    refine ⟨?_, rfl, rfl⟩
    unfold HashCounted
    rw [OwnershipCounters.acquiring_updates_exactly_one_count, counted]
    simp only [hashOwners, ↓reduceIte]
    omega
  · cases completed

theorem dropping_hash_alias_preserves_exact_count (cfg : Config) (state after : State) (index : Nat)
    (counted : HashCounted cfg state) (completed : dropHashAlias cfg index state = some after) :
    HashCounted cfg after := by
  unfold dropHashAlias at completed
  cases aliasesEq : state.aliases with
  | zero => simp only [aliasesEq] at completed; cases completed
  | succ remaining =>
      simp only [aliasesEq] at completed
      apply pending_hash_release_restores_exact_count cfg _ after index _ completed
      change OwnershipCounters.get TargetLifetime.encoding state.hashCounter () = _
      rw [counted]
      simp only [hashOwners, aliasesEq]
      omega

theorem finalization_keeps_target_identity (cfg : Config) (state after : State) (index : Nat)
    (completed : finalizeHash cfg index state = some after) : after.core.target = state.core.target := by
  unfold finalizeHash at completed
  split at completed
  · split at completed
    · simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨core, executed, same⟩
      cases same
      exact (TargetTopology.successful_step_preserves_identity_and_other_registry_bits
        (.rebindParent index) _ core executed).1
    · cases completed
  · cases completed

theorem hash_release_preserves_target_safety (cfg : Config) (state after : State) (index : Nat)
    (different : state.core.target ≠ cfg.handle .oldHash) (valid : TargetTopology.Valid state.core)
    (completed : releaseHash cfg index state = some after) :
    TargetTopology.Valid after.core ∧ after.core.target = state.core.target := by
  unfold releaseHash at completed
  cases released : OwnershipCounters.release TargetLifetime.encoding state.hashCounter () with
  | none => simp only [released, Option.bind_none] at completed; cases completed
  | some result =>
      rcases result with ⟨counter, last⟩
      simp only [released, Option.bind_some] at completed
      cases last with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
          subst after
          exact ⟨valid, rfl⟩
      | true =>
          simp only [↓reduceIte] at completed
          exact ⟨successful_hash_finalization_preserves_target_validity cfg { state with hashCounter := counter } after index different valid completed,
            finalization_keeps_target_identity cfg { state with hashCounter := counter } after index completed⟩

theorem acquiring_hash_value_keeps_core_and_aliases (cfg : Config) (state : State) (incoming : WeakSlots.Value) :
    (acquireHashValue cfg incoming state).core = state.core ∧
    (acquireHashValue cfg incoming state).aliases = state.aliases := by
  unfold acquireHashValue
  split <;> exact ⟨rfl, rfl⟩

theorem root_write_preserves_target_safety (cfg : Config) (state after : State)
    (incoming : WeakSlots.Value) (index : Nat)
    (different : state.core.target ≠ cfg.handle .oldHash) (valid : TargetTopology.Valid state.core)
    (completed : writeRoot cfg incoming index state = some after) :
    TargetTopology.Valid after.core ∧ after.core.target = state.core.target := by
  have same := (acquiring_hash_value_keeps_core_and_aliases cfg state incoming).1
  unfold writeRoot at completed
  split at completed
  · split at completed
    · have result := hash_release_preserves_target_safety cfg _ after index
        (by change (acquireHashValue cfg incoming state).core.target ≠ _; rw [same]; exact different)
        (by change TargetTopology.Valid (acquireHashValue cfg incoming state).core; rw [same]; exact valid) completed
      rw [show ({ acquireHashValue cfg incoming state with root := incoming } : State).core = state.core from same] at result
      exact result
    · simp only [Option.some.injEq] at completed
      subst after
      change TargetTopology.Valid (acquireHashValue cfg incoming state).core ∧ _
      rw [same]
      exact ⟨valid, rfl⟩
  · cases completed

structure Valid (cfg : Config) (state : State) : Prop where
  target : TargetTopology.Valid state.core
  aligned : state.core.target = cfg.handle .oldArray
  counted : HashCounted cfg state

/-- The one parent owner is an actual occupied strong bar edge, not the
number of aliases reaching its containing hash. Separate from counter safety. -/
def EdgeAligned (state : State) : Prop :=
  state.core.parent = true ↔ state.bar = some (.strong state.core.target)

theorem finalization_aligns_the_detached_edge (cfg : Config) (state after : State) (index : Nat)
    (completed : finalizeHash cfg index state = some after) : EdgeAligned after := by
  unfold finalizeHash at completed
  split at completed
  · split at completed
    · simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨core, executed, same⟩
      cases same
      have parent := TargetTopology.successful_step_parent_transition (.rebindParent index) _ core executed
      change core.parent = false at parent
      simp only [EdgeAligned, parent, Bool.false_eq_true, reduceCtorEq]
    · cases completed
  · cases completed

theorem hash_release_preserves_edge_alignment (cfg : Config) (state after : State) (index : Nat)
    (aligned : EdgeAligned state) (completed : releaseHash cfg index state = some after) : EdgeAligned after := by
  unfold releaseHash at completed
  cases released : OwnershipCounters.release TargetLifetime.encoding state.hashCounter () with
  | none => simp only [released, Option.bind_none] at completed; cases completed
  | some result =>
      rcases result with ⟨counter, last⟩
      simp only [released, Option.bind_some] at completed
      cases last with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
          subst after
          exact aligned
      | true => exact finalization_aligns_the_detached_edge cfg _ after index completed

theorem acquiring_keeps_edge_alignment (cfg : Config) (incoming : WeakSlots.Value) (state : State)
    (aligned : EdgeAligned state) : EdgeAligned (acquireHashValue cfg incoming state) := by
  unfold acquireHashValue
  split <;> exact aligned

inductive Action where
  | enter (selector : ArrayLocal.Selector) (text : String)
  | leave (index : Nat)
  | writeRoot (incoming : WeakSlots.Value) (index : Nat)
  | retainHashAlias
  | dropHashAlias (index : Nat)

def step (cfg : Config) : Action → State → Option State
  | .enter selector text => enterPath cfg selector text
  | .leave index => leave index
  | .writeRoot incoming index => writeRoot cfg incoming index
  | .retainHashAlias => retainHashAlias cfg
  | .dropHashAlias index => dropHashAlias cfg index

def run (cfg : Config) : List Action → State → Option State
  | [], state => some state
  | action :: rest, state => (step cfg action state).bind (run cfg rest)

theorem successful_parent_step_preserves_counts_and_target_safety (cfg : Config)
    (action : Action) (state after : State) (valid : Valid cfg state)
    (completed : step cfg action state = some after) : Valid cfg after := by
  have different : state.core.target ≠ cfg.handle .oldHash := by
    rw [valid.aligned]
    intro equal
    have impossible := cfg.injective equal
    cases impossible
  cases action with
  | writeRoot incoming index =>
      have safe := root_write_preserves_target_safety cfg state after incoming index different valid.target completed
      exact ⟨safe.1, safe.2.trans valid.aligned, root_write_preserves_hash_count cfg state after incoming index valid.counted completed⟩
  | retainHashAlias =>
      have kept := retaining_hash_alias_preserves_exact_count cfg state after valid.counted completed
      exact ⟨by rw [kept.2.1]; exact valid.target,
        by rw [kept.2.1]; exact valid.aligned, kept.1⟩
  | dropHashAlias index =>
      change dropHashAlias cfg index state = some after at completed
      unfold dropHashAlias at completed
      cases aliasesEq : state.aliases with
      | zero => simp only [aliasesEq] at completed; cases completed
      | succ remaining =>
          simp only [aliasesEq] at completed
          have safe := hash_release_preserves_target_safety cfg { state with aliases := remaining } after index different valid.target completed
          refine ⟨safe.1, safe.2.trans valid.aligned, ?_⟩
          apply pending_hash_release_restores_exact_count cfg _ after index _ completed
          change OwnershipCounters.get TargetLifetime.encoding state.hashCounter () = _
          rw [valid.counted]
          simp only [hashOwners, aliasesEq]
          omega
  | enter selector text =>
      change enterPath cfg selector text state = some after at completed
      unfold enterPath at completed
      split at completed
      · simp only [Option.map_eq_some_iff] at completed
        rcases completed with ⟨core, executed, same⟩
        cases same
        refine ⟨TargetTopology.entry_preserves_validity _ _ _ _ valid.target executed, ?_, valid.counted⟩
        exact (TargetTopology.successful_step_preserves_identity_and_other_registry_bits
          (.enter selector text) state.core core executed).1.trans valid.aligned
      · cases completed
  | leave index =>
      change (TargetLifetime.leave index state.core).map _ = some after at completed
      simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨core, executed, same⟩
      cases same
      refine ⟨TargetTopology.exit_preserves_validity _ _ index valid.target executed, ?_, valid.counted⟩
      exact (TargetTopology.successful_step_preserves_identity_and_other_registry_bits
        (.leave index) state.core core executed).1.trans valid.aligned

theorem finite_parent_execution_preserves_counts_and_target_safety (cfg : Config)
    (actions : List Action) (state after : State) (valid : Valid cfg state)
    (completed : run cfg actions state = some after) : Valid cfg after := by
  induction actions generalizing state with
  | nil => cases completed; exact valid
  | cons action rest ih =>
      unfold run at completed
      cases executed : step cfg action state with
      | none => simp only [executed, Option.bind_none] at completed; cases completed
      | some next =>
          simp only [executed, Option.bind_some] at completed
          exact ih next (successful_parent_step_preserves_counts_and_target_safety cfg action state next valid executed) completed

theorem successful_parent_step_preserves_actual_edge (cfg : Config) (action : Action)
    (state after : State) (aligned : EdgeAligned state)
    (completed : step cfg action state = some after) : EdgeAligned after := by
  cases action with
  | writeRoot incoming index =>
      change writeRoot cfg incoming index state = some after at completed
      unfold writeRoot at completed
      split at completed
      · split at completed
        · exact hash_release_preserves_edge_alignment cfg { acquireHashValue cfg incoming state with root := incoming } after index
            (acquiring_keeps_edge_alignment cfg incoming state aligned) completed
        · simp only [Option.some.injEq] at completed
          subst after
          exact acquiring_keeps_edge_alignment cfg incoming state aligned
      · cases completed
  | retainHashAlias =>
      change retainHashAlias cfg state = some after at completed
      unfold retainHashAlias at completed
      split at completed
      · simp only [Option.some.injEq] at completed
        subst after
        exact aligned
      · cases completed
  | dropHashAlias index =>
      change dropHashAlias cfg index state = some after at completed
      unfold dropHashAlias at completed
      cases aliasesEq : state.aliases with
      | zero => simp only [aliasesEq] at completed; cases completed
      | succ remaining =>
          simp only [aliasesEq] at completed
          exact hash_release_preserves_edge_alignment cfg { state with aliases := remaining } after index aligned completed
  | enter selector text =>
      change enterPath cfg selector text state = some after at completed
      unfold enterPath at completed
      split at completed
      · simp only [Option.map_eq_some_iff] at completed
        rcases completed with ⟨core, executed, same⟩
        cases same
        have identity := (TargetTopology.successful_step_preserves_identity_and_other_registry_bits
          (.enter selector text) state.core core executed).1
        have parent := TargetTopology.successful_step_parent_transition (.enter selector text) state.core core executed
        change core.parent = true ↔ state.bar = some (.strong core.target)
        rw [identity, parent]
        exact aligned
      · cases completed
  | leave index =>
      change (TargetLifetime.leave index state.core).map _ = some after at completed
      simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨core, executed, same⟩
      cases same
      have identity := (TargetTopology.successful_step_preserves_identity_and_other_registry_bits
        (.leave index) state.core core executed).1
      have parent := TargetTopology.successful_step_parent_transition (.leave index) state.core core executed
      change core.parent = true ↔ state.bar = some (.strong core.target)
      rw [identity, parent]
      exact aligned

theorem finite_parent_execution_keeps_actual_edge (cfg : Config) (actions : List Action)
    (state after : State) (aligned : EdgeAligned state)
    (completed : run cfg actions state = some after) : EdgeAligned after := by
  induction actions generalizing state with
  | nil => cases completed; exact aligned
  | cons action rest ih =>
      unfold run at completed
      cases executed : step cfg action state with
      | none => simp only [executed, Option.bind_none] at completed; cases completed
      | some next =>
          simp only [executed, Option.bind_some] at completed
          exact ih next (successful_parent_step_preserves_actual_edge cfg action state next aligned executed) completed

end PerlLocal.ParentRelease
