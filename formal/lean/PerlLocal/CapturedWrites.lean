import PerlLocal.AliasedParent
import PerlLocal.TargetCopies

/-! Writable singleton bar cells and independent copied values. Actual captured
IDs supply the cell, while target copies retain values without retaining cells.
Only the tracked ARRAY, a retained replacement ARRAY and plain values enter. -/
namespace PerlLocal.CapturedWrites
abbrev State := AliasedParent.State
abbrev Config := AliasedParent.Config

open TargetLifetime

def readCapturedValue (slot : Nat) (state : State) : Option WeakSlots.Value :=
  (ArrayLocal.getAt state.captured slot).bind fun _ => state.base.bar

def admitted (cfg : Config) (state : State) : WeakSlots.Value → Bool
  | .undef | .text _ => true
  | .strong handle => decide (handle = cfg.handle .oldArray ∨ handle = cfg.handle .newArray) && state.base.core.registry handle
  | .weak _ => false

/-- A weak RHS is copied through current liveness, rather than storing a raw
weak tag. Arbitrary object kinds and stale strong handles are unsupported. -/
def canonical (cfg : Config) (source : WeakSlots.Value) (state : State) : Option WeakSlots.Value :=
  let value := WeakSlots.copyValue state.base.core.registry source
  if admitted cfg state value then some value else none

def writeCaptured (cfg : Config) (slot : Nat) (source : WeakSlots.Value) (index : Nat) (state : State) : Option State :=
  (readCapturedValue slot state).bind fun old =>
    (canonical cfg source state).bind fun incoming =>
      let prepared := { state with base := { state.base with
        bar := some incoming
        core := TargetCopies.publishParent incoming state.base.core } }
      (TargetCopies.releasePrevious old index prepared.base.core).map fun core =>
        { prepared with base := { prepared.base with core } }

def copySource (cfg : Config) (source : WeakSlots.Value) (state : State) : Option State :=
  (canonical cfg source state).bind fun value =>
    (TargetCopies.copy value state.base.core).map fun core => { state with base := { state.base with core } }

def copyCaptured (cfg : Config) (slot : Nat) (state : State) : Option State :=
  (readCapturedValue slot state).bind fun value => copySource cfg value state

def copyCopied (cfg : Config) (slot : Nat) (state : State) : Option State :=
  (ArrayLocal.getAt state.base.core.copies slot).bind fun value => copySource cfg value state

def dropCopied (index : Nat) (state : State) : Option State :=
  (TargetCopies.dropCopy index state.base.core).map fun core => { state with base := { state.base with core } }

def writeCopied (cfg : Config) (destination source index : Nat) (state : State) : Option State :=
  (ArrayLocal.getAt state.base.core.copies source).bind fun value => writeCaptured cfg destination value index state

def writeSelf (cfg : Config) (slot index : Nat) (state : State) : Option State :=
  (readCapturedValue slot state).bind fun value => writeCaptured cfg slot value index state

/-- Fixture description: an ARRAY contributes its selected text, a plain scalar
its text/undef. This is not Perl array indexing applied to a plain scalar. -/
def describeValue (cfg : Config) (state : State) (index : Nat) : WeakSlots.Value → Option String
  | .text text => some text
  | .strong handle => if state.base.core.registry handle then
      if handle = state.base.core.target then readAt state.base.core index
      else if handle = cfg.handle .newArray then ArrayLocal.getAt state.base.newArray index else none
    else none
  | _ => none

def describeCaptured (cfg : Config) (slot index : Nat) (state : State) : Option String :=
  (readCapturedValue slot state).bind (describeValue cfg state index)

def describeCopied (cfg : Config) (slot index : Nat) (state : State) : Option String :=
  (ArrayLocal.getAt state.base.core.copies slot).bind (describeValue cfg state index)

theorem canonical_result_is_admitted (cfg : Config) (state : State) (source incoming : WeakSlots.Value)
    (completed : canonical cfg source state = some incoming) : admitted cfg state incoming = true := by
  unfold canonical at completed
  dsimp only at completed
  split at completed
  · rename_i accepted
    simp only [Option.some.injEq] at completed
    rw [← completed]
    exact accepted
  · cases completed

theorem captured_value_loads_actual_occupied_cell (slot : Nat) (state : State) (value : WeakSlots.Value)
    (loaded : readCapturedValue slot state = some value) : state.base.bar = some value := by
  unfold readCapturedValue at loaded
  simp only [Option.bind_eq_some_iff] at loaded
  rcases loaded with ⟨_, _, occupied⟩
  exact occupied

theorem occupied_value_determines_target_parent (state : State) (old : WeakSlots.Value)
    (edge : ParentRelease.EdgeAligned state.base) (loaded : state.base.bar = some old) :
    state.base.core.parent = decide (old = .strong state.base.core.target) := by
  by_cases same : old = .strong state.base.core.target
  · rw [decide_eq_true same]
    exact edge.mpr (loaded.trans (congrArg some same))
  · rw [decide_eq_false same]
    cases parentEq : state.base.core.parent with
    | false => rfl
    | true =>
        have actual := edge.mp parentEq
        exact False.elim (same (Option.some.inj (loaded.symm.trans actual)))

theorem write_captures_old_and_publishes_incoming (cfg : Config) (state after : State)
    (slot : Nat) (source : WeakSlots.Value) (index : Nat)
    (completed : writeCaptured cfg slot source index state = some after) :
    ∃ old incoming core,
      readCapturedValue slot state = some old ∧ canonical cfg source state = some incoming ∧
      TargetCopies.replaceParent old incoming index state.base.core = some core ∧
      after = { state with base := { state.base with bar := some incoming, core } } := by
  unfold writeCaptured at completed
  dsimp only at completed
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at completed
  rcases completed with ⟨old, loaded, incoming, accepted, core, executed, same⟩
  exact ⟨old, incoming, core, loaded, accepted, executed, same.symm⟩

theorem write_preserves_cell_and_target_safety (cfg : Config) (state after : State)
    (slot : Nat) (source : WeakSlots.Value) (index : Nat)
    (valid : AliasedParent.Valid cfg state)
    (completed : writeCaptured cfg slot source index state = some after) : AliasedParent.Valid cfg after := by
  rcases write_captures_old_and_publishes_incoming cfg state after slot source index completed with
    ⟨old, incoming, core, loaded, accepted, executed, same⟩
  have actual := captured_value_loads_actual_occupied_cell slot state old loaded
  have parent := occupied_value_determines_target_parent state old valid.edge actual
  have live : incoming = .strong state.base.core.target → state.base.core.registry state.base.core.target = true := by
    intro target
    have admission := canonical_result_is_admitted cfg state source incoming accepted
    rw [target] at admission
    simp only [admitted, Bool.and_eq_true] at admission
    exact admission.2
  have safe := TargetCopies.replacement_preserves_validity state.base.core core old incoming index valid.target parent live executed
  have metadata := TargetCopies.replacement_keeps_identity_and_published_parent state.base.core core old incoming index executed
  subst after
  refine ⟨safe, metadata.1.trans valid.aligned, ?_, valid.cells, ?_⟩
  · change core.parent = true ↔ some incoming = some (.strong core.target)
    rw [metadata.1, metadata.2, Option.some.injEq]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  · change true = decide (0 < AliasedParent.cellOwners state)
    have occupied : state.base.bar.isSome = true := by rw [actual]; rfl
    exact occupied.symm.trans valid.occupied

theorem retained_core_change_keeps_validity (cfg : Config) (state : State) (core : TargetLifetime.State)
    (valid : AliasedParent.Valid cfg state) (safe : TargetTopology.Valid core)
    (identity : core.target = state.base.core.target) (parent : core.parent = state.base.core.parent) :
    AliasedParent.Valid cfg { state with base := { state.base with core } } := by
  refine ⟨safe, identity.trans valid.aligned, ?_, valid.cells, valid.occupied⟩
  change core.parent = true ↔ state.base.bar = some (.strong core.target)
  rw [identity, parent]
  exact valid.edge

theorem copying_preserves_cell_and_target_safety (cfg : Config) (state after : State) (source : WeakSlots.Value)
    (valid : AliasedParent.Valid cfg state) (completed : copySource cfg source state = some after) : AliasedParent.Valid cfg after := by
  unfold copySource at completed
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at completed
  rcases completed with ⟨value, _, core, executed, same⟩
  cases same
  have metadata := TargetCopies.copying_keeps_parent_and_identity state.base.core core value executed
  exact retained_core_change_keeps_validity cfg state core valid
    (TargetCopies.copy_preserves_validity _ _ _ valid.target executed) metadata.1 metadata.2

theorem dropping_copy_preserves_cell_and_target_safety (cfg : Config) (state after : State) (index : Nat)
    (valid : AliasedParent.Valid cfg state) (completed : dropCopied index state = some after) : AliasedParent.Valid cfg after := by
  unfold dropCopied at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨core, executed, same⟩
  cases same
  have metadata := TargetCopies.dropping_keeps_parent_and_identity state.base.core core index executed
  exact retained_core_change_keeps_validity cfg state core valid
    (TargetCopies.dropping_copy_preserves_validity _ _ _ valid.target executed) metadata.1 metadata.2

inductive Action where
  | base (action : AliasedParent.Action)
  | writeCaptured (slot : Nat) (source : WeakSlots.Value) (index : Nat)
  | copyCaptured (slot : Nat)
  | copyCopied (slot : Nat)
  | dropCopied (index : Nat)
  | writeCopied (destination source index : Nat)
  | writeSelf (slot index : Nat)

def step (cfg : Config) : Action → State → Option State
  | .base action => AliasedParent.step cfg action
  | .writeCaptured slot source index => writeCaptured cfg slot source index
  | .copyCaptured slot => copyCaptured cfg slot
  | .copyCopied slot => copyCopied cfg slot
  | .dropCopied index => dropCopied index
  | .writeCopied destination source index => writeCopied cfg destination source index
  | .writeSelf slot index => writeSelf cfg slot index

def run (cfg : Config) : List Action → State → Option State
  | [], state => some state
  | action :: rest, state => (step cfg action state).bind (run cfg rest)

def Valid (cfg : Config) (state : State) : Prop :=
  AliasedParent.Valid cfg state ∧ ParentRelease.HashCounted cfg state.base

theorem successful_step_preserves_cell_and_target_safety (cfg : Config) (action : Action)
    (state after : State) (valid : AliasedParent.Valid cfg state)
    (completed : step cfg action state = some after) : AliasedParent.Valid cfg after := by
  cases action with
  | base action => exact AliasedParent.every_successful_step_preserves_cell_and_target_safety cfg action state after valid completed
  | writeCaptured slot source index => exact write_preserves_cell_and_target_safety cfg state after slot source index valid completed
  | copyCaptured slot =>
      change copyCaptured cfg slot state = some after at completed
      unfold copyCaptured at completed
      simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, executed⟩
      exact copying_preserves_cell_and_target_safety cfg state after value valid executed
  | copyCopied slot =>
      change copyCopied cfg slot state = some after at completed
      unfold copyCopied at completed
      simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, executed⟩
      exact copying_preserves_cell_and_target_safety cfg state after value valid executed
  | dropCopied index => exact dropping_copy_preserves_cell_and_target_safety cfg state after index valid completed
  | writeCopied destination source index =>
      change writeCopied cfg destination source index state = some after at completed
      unfold writeCopied at completed
      simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, executed⟩
      exact write_preserves_cell_and_target_safety cfg state after destination value index valid executed
  | writeSelf slot index =>
      change writeSelf cfg slot index state = some after at completed
      unfold writeSelf at completed
      simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, executed⟩
      exact write_preserves_cell_and_target_safety cfg state after slot value index valid executed

theorem write_keeps_hash_owner_metadata (cfg : Config) (state after : State) (slot : Nat)
    (source : WeakSlots.Value) (index : Nat) (completed : writeCaptured cfg slot source index state = some after) :
    after.base.root = state.base.root ∧ after.base.aliases = state.base.aliases ∧
      after.base.hashCounter = state.base.hashCounter := by
  rcases write_captures_old_and_publishes_incoming cfg state after slot source index completed with
    ⟨_, _, _, _, _, _, same⟩
  rw [same]
  exact ⟨rfl, rfl, rfl⟩

theorem copying_keeps_hash_owner_metadata (cfg : Config) (state after : State) (source : WeakSlots.Value)
    (completed : copySource cfg source state = some after) :
    after.base.root = state.base.root ∧ after.base.aliases = state.base.aliases ∧
      after.base.hashCounter = state.base.hashCounter := by
  unfold copySource at completed
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at completed
  rcases completed with ⟨_, _, _, _, same⟩
  cases same
  exact ⟨rfl, rfl, rfl⟩

theorem successful_step_preserves_hash_count (cfg : Config) (action : Action) (state after : State)
    (counted : ParentRelease.HashCounted cfg state.base)
    (completed : step cfg action state = some after) : ParentRelease.HashCounted cfg after.base := by
  cases action with
  | base action => exact AliasedParent.successful_step_preserves_hash_count cfg action state after counted completed
  | writeCaptured slot source index =>
      exact AliasedParent.same_hash_metadata_preserves_count cfg state after counted
        (write_keeps_hash_owner_metadata cfg state after slot source index completed)
  | copyCaptured slot =>
      change copyCaptured cfg slot state = some after at completed
      unfold copyCaptured at completed
      simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, executed⟩
      exact AliasedParent.same_hash_metadata_preserves_count cfg state after counted
        (copying_keeps_hash_owner_metadata cfg state after value executed)
  | copyCopied slot =>
      change copyCopied cfg slot state = some after at completed
      unfold copyCopied at completed
      simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, executed⟩
      exact AliasedParent.same_hash_metadata_preserves_count cfg state after counted
        (copying_keeps_hash_owner_metadata cfg state after value executed)
  | dropCopied index =>
      change dropCopied index state = some after at completed
      unfold dropCopied at completed
      simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨_, _, same⟩
      cases same
      exact counted
  | writeCopied destination source index =>
      change writeCopied cfg destination source index state = some after at completed
      unfold writeCopied at completed
      simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, executed⟩
      exact AliasedParent.same_hash_metadata_preserves_count cfg state after counted
        (write_keeps_hash_owner_metadata cfg state after destination value index executed)
  | writeSelf slot index =>
      change writeSelf cfg slot index state = some after at completed
      unfold writeSelf at completed
      simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, executed⟩
      exact AliasedParent.same_hash_metadata_preserves_count cfg state after counted
        (write_keeps_hash_owner_metadata cfg state after slot value index executed)

theorem finite_execution_preserves_ownership_and_liveness (cfg : Config) (actions : List Action)
    (state after : State) (valid : Valid cfg state) (completed : run cfg actions state = some after) : Valid cfg after := by
  induction actions generalizing state with
  | nil => cases completed; exact valid
  | cons action rest ih =>
      unfold run at completed
      cases executed : step cfg action state with
      | none => simp only [executed, Option.bind_none] at completed; cases completed
      | some next =>
          simp only [executed, Option.bind_some] at completed
          exact ih next ⟨successful_step_preserves_cell_and_target_safety cfg action state next valid.1 executed,
            successful_step_preserves_hash_count cfg action state next valid.2 executed⟩ completed

end PerlLocal.CapturedWrites
