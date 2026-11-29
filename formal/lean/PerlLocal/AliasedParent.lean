import PerlLocal.ParentRelease
import PerlLocal.HolderDetach

/-! One stable bar-cell identity, selected by optional hash membership or
captured references. Its occupied strong value contributes one array owner,
regardless of the number of cell holders. CapturedWrites supplies the writable
and copied-value extension. No ID reuse. -/
namespace PerlLocal.AliasedParent

abbrev Config := ParentRelease.Config
abbrev CellId := Unit

structure State where
  base : ParentRelease.State
  entry : Option CellId := some ()
  captured : List CellId := []
  holders : OwnershipCounters.Table := OwnershipCounters.fromKeys TargetLifetime.encoding [()]

def cellOwners (state : State) : Nat := (if state.entry.isSome then 1 else 0) + state.captured.length

def CellCounted (state : State) : Prop :=
  OwnershipCounters.get TargetLifetime.encoding state.holders () = cellOwners state

def CellCoherent (state : State) : Prop := state.base.bar.isSome = decide (0 < cellOwners state)

/-- Hash lookup follows membership. A captured cell ID uses occupied storage
independently, after hash membership and hash liveness have disappeared. -/
def view (state : State) : ParentRelease.State :=
  { state.base with bar := state.entry.bind fun _ => state.base.bar }

def readPath (cfg : Config) (state : State) (index : Nat) : Option String :=
  ParentRelease.readPath cfg (view state) index

def addCapture (cell : CellId) (state : State) : State := { state with
  captured := cell :: state.captured
  holders := OwnershipCounters.acquire TargetLifetime.encoding state.holders cell }

def captureBar (cfg : Config) (state : State) : Option State :=
  if state.base.root = .strong (cfg.handle .oldHash) ∧ state.base.core.registry (cfg.handle .oldHash) = true then
    state.entry.bind fun cell => state.base.bar.map fun _ => addCapture cell state
  else none

def duplicateCapture (index : Nat) (state : State) : Option State :=
  (ArrayLocal.getAt state.captured index).bind fun cell => state.base.bar.map fun _ => addCapture cell state

def readCaptured (slot index : Nat) (state : State) : Option String :=
  (ArrayLocal.getAt state.captured slot).bind fun _ => match state.base.bar with
  | some (.strong array) => if array = state.base.core.target ∧ state.base.core.registry array = true
      then TargetLifetime.readAt state.base.core index else none
  | _ => none

/-- The shared cell kernel performs the sole holder decrement and tombstone.
Only its actual detached strong value is sent to array ownership release. -/
def releaseCell (index : Nat) (cell : CellId) (state : State) : Option State :=
  (HolderDetach.release TargetLifetime.encoding state.holders cell state.base.bar
    (fun storage _ => storage) (fun _ _ => none)).bind fun result =>
    let updated := { state with holders := result.holders, base := { state.base with bar := result.storage } }
    match result.detached with
    | none => some updated
    | some (.strong array) => if array = state.base.core.target then
        (TargetLifetime.rebindParent index updated.base.core).map fun core =>
          { updated with base := { updated.base with core } }
      else some updated
    | some _ => some updated

def dropCapture (index : Nat) (state : State) : Option State :=
  match state.captured with
  | [] => none
  | cell :: rest => releaseCell index cell { state with captured := rest }

def finalizeHash (cfg : Config) (index : Nat) (state : State) : Option State :=
  state.entry.bind fun cell => releaseCell index cell { state with
    entry := none
    base := { state.base with core := { state.base.core with
      registry := WeakSlots.retire state.base.core.registry (cfg.handle .oldHash) } } }

def releaseHash (cfg : Config) (index : Nat) (state : State) : Option State :=
  (ParentRelease.prepareHashRelease state.base).bind fun (base, last) =>
    let updated := { state with base }
    if last then finalizeHash cfg index updated else some updated

def writeRoot (cfg : Config) (incoming : WeakSlots.Value) (index : Nat) (state : State) : Option State :=
  (ParentRelease.prepareRootWrite cfg incoming state.base).bind fun (base, outgoing) =>
    let updated := { state with base }
    if outgoing then releaseHash cfg index updated else some updated

def retainHashAlias (cfg : Config) (state : State) : Option State :=
  (ParentRelease.retainHashAlias cfg state.base).map fun base => { state with base }

def dropHashAlias (cfg : Config) (index : Nat) (state : State) : Option State :=
  match state.base.aliases with
  | 0 => none
  | remaining + 1 => releaseHash cfg index { state with base := { state.base with aliases := remaining } }

def enterPath (cfg : Config) (selector : ArrayLocal.Selector) (text : String) (state : State) : Option State :=
  match ParentRelease.resolve cfg (view state) with
  | some .oldArray => (TargetLifetime.enter selector text state.base.core).map fun core =>
      { state with base := { state.base with core } }
  | _ => none

def leave (index : Nat) (state : State) : Option State :=
  (TargetLifetime.leave index state.base.core).map fun core => { state with base := { state.base with core } }

/-- Exact counts refer to actual membership/captured occurrences. Occupancy,
not hash liveness, determines the single strong target owner in the bar cell. -/
structure Valid (cfg : Config) (state : State) : Prop where
  target : TargetTopology.Valid state.base.core
  aligned : state.base.core.target = cfg.handle .oldArray
  edge : ParentRelease.EdgeAligned state.base
  cells : CellCounted state
  occupied : CellCoherent state

theorem pending_cell_release_restores_validity (cfg : Config) (state after : State)
    (index : Nat) (cell : CellId) (target : TargetTopology.Valid state.base.core)
    (aligned : state.base.core.target = cfg.handle .oldArray)
    (edge : ParentRelease.EdgeAligned state.base) (occupied : state.base.bar.isSome = true)
    (pending : OwnershipCounters.get TargetLifetime.encoding state.holders () = cellOwners state + 1)
    (completed : releaseCell index cell state = some after) : Valid cfg after := by
  cases cell
  unfold releaseCell at completed
  cases detached : HolderDetach.release TargetLifetime.encoding state.holders () state.base.bar
      (fun storage _ => storage) (fun _ _ => none) with
  | none => simp only [detached, Option.bind_none] at completed; cases completed
  | some result =>
      have delta := HolderDetach.successful_detachment_has_one_counter_decrement
        TargetLifetime.encoding state.holders () state.base.bar
        (fun storage _ => storage) (fun _ _ => none) result detached
      have storageCases := HolderDetach.successful_detachment_storage_cases
        TargetLifetime.encoding state.holders () state.base.bar
        (fun storage _ => storage) (fun _ _ => none) result detached
      have countEq : OwnershipCounters.get TargetLifetime.encoding result.holders () = cellOwners state := by omega
      simp only [detached, Option.bind_some] at completed
      cases payload : result.detached with
      | none =>
          have storageEq : result.storage = state.base.bar := by
            cases storageCases with
            | inl same => exact same.2
            | inr detachedValue =>
                rcases detachedValue with ⟨_, same, _, _⟩
                rw [payload] at same
                cases same
          have notOne : OwnershipCounters.get TargetLifetime.encoding state.holders () ≠ 1 := by
            intro one
            have impossible := delta.2.mpr one
            rw [payload] at impossible
            cases impossible
          have positive : 0 < cellOwners state := by omega
          simp only [payload, Option.some.injEq] at completed
          subst after
          refine ⟨target, aligned, ?_, countEq, ?_⟩
          · change ParentRelease.EdgeAligned { state.base with bar := result.storage }
            rw [storageEq]; exact edge
          · change result.storage.isSome = decide (0 < cellOwners state)
            rw [storageEq, occupied, decide_eq_true positive]
      | some value =>
          have storageEq : result.storage = none := by
            cases storageCases with
            | inl same => rw [payload] at same; cases same.1
            | inr detachedValue =>
                rcases detachedValue with ⟨_, _, _, erased⟩
                exact erased
          have one := delta.2.mp (by rw [payload]; rfl)
          have zero : cellOwners state = 0 := by omega
          have loaded : state.base.bar = some value := by
            cases storageCases with
            | inl same => rw [payload] at same; cases same.1
            | inr detachedValue =>
                rcases detachedValue with ⟨actual, same, loaded, _⟩
                have equal := Option.some.inj (same.symm.trans payload)
                subst actual
                exact loaded
          have noTarget : value ≠ .strong state.base.core.target →
              Valid cfg { state with holders := result.holders, base := { state.base with bar := result.storage } } := by
            intro different
            have parentFalse : state.base.core.parent = false := by
              cases parentEq : state.base.core.parent with
              | false => rfl
              | true =>
                  have actual := edge.mp parentEq
                  exact False.elim (different (Option.some.inj (loaded.symm.trans actual)))
            refine ⟨target, aligned, ?_, countEq, ?_⟩
            · change state.base.core.parent = true ↔ result.storage = some (.strong state.base.core.target)
              simp only [parentFalse, storageEq, Bool.false_eq_true, reduceCtorEq]
            · change result.storage.isSome = decide (0 < cellOwners state)
              rw [storageEq, zero]; rfl
          cases value with
          | undef =>
              simp only [payload, Option.some.injEq] at completed
              subst after
              exact noTarget (by intro impossible; cases impossible)
          | text _ =>
              simp only [payload, Option.some.injEq] at completed
              subst after
              exact noTarget (by intro impossible; cases impossible)
          | weak _ =>
              simp only [payload, Option.some.injEq] at completed
              subst after
              exact noTarget (by intro impossible; cases impossible)
          | strong array =>
              simp only [payload] at completed
              split at completed
              · simp only [Option.map_eq_some_iff] at completed
                rcases completed with ⟨core, executed, same⟩
                cases same
                have identity := TargetTopology.successful_step_preserves_identity_and_other_registry_bits
                  (.rebindParent index) state.base.core core executed
                have parent := TargetTopology.successful_step_parent_transition
                  (.rebindParent index) state.base.core core executed
                refine ⟨TargetTopology.parent_rebind_preserves_validity _ _ index target executed,
                  identity.1.trans aligned, ?_, countEq, ?_⟩
                · change core.parent = true ↔ result.storage = some (.strong core.target)
                  change core.parent = false at parent
                  simp only [parent, storageEq, Bool.false_eq_true, reduceCtorEq]
                · change result.storage.isSome = decide (0 < cellOwners state)
                  rw [storageEq, zero]; rfl
              · rename_i different
                simp only [Option.some.injEq] at completed
                subst after
                exact noTarget (fun equal => different (WeakSlots.Value.strong.inj equal))

theorem parent_metadata_change_keeps_validity (cfg : Config) (state : State)
    (base : ParentRelease.State) (valid : Valid cfg state)
    (core : base.core = state.base.core) (bar : base.bar = state.base.bar) :
    Valid cfg { state with base } := by
  refine ⟨?_, ?_, ?_, valid.cells, ?_⟩
  · rw [core]; exact valid.target
  · rw [core]; exact valid.aligned
  · change base.core.parent = true ↔ base.bar = some (.strong base.core.target)
    rw [core, bar]; exact valid.edge
  · change base.bar.isSome = decide (0 < cellOwners state)
    rw [bar]; exact valid.occupied

theorem adding_cell_alias_preserves_validity (cfg : Config) (state : State) (cell : CellId)
    (valid : Valid cfg state) (occupied : state.base.bar.isSome = true) : Valid cfg (addCapture cell state) := by
  cases cell
  have countEq := valid.cells
  unfold CellCounted at countEq
  refine ⟨valid.target, valid.aligned, valid.edge, ?_, ?_⟩
  · have ownerEq : cellOwners (addCapture () state) = cellOwners state + 1 := by
      change (if state.entry.isSome then 1 else 0) + (state.captured.length + 1) =
        ((if state.entry.isSome then 1 else 0) + state.captured.length) + 1
      exact (Nat.add_assoc _ _ _).symm
    change OwnershipCounters.get TargetLifetime.encoding
      (OwnershipCounters.acquire TargetLifetime.encoding state.holders ()) () = cellOwners (addCapture () state)
    rw [ownerEq, OwnershipCounters.acquiring_updates_exactly_one_count, countEq]
    simp only [↓reduceIte]
  · change state.base.bar.isSome = decide (0 < cellOwners (addCapture () state))
    have positive : 0 < cellOwners (addCapture () state) := by
      simp only [cellOwners, addCapture, List.length_cons]; omega
    rw [occupied, decide_eq_true positive]

theorem capture_preserves_validity (cfg : Config) (state after : State)
    (valid : Valid cfg state) (completed : captureBar cfg state = some after) : Valid cfg after := by
  unfold captureBar at completed
  split at completed
  · cases entryEq : state.entry with
    | none => simp only [entryEq, Option.bind_none] at completed; cases completed
    | some cell =>
        cases barEq : state.base.bar with
        | none => simp only [entryEq, barEq, Option.bind_some, Option.map_none] at completed; cases completed
        | some value =>
            simp only [entryEq, barEq, Option.bind_some, Option.map_some, Option.some.injEq] at completed
            subst after
            exact adding_cell_alias_preserves_validity cfg state cell valid (by rw [barEq]; rfl)
  · cases completed

theorem duplicate_preserves_validity (cfg : Config) (state after : State) (index : Nat)
    (valid : Valid cfg state) (completed : duplicateCapture index state = some after) : Valid cfg after := by
  unfold duplicateCapture at completed
  cases selected : ArrayLocal.getAt state.captured index with
  | none => simp only [selected, Option.bind_none] at completed; cases completed
  | some cell =>
      cases barEq : state.base.bar with
      | none => simp only [selected, barEq, Option.bind_some, Option.map_none] at completed; cases completed
      | some value =>
          simp only [selected, barEq, Option.bind_some, Option.map_some, Option.some.injEq] at completed
          subst after
          exact adding_cell_alias_preserves_validity cfg state cell valid (by rw [barEq]; rfl)

theorem drop_capture_preserves_validity (cfg : Config) (state after : State) (index : Nat)
    (valid : Valid cfg state) (completed : dropCapture index state = some after) : Valid cfg after := by
  unfold dropCapture at completed
  cases capturedEq : state.captured with
  | nil => simp only [capturedEq] at completed; cases completed
  | cons cell rest =>
      simp only [capturedEq] at completed
      have positive : 0 < cellOwners state := by simp only [cellOwners, capturedEq, List.length_cons]; omega
      apply pending_cell_release_restores_validity cfg { state with captured := rest } after index cell
        valid.target valid.aligned valid.edge (valid.occupied.trans (decide_eq_true positive)) _ completed
      change OwnershipCounters.get TargetLifetime.encoding state.holders () = _
      rw [valid.cells]
      simp only [cellOwners, capturedEq, List.length_cons]
      omega

theorem hash_finalization_preserves_validity (cfg : Config) (state after : State) (index : Nat)
    (valid : Valid cfg state) (completed : finalizeHash cfg index state = some after) : Valid cfg after := by
  unfold finalizeHash at completed
  cases entryEq : state.entry with
  | none => simp only [entryEq, Option.bind_none] at completed; cases completed
  | some cell =>
      simp only [entryEq, Option.bind_some] at completed
      have different : state.base.core.target ≠ cfg.handle .oldHash := by
        rw [valid.aligned]
        intro equal
        have impossible := cfg.injective equal
        cases impossible
      have target := ParentRelease.retiring_a_distinct_hash_preserves_target_validity
        state.base.core _ different valid.target
      have positive : 0 < cellOwners state := by
        simp only [cellOwners, entryEq, Option.isSome_some, ↓reduceIte]; omega
      let staged : State := { state with
        entry := none
        base := { state.base with core := { state.base.core with
          registry := WeakSlots.retire state.base.core.registry (cfg.handle .oldHash) } } }
      apply pending_cell_release_restores_validity cfg staged after index cell target valid.aligned
        valid.edge (valid.occupied.trans (decide_eq_true positive)) _ completed
      change OwnershipCounters.get TargetLifetime.encoding state.holders () = cellOwners staged + 1
      rw [valid.cells]
      simp only [cellOwners, staged, entryEq, Option.isSome_some, Option.isSome_none,
        ↓reduceIte, Bool.false_eq_true]
      omega

theorem hash_release_preserves_validity (cfg : Config) (state after : State) (index : Nat)
    (valid : Valid cfg state) (completed : releaseHash cfg index state = some after) : Valid cfg after := by
  unfold releaseHash at completed
  cases prepared : ParentRelease.prepareHashRelease state.base with
  | none => simp only [prepared, Option.bind_none] at completed; cases completed
  | some result =>
      rcases result with ⟨base, last⟩
      have metadata := ParentRelease.prepared_hash_release_keeps_core_and_bar _ base last prepared
      have safe := parent_metadata_change_keeps_validity cfg state base valid metadata.1 metadata.2
      simp only [prepared, Option.bind_some] at completed
      cases last with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
          subst after; exact safe
      | true => exact hash_finalization_preserves_validity cfg _ after index safe completed

theorem root_write_preserves_validity (cfg : Config) (state after : State) (index : Nat)
    (incoming : WeakSlots.Value) (valid : Valid cfg state)
    (completed : writeRoot cfg incoming index state = some after) : Valid cfg after := by
  unfold writeRoot at completed
  cases prepared : ParentRelease.prepareRootWrite cfg incoming state.base with
  | none => simp only [prepared, Option.bind_none] at completed; cases completed
  | some result =>
      rcases result with ⟨base, outgoing⟩
      have metadata := ParentRelease.prepared_root_write_keeps_core_and_bar cfg incoming _ base outgoing prepared
      have safe := parent_metadata_change_keeps_validity cfg state base valid metadata.1 metadata.2
      simp only [prepared, Option.bind_some] at completed
      cases outgoing with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
          subst after; exact safe
      | true => exact hash_release_preserves_validity cfg _ after index safe completed

theorem binding_operation_keeps_validity (cfg : Config) (state : State) (core : TargetLifetime.State)
    (action : TargetLifetime.Action) (valid : Valid cfg state)
    (executed : TargetLifetime.step action state.base.core = some core)
    (parent : core.parent = state.base.core.parent) :
    Valid cfg { state with base := { state.base with core } } := by
  have identity := (TargetTopology.successful_step_preserves_identity_and_other_registry_bits
    action state.base.core core executed).1
  refine ⟨TargetTopology.successful_step_preserves_validity action _ core valid.target executed,
    identity.trans valid.aligned, ?_, valid.cells, valid.occupied⟩
  change core.parent = true ↔ state.base.bar = some (.strong core.target)
  rw [identity, parent]
  exact valid.edge

theorem enter_preserves_validity (cfg : Config) (state after : State)
    (selector : ArrayLocal.Selector) (text : String) (valid : Valid cfg state)
    (completed : enterPath cfg selector text state = some after) : Valid cfg after := by
  unfold enterPath at completed
  split at completed
  · simp only [Option.map_eq_some_iff] at completed
    rcases completed with ⟨core, executed, same⟩
    cases same
    exact binding_operation_keeps_validity cfg state core (.enter selector text) valid executed
      (TargetTopology.successful_step_parent_transition (.enter selector text) _ core executed)
  · cases completed

theorem leave_preserves_validity (cfg : Config) (state after : State) (index : Nat)
    (valid : Valid cfg state) (completed : leave index state = some after) : Valid cfg after := by
  unfold leave at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨core, executed, same⟩
  cases same
  exact binding_operation_keeps_validity cfg state core (.leave index) valid executed
    (TargetTopology.successful_step_parent_transition (.leave index) _ core executed)

inductive Action where
  | captureBar
  | duplicateCapture (slot : Nat)
  | dropCapture (index : Nat)
  | enter (selector : ArrayLocal.Selector) (text : String)
  | leave (index : Nat)
  | writeRoot (incoming : WeakSlots.Value) (index : Nat)
  | retainHashAlias
  | dropHashAlias (index : Nat)

def step (cfg : Config) : Action → State → Option State
  | .captureBar => captureBar cfg
  | .duplicateCapture slot => duplicateCapture slot
  | .dropCapture index => dropCapture index
  | .enter selector text => enterPath cfg selector text
  | .leave index => leave index
  | .writeRoot incoming index => writeRoot cfg incoming index
  | .retainHashAlias => retainHashAlias cfg
  | .dropHashAlias index => dropHashAlias cfg index

def run (cfg : Config) : List Action → State → Option State
  | [], state => some state
  | action :: rest, state => (step cfg action state).bind (run cfg rest)

theorem every_successful_step_preserves_cell_and_target_safety (cfg : Config) (action : Action)
    (state after : State) (valid : Valid cfg state)
    (completed : step cfg action state = some after) : Valid cfg after := by
  cases action with
  | captureBar => exact capture_preserves_validity cfg state after valid completed
  | duplicateCapture slot => exact duplicate_preserves_validity cfg state after slot valid completed
  | dropCapture index => exact drop_capture_preserves_validity cfg state after index valid completed
  | enter selector text => exact enter_preserves_validity cfg state after selector text valid completed
  | leave index => exact leave_preserves_validity cfg state after index valid completed
  | writeRoot incoming index => exact root_write_preserves_validity cfg state after index incoming valid completed
  | retainHashAlias =>
      change (ParentRelease.retainHashAlias cfg state.base).map _ = some after at completed
      simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨base, executed, same⟩
      cases same
      unfold ParentRelease.retainHashAlias at executed
      split at executed
      · simp only [Option.some.injEq] at executed
        subst base
        exact parent_metadata_change_keeps_validity cfg state _ valid rfl rfl
      · cases executed
  | dropHashAlias index =>
      change dropHashAlias cfg index state = some after at completed
      unfold dropHashAlias at completed
      cases aliasesEq : state.base.aliases with
      | zero => simp only [aliasesEq] at completed; cases completed
      | succ remaining =>
          simp only [aliasesEq] at completed
          exact hash_release_preserves_validity cfg { state with base := { state.base with aliases := remaining } } after index
            (parent_metadata_change_keeps_validity cfg state { state.base with aliases := remaining } valid rfl rfl) completed

theorem finite_execution_preserves_cell_and_target_safety (cfg : Config) (actions : List Action)
    (state after : State) (valid : Valid cfg state)
    (completed : run cfg actions state = some after) : Valid cfg after := by
  induction actions generalizing state with
  | nil => cases completed; exact valid
  | cons action rest ih =>
      unfold run at completed
      cases executed : step cfg action state with
      | none => simp only [executed, Option.bind_none] at completed; cases completed
      | some next =>
          simp only [executed, Option.bind_some] at completed
          exact ih next (every_successful_step_preserves_cell_and_target_safety cfg action state next valid executed) completed

theorem cell_release_keeps_hash_owner_metadata (state after : State) (index : Nat) (cell : CellId)
    (completed : releaseCell index cell state = some after) :
    after.base.root = state.base.root ∧ after.base.aliases = state.base.aliases ∧
      after.base.hashCounter = state.base.hashCounter := by
  unfold releaseCell at completed
  cases detached : HolderDetach.release TargetLifetime.encoding state.holders cell state.base.bar
      (fun storage _ => storage) (fun _ _ => none) with
  | none => simp only [detached, Option.bind_none] at completed; cases completed
  | some result =>
      simp only [detached, Option.bind_some] at completed
      cases payload : result.detached with
      | none =>
          simp only [payload, Option.some.injEq] at completed
          subst after
          exact ⟨rfl, rfl, rfl⟩
      | some value =>
          cases value with
          | undef => simp only [payload, Option.some.injEq] at completed; cases completed; exact ⟨rfl, rfl, rfl⟩
          | text _ => simp only [payload, Option.some.injEq] at completed; cases completed; exact ⟨rfl, rfl, rfl⟩
          | weak _ => simp only [payload, Option.some.injEq] at completed; cases completed; exact ⟨rfl, rfl, rfl⟩
          | strong array =>
              simp only [payload] at completed
              split at completed
              · simp only [Option.map_eq_some_iff] at completed
                rcases completed with ⟨_, _, same⟩
                cases same
                exact ⟨rfl, rfl, rfl⟩
              · simp only [Option.some.injEq] at completed; cases completed; exact ⟨rfl, rfl, rfl⟩

theorem hash_finalization_keeps_hash_owner_metadata (cfg : Config) (state after : State) (index : Nat)
    (completed : finalizeHash cfg index state = some after) :
    after.base.root = state.base.root ∧ after.base.aliases = state.base.aliases ∧
      after.base.hashCounter = state.base.hashCounter := by
  unfold finalizeHash at completed
  cases entryEq : state.entry with
  | none => simp only [entryEq, Option.bind_none] at completed; cases completed
  | some cell =>
      simp only [entryEq, Option.bind_some] at completed
      exact cell_release_keeps_hash_owner_metadata { state with
        entry := none
        base := { state.base with core := { state.base.core with
          registry := WeakSlots.retire state.base.core.registry (cfg.handle .oldHash) } } } after index cell completed

theorem pending_hash_release_restores_hash_count (cfg : Config) (state after : State) (index : Nat)
    (pending : OwnershipCounters.get TargetLifetime.encoding state.base.hashCounter () = ParentRelease.hashOwners cfg state.base + 1)
    (completed : releaseHash cfg index state = some after) : ParentRelease.HashCounted cfg after.base := by
  unfold releaseHash at completed
  cases prepared : ParentRelease.prepareHashRelease state.base with
  | none => simp only [prepared, Option.bind_none] at completed; cases completed
  | some result =>
      rcases result with ⟨base, last⟩
      have delta := ParentRelease.prepared_hash_release_decrements_count_and_keeps_owners state.base base last prepared
      have countEq : OwnershipCounters.get TargetLifetime.encoding base.hashCounter () = ParentRelease.hashOwners cfg state.base := by omega
      have rootsEq : ParentRelease.hashOwners cfg base = ParentRelease.hashOwners cfg state.base := by
        unfold ParentRelease.hashOwners
        rw [delta.2.1, delta.2.2]
      simp only [prepared, Option.bind_some] at completed
      cases last with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
          subst after
          exact countEq.trans rootsEq.symm
      | true =>
          have metadata := hash_finalization_keeps_hash_owner_metadata cfg { state with base } after index completed
          unfold ParentRelease.HashCounted ParentRelease.hashOwners
          rw [metadata.1, metadata.2.1, metadata.2.2]
          exact countEq.trans rootsEq.symm

theorem root_write_preserves_hash_count (cfg : Config) (state after : State) (index : Nat)
    (incoming : WeakSlots.Value) (counted : ParentRelease.HashCounted cfg state.base)
    (completed : writeRoot cfg incoming index state = some after) : ParentRelease.HashCounted cfg after.base := by
  unfold writeRoot at completed
  cases prepared : ParentRelease.prepareRootWrite cfg incoming state.base with
  | none => simp only [prepared, Option.bind_none] at completed; cases completed
  | some result =>
      rcases result with ⟨base, outgoing⟩
      have pending := ParentRelease.prepared_root_write_has_exact_pending_hash_count cfg incoming state.base base outgoing counted prepared
      simp only [prepared, Option.bind_some] at completed
      cases outgoing with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
          subst after
          change OwnershipCounters.get TargetLifetime.encoding base.hashCounter () = ParentRelease.hashOwners cfg base
          simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using pending
      | true =>
          apply pending_hash_release_restores_hash_count cfg { state with base } after index _ completed
          exact pending

theorem same_hash_metadata_preserves_count (cfg : Config) (state after : State)
    (counted : ParentRelease.HashCounted cfg state.base)
    (metadata : after.base.root = state.base.root ∧ after.base.aliases = state.base.aliases ∧
      after.base.hashCounter = state.base.hashCounter) : ParentRelease.HashCounted cfg after.base := by
  unfold ParentRelease.HashCounted ParentRelease.hashOwners at *
  rw [metadata.1, metadata.2.1, metadata.2.2]
  exact counted

theorem successful_step_preserves_hash_count (cfg : Config) (action : Action) (state after : State)
    (counted : ParentRelease.HashCounted cfg state.base)
    (completed : step cfg action state = some after) : ParentRelease.HashCounted cfg after.base := by
  cases action with
  | writeRoot incoming index => exact root_write_preserves_hash_count cfg state after index incoming counted completed
  | dropCapture index =>
      change dropCapture index state = some after at completed
      unfold dropCapture at completed
      cases capturedEq : state.captured with
      | nil => simp only [capturedEq] at completed; cases completed
      | cons cell rest =>
          simp only [capturedEq] at completed
          exact same_hash_metadata_preserves_count cfg { state with captured := rest } after counted
            (cell_release_keeps_hash_owner_metadata _ after index cell completed)
  | dropHashAlias index =>
      change dropHashAlias cfg index state = some after at completed
      unfold dropHashAlias at completed
      cases aliasesEq : state.base.aliases with
      | zero => simp only [aliasesEq] at completed; cases completed
      | succ remaining =>
          simp only [aliasesEq] at completed
          apply pending_hash_release_restores_hash_count cfg { state with base := { state.base with aliases := remaining } } after index _ completed
          change OwnershipCounters.get TargetLifetime.encoding state.base.hashCounter () = _
          rw [counted]
          simp only [ParentRelease.hashOwners, aliasesEq]
          omega
  | retainHashAlias =>
      change (ParentRelease.retainHashAlias cfg state.base).map _ = some after at completed
      simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨base, executed, same⟩
      cases same
      exact (ParentRelease.retaining_hash_alias_preserves_exact_count cfg _ base counted executed).1
  | captureBar =>
      change captureBar cfg state = some after at completed
      unfold captureBar at completed
      split at completed
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at completed
        rcases completed with ⟨cell, _, value, _, same⟩
        cases same
        exact counted
      · cases completed
  | duplicateCapture slot =>
      change duplicateCapture slot state = some after at completed
      unfold duplicateCapture at completed
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at completed
      rcases completed with ⟨cell, _, value, _, same⟩
      cases same
      exact counted
  | enter selector text =>
      change enterPath cfg selector text state = some after at completed
      unfold enterPath at completed
      split at completed
      · simp only [Option.map_eq_some_iff] at completed
        rcases completed with ⟨core, _, same⟩
        cases same
        exact counted
      · cases completed
  | leave index =>
      change leave index state = some after at completed
      unfold leave at completed
      simp only [Option.map_eq_some_iff] at completed
      rcases completed with ⟨core, _, same⟩
      cases same
      exact counted

theorem finite_execution_preserves_hash_count (cfg : Config) (actions : List Action)
    (state after : State) (counted : ParentRelease.HashCounted cfg state.base)
    (completed : run cfg actions state = some after) : ParentRelease.HashCounted cfg after.base := by
  induction actions generalizing state with
  | nil => cases completed; exact counted
  | cons action rest ih =>
      unfold run at completed
      cases executed : step cfg action state with
      | none => simp only [executed, Option.bind_none] at completed; cases completed
      | some next =>
          simp only [executed, Option.bind_some] at completed
          exact ih next (successful_step_preserves_hash_count cfg action state next counted executed) completed

end PerlLocal.AliasedParent
