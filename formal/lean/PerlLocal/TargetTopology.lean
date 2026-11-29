import PerlLocal.TargetLifetime
import PerlLocal.ArrayOwners

/-! Reachable-state safety for the guarded one-target lifecycle. ExactArena
covers the dedicated text-cell arena, not unrelated cells in a larger heap.
Alive is required only at public operation boundaries, not while an owner
edge has been removed and its counter decrement is pending. -/
namespace PerlLocal.TargetTopology
open TargetLifetime

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def cellCount (state : TargetLifetime.State) (cell : Nat) : Nat :=
  OwnershipCounters.occurrences cell (childHolders state)

def ExactArena (state : TargetLifetime.State) : Prop :=
  ∀ cell, (∃ text, state.cells cell = some text) ↔ 0 < cellCount state cell

structure Valid (state : TargetLifetime.State) : Prop where
  counted : TargetLifetime.Counted state
  arena : ExactArena state
  shape : state.shape.isSome = decide (0 < owners state)
  live : state.registry state.target = decide (0 < owners state)

theorem entry_has_fresh_shape_and_cell (state after : TargetLifetime.State)
    (selector : ArrayLocal.Selector) (text : String)
    (completed : enter selector text state = some after) :
    ∃ shape index previous,
      state.shape = some shape ∧
      ArrayLocal.resolveIndex selector shape.length = some index ∧
      ArrayLocal.getAt shape index = some previous ∧ state.cells state.next = none ∧
      after = { state with
        shape := some (ArrayLocal.replace shape index state.next)
        cells := fun query => if query = state.next then some text else state.cells query
        next := state.next + 1
        frames := { selector, previous } :: state.frames
        counter := OwnershipCounters.acquire encoding state.counter () } := by
  unfold enter at completed
  cases shapeEq : state.shape with
  | none => simp only [shapeEq] at completed; cases completed
  | some shape =>
      cases indexEq : ArrayLocal.resolveIndex selector shape.length with
      | none => simp [shapeEq, ArrayLocal.enter, Bind.bind, Pure.pure, Option.bind, indexEq] at completed
      | some index =>
          cases previousEq : ArrayLocal.getAt shape index with
          | none => simp [shapeEq, ArrayLocal.enter, Bind.bind, Pure.pure, Option.bind, indexEq, previousEq] at completed
          | some previous =>
              simp only [shapeEq, ArrayLocal.enter, Bind.bind, Pure.pure, Option.bind, indexEq, previousEq] at completed
              split at completed
              · cases completed
              · rename_i fresh
                simp only [Option.some.injEq] at completed
                exact ⟨shape, index, previous, rfl, indexEq, previousEq,
                  Decidable.not_not.mp fresh, completed.symm⟩

theorem entry_adds_only_the_fresh_cell_holder (state after : TargetLifetime.State)
    (selector : ArrayLocal.Selector) (text : String)
    (completed : enter selector text state = some after) (query : Nat) :
    cellCount after query = cellCount state query + if query = state.next then 1 else 0 := by
  rcases entry_has_fresh_shape_and_cell state after selector text completed with
    ⟨shape, index, previous, shapeEq, _, selected, _, same⟩
  have delta := ArrayOwners.replacing_counts_exactly_the_displaced_occurrence
    shape index previous state.next query selected
  rw [same]
  simp only [cellCount, childHolders, shapeEq, Option.getD_some, List.map_cons,
    CounterRelease.occurrences_append, OwnershipCounters.occurrences]
  omega

theorem entry_preserves_exact_text_arena (state after : TargetLifetime.State)
    (selector : ArrayLocal.Selector) (text : String) (arena : ExactArena state)
    (completed : enter selector text state = some after) : ExactArena after := by
  have delta := entry_adds_only_the_fresh_cell_holder state after selector text completed
  rcases entry_has_fresh_shape_and_cell state after selector text completed with
    ⟨shape, index, previous, _, _, _, fresh, same⟩
  intro cell
  by_cases equal : cell = state.next
  · have positive : 0 < cellCount after cell := by
      rw [delta, ite_eq_left equal]
      omega
    constructor
    · intro _; exact positive
    · intro _; exact ⟨text, by rw [same]; simp only [equal, ↓reduceIte]⟩
  · have cellsEq : after.cells cell = state.cells cell := by
      rw [same]
      exact ite_eq_right equal
    rw [cellsEq, arena cell, delta, ite_eq_right equal, Nat.add_zero]

theorem restoring_holder_balance (shape : List Nat) (index outgoing query : Nat)
    (saved : ArrayLocal.Saved Nat) (rest : List (ArrayLocal.Saved Nat))
    (selected : ArrayLocal.getAt shape index = some outgoing) :
    OwnershipCounters.occurrences query (shape ++ (saved :: rest).map (·.previous)) =
      OwnershipCounters.occurrences query (ArrayLocal.replace shape index saved.previous ++ rest.map (·.previous)) +
      if query = outgoing then 1 else 0 := by
  have delta := ArrayOwners.replacing_counts_exactly_the_displaced_occurrence
    shape index outgoing saved.previous query selected
  simp only [List.map_cons, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
  omega

theorem preparation_preserves_exact_text_arena (state prepared : TargetLifetime.State)
    (arena : ExactArena state) (completed : prepareLeave state = some prepared) : ExactArena prepared := by
  rcases prepared_exit_captures_actual_restoration state prepared completed with
    ⟨saved, rest, shape, index, outgoing, framesEq, shapeEq, resolved, selected, unaliased, same⟩
  have concreteDelta : ∀ query, cellCount state query = cellCount prepared query + if query = outgoing then 1 else 0 := by
    intro query
    rw [same]
    simp only [cellCount, childHolders, shapeEq, framesEq, Option.getD_some]
    exact restoring_holder_balance shape index outgoing query saved rest selected
  intro cell
  by_cases equal : cell = outgoing
  · have zero : cellCount prepared cell = 0 := by
      rw [same]
      apply (OwnershipCounters.occurrences_zero_iff_absent _ _).mpr
      exact fun member => unaliased (equal ▸ member)
    have absent : prepared.cells cell = none := by
      rw [same]
      simp only [eraseCell, equal, ↓reduceIte]
    rw [absent, zero]
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro impossible; exact False.elim (Nat.not_lt_zero _ impossible)
  · have cellsEq : prepared.cells cell = state.cells cell := by
      rw [same]
      exact erasing_one_cell_keeps_every_other_cell _ _ _ equal
    have countsEq : cellCount state cell = cellCount prepared cell := by
      have count := concreteDelta cell
      simp only [ite_eq_right equal, Nat.add_zero] at count
      exact count
    rw [cellsEq, arena cell, countsEq]

theorem destruction_preserves_exact_arena_when_no_frames_remain (state : TargetLifetime.State)
    (index : Nat) (arena : ExactArena state) (frames : state.frames = []) :
    ExactArena (destroy index state) := by
  intro cell
  have absent : (destroy index state).cells cell = none := by
    by_cases member : cell ∈ state.shape.getD []
    · exact erased_children_are_absent _ _ _ member
    · have zero : cellCount state cell = 0 := by
        apply (OwnershipCounters.occurrences_zero_iff_absent _ _).mpr
        simpa only [childHolders, frames, List.map_nil, List.append_nil] using member
      have oldAbsent : state.cells cell = none := by
        cases observed : state.cells cell with
        | none => rfl
        | some text =>
            have positive := (arena cell).mp ⟨text, observed⟩
            rw [zero] at positive
            exact False.elim (Nat.not_lt_zero _ positive)
      rw [show (destroy index state).cells cell = eraseChildren state.cells (state.shape.getD []) cell from rfl,
        detaching_children_preserves_every_other_cell _ _ _ member, oldAbsent]
  have zero : cellCount (destroy index state) cell = 0 := by
    simp only [cellCount, childHolders, destroy, frames, Option.getD_none,
      List.map_nil, List.nil_append, OwnershipCounters.occurrences]
  rw [absent, zero]
  constructor
  · rintro ⟨_, impossible⟩; cases impossible
  · intro impossible; exact False.elim (Nat.not_lt_zero _ impossible)

theorem pending_release_restores_validity (state after : TargetLifetime.State) (index : Nat)
    (pending : OwnershipCounters.get encoding state.counter () = owners state + 1)
    (arena : ExactArena state) (shape : state.shape.isSome = true)
    (live : state.registry state.target = true)
    (completed : releaseTarget index state = some after) : Valid after := by
  have counted := release_preserves_exact_target_count state after index pending completed
  unfold releaseTarget at completed
  cases released : OwnershipCounters.release encoding state.counter () with
  | none => simp only [released, Option.map_none] at completed; cases completed
  | some result =>
      rcases result with ⟨counter, last⟩
      have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
        encoding state.counter counter () last released
      simp only [released, Option.map_some, Option.some.injEq] at completed
      cases last with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at completed
          subst after
          have notOne : OwnershipCounters.get encoding state.counter () ≠ 1 := by
            intro one
            have impossible := delta.2.2.mpr one
            cases impossible
          have positive : 0 < owners state := by omega
          exact ⟨counted, arena, shape.trans (decide_eq_true positive).symm,
            live.trans (decide_eq_true positive).symm⟩
      | true =>
          simp only [↓reduceIte] at completed
          subst after
          have one := delta.2.2.mp rfl
          have zero : owners state = 0 := by omega
          have noEdges := last_pending_release_has_no_remaining_target_edges state pending one
          refine ⟨counted, destruction_preserves_exact_arena_when_no_frames_remain _ index arena noEdges.2, ?_, ?_⟩
          · change false = decide (0 < owners state)
            rw [zero]; rfl
          · change (WeakSlots.retire state.registry state.target) state.target = decide (0 < owners state)
            simp only [WeakSlots.retire, ↓reduceIte, zero, Nat.lt_irrefl, decide_false]

theorem entry_preserves_validity (state after : TargetLifetime.State)
    (selector : ArrayLocal.Selector) (text : String) (valid : Valid state)
    (completed : enter selector text state = some after) : Valid after := by
  rcases entry_has_fresh_shape_and_cell state after selector text completed with
    ⟨shape, index, previous, shapeEq, _, _, _, same⟩
  have beforePositive : 0 < owners state := of_decide_eq_true (valid.shape.symm.trans (by rw [shapeEq]; rfl))
  have afterPositive : 0 < owners after := by
    rw [same]
    simp only [owners, List.length_cons]
    omega
  refine ⟨successful_entry_adds_exactly_one_target_owner _ _ _ _ valid.counted completed,
    entry_preserves_exact_text_arena _ _ _ _ valid.arena completed, ?_, ?_⟩
  · rw [decide_eq_true afterPositive, same]; rfl
  · rw [decide_eq_true afterPositive, same]
    exact valid.live.trans (decide_eq_true beforePositive)

theorem parent_rebind_preserves_validity (state after : TargetLifetime.State) (index : Nat)
    (valid : Valid state) (completed : rebindParent index state = some after) : Valid after := by
  unfold rebindParent at completed
  split at completed
  · rename_i parent
    have positive : 0 < owners state := by simp only [owners, parent, ↓reduceIte]; omega
    apply pending_release_restores_validity { state with parent := false } after index _ valid.arena
      (valid.shape.trans (decide_eq_true positive)) (valid.live.trans (decide_eq_true positive)) completed
    change OwnershipCounters.get encoding state.counter () = _
    rw [valid.counted]
    simp only [owners, parent, Bool.false_eq_true, ↓reduceIte]
    omega
  · cases completed

theorem exit_preserves_validity (state after : TargetLifetime.State) (index : Nat)
    (valid : Valid state) (completed : leave index state = some after) : Valid after := by
  unfold leave at completed
  cases preparedEq : prepareLeave state with
  | none => simp only [preparedEq, Option.bind_none] at completed; cases completed
  | some prepared =>
      simp only [preparedEq, Option.bind_some] at completed
      have arena := preparation_preserves_exact_text_arena state prepared valid.arena preparedEq
      have counts := prepared_exit_removes_one_target_owner state prepared preparedEq
      rcases prepared_exit_captures_actual_restoration state prepared preparedEq with
        ⟨saved, rest, shape, position, outgoing, framesEq, shapeEq, _, _, _, same⟩
      have positive : 0 < owners state := by
        simp only [owners, framesEq, List.length_cons]; omega
      apply pending_release_restores_validity prepared after index _ arena
        (by rw [same]; rfl) _ completed
      · rw [counts.2, valid.counted]; exact counts.1
      · rw [same]
        exact valid.live.trans (decide_eq_true positive)

theorem successful_step_preserves_validity (action : TargetLifetime.Action)
    (state after : TargetLifetime.State) (valid : Valid state)
    (completed : TargetLifetime.step action state = some after) : Valid after := by
  cases action with
  | enter selector text => exact entry_preserves_validity _ _ _ _ valid completed
  | leave index => exact exit_preserves_validity _ _ _ valid completed
  | rebindParent index => exact parent_rebind_preserves_validity _ _ _ valid completed

theorem finite_execution_preserves_validity (actions : List TargetLifetime.Action)
    (state after : TargetLifetime.State) (valid : Valid state)
    (completed : TargetLifetime.run actions state = some after) : Valid after := by
  induction actions generalizing state with
  | nil => cases completed; exact valid
  | cons action rest ih =>
      unfold TargetLifetime.run at completed
      cases executed : TargetLifetime.step action state with
      | none => simp only [executed, Option.bind_none] at completed; cases completed
      | some next =>
          simp only [executed, Option.bind_some] at completed
          exact ih next (successful_step_preserves_validity action state next valid executed) completed

theorem release_preserves_identity_and_other_registry_bits
    (state after : TargetLifetime.State) (index : Nat)
    (completed : releaseTarget index state = some after) :
    after.target = state.target ∧ after.observer = state.observer ∧
      ∀ other, other ≠ state.target → after.registry other = state.registry other := by
  unfold releaseTarget at completed
  cases released : OwnershipCounters.release encoding state.counter () with
  | none => simp only [released, Option.map_none] at completed; cases completed
  | some result =>
      rcases result with ⟨counter, last⟩
      simp only [released, Option.map_some, Option.some.injEq] at completed
      subst after
      cases last with
      | false => exact ⟨rfl, rfl, fun _ _ => rfl⟩
      | true =>
          refine ⟨rfl, rfl, ?_⟩
          intro other different
          exact ite_eq_right different

theorem release_keeps_parent_bit (state after : TargetLifetime.State) (index : Nat)
    (completed : releaseTarget index state = some after) : after.parent = state.parent := by
  unfold releaseTarget at completed
  cases released : OwnershipCounters.release encoding state.counter () with
  | none => simp only [released, Option.map_none] at completed; cases completed
  | some result =>
      rcases result with ⟨counter, last⟩
      simp only [released, Option.map_some, Option.some.injEq] at completed
      subst after
      cases last <;> rfl

theorem successful_step_parent_transition
    (action : TargetLifetime.Action) (state after : TargetLifetime.State)
    (completed : TargetLifetime.step action state = some after) :
    after.parent = match action with | .rebindParent _ => false | _ => state.parent := by
  cases action with
  | enter selector text =>
      change after.parent = state.parent
      rcases entry_has_fresh_shape_and_cell state after selector text completed with
        ⟨_, _, _, _, _, _, _, same⟩
      rw [same]
  | leave index =>
      change (prepareLeave state).bind (releaseTarget index) = some after at completed
      cases preparedEq : prepareLeave state with
      | none => simp only [preparedEq, Option.bind_none] at completed; cases completed
      | some prepared =>
          simp only [preparedEq, Option.bind_some] at completed
          rcases prepared_exit_captures_actual_restoration state prepared preparedEq with
            ⟨_, _, _, _, _, _, _, _, _, _, same⟩
          have preserved := release_keeps_parent_bit prepared after index completed
          rw [same] at preserved
          exact preserved
  | rebindParent index =>
      change rebindParent index state = some after at completed
      unfold rebindParent at completed
      split at completed
      · exact release_keeps_parent_bit { state with parent := false } after index completed
      · cases completed

theorem successful_step_preserves_identity_and_other_registry_bits
    (action : TargetLifetime.Action) (state after : TargetLifetime.State)
    (completed : TargetLifetime.step action state = some after) :
    after.target = state.target ∧ after.observer = state.observer ∧
      ∀ other, other ≠ state.target → after.registry other = state.registry other := by
  cases action with
  | enter selector text =>
      rcases entry_has_fresh_shape_and_cell state after selector text completed with
        ⟨_, _, _, _, _, _, _, same⟩
      rw [same]
      exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | leave index =>
      change (prepareLeave state).bind (releaseTarget index) = some after at completed
      cases preparedEq : prepareLeave state with
      | none => simp only [preparedEq, Option.bind_none] at completed; cases completed
      | some prepared =>
          simp only [preparedEq, Option.bind_some] at completed
          rcases prepared_exit_captures_actual_restoration state prepared preparedEq with
            ⟨_, _, _, _, _, _, _, _, _, _, same⟩
          have preserved := release_preserves_identity_and_other_registry_bits prepared after index completed
          rw [same] at preserved
          exact preserved
  | rebindParent index =>
      change rebindParent index state = some after at completed
      unfold rebindParent at completed
      split at completed
      · exact release_preserves_identity_and_other_registry_bits { state with parent := false } after index completed
      · cases completed

end PerlLocal.TargetTopology
