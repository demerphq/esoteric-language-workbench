import PerlLocal.ArrayScopes

namespace PerlLocal.ArrayScopeExamples
open Places AggregateViews MixedPaths ArrayScopes

def encoding : MixedPaths.Encoding where
  entries := fun _ => []
  arrays := fun _ => [] -- only array 20 is queried

def initial : ArrayScopes.State where
  machine := {
    core := {
      state := {
        heap := {
          entries := fun _ => .absent
          cells := fun location => match location with
            | 0 => .text "a" | 1 => .text "old" | 2 => .text "c" | _ => .undef
          arrays := fun _ => [] }
        scope := { view := .empty } }
      next := 3 }
    baseArrays := fun object => if object = 20 then [0, 1, 2] else [] }

theorem initial_array_scope_is_well_formed : ArrayScopes.WellFormed initial := by
  constructor
  · constructor
    · constructor
      · intro place; trivial
      · intro key; simp [initial, Views.get, HashAllocation.OverrideBound]
      · intro frame member; simp [initial] at member
      · intro location member; simp [initial] at member
    · intro object
      by_cases same : object = 20 <;> simp [initial, same, ShapeBound]
    · intro key cells found; simp [initial, Views.get] at found
  · intro frame member; simp [initial] at member

def capturedOld : Option ArrayScopes.State := ArrayScopes.capture encoding 20 (.fromEnd 2) initial

def entered : Option ArrayScopes.State := capturedOld.bind
  (ArrayScopes.enter encoding 20 (.fromEnd 2) (.text "temp"))

def capturedTemporary : Option ArrayScopes.State := entered.bind (ArrayScopes.capture encoding 20 (.fromEnd 2))

def grow (state : ArrayScopes.State) : ArrayScopes.State :=
  let withHead := ArrayScopes.allocate (.text "head") state
  let withTail := ArrayScopes.allocate (.text "tail") withHead
  ArrayScopes.setShape encoding 20
    (state.machine.core.next :: shape encoding state.machine 20 ++ [withHead.machine.core.next]) withTail

theorem growing_preserves_allocation (state : ArrayScopes.State) (well : ArrayScopes.WellFormed state) :
    ArrayScopes.WellFormed (grow state) := by
  have head := allocation_preserves_saved_array_roots (.text "head") state well
  have tail := allocation_preserves_saved_array_roots (.text "tail") _ head
  apply shape_change_preserves_saved_array_roots
  · exact tail
  · intro location member
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at member
    have old := selected_shape_is_allocated encoding state.machine 20 well.machine
    rcases member with (equal | member) | equal
    · subst location
      change state.machine.core.next < state.machine.core.next + 1 + 1
      exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    · have bound := old location member
      change location < state.machine.core.next + 1 + 1
      exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt bound)
    · subst location
      exact Nat.lt_succ_self _

def AllWell (option : Option ArrayScopes.State) : Prop :=
  ∀ state, option = some state → ArrayScopes.WellFormed state

theorem mapped_states_keep_allocation (option : Option ArrayScopes.State) (transform : ArrayScopes.State → ArrayScopes.State)
    (well : AllWell option) (preserves : ∀ state, ArrayScopes.WellFormed state → ArrayScopes.WellFormed (transform state)) :
    AllWell (option.map transform) := by
  intro state found
  cases source : option with
  | none => simp [source] at found
  | some original =>
      simp [source] at found
      subst state
      exact preserves original (well original source)

theorem bound_states_keep_allocation (option : Option ArrayScopes.State)
    (transform : ArrayScopes.State → Option ArrayScopes.State) (well : AllWell option)
    (preserves : ∀ state result, ArrayScopes.WellFormed state → transform state = some result → ArrayScopes.WellFormed result) :
    AllWell (option.bind transform) := by
  intro state found
  cases source : option with
  | none => simp [source] at found
  | some original =>
      simp only [source, Option.bind_some] at found
      exact preserves original state (well original source) found

def body : Option ArrayScopes.State := capturedTemporary.map fun state =>
  ArrayScopes.writeCaptured 1 (.text "old+") (grow state)

def restored : Option ArrayScopes.State := body.bind (ArrayScopes.leave encoding)

def escapedWrite : Option ArrayScopes.State := restored.map (ArrayScopes.writeCaptured 0 (.text "temp+"))

theorem all_example_stages_preserve_allocation : AllWell escapedWrite := by
  have old : AllWell capturedOld := fun state found => capturing_selected_cell_preserves_allocation
    encoding 20 (.fromEnd 2) initial state initial_array_scope_is_well_formed found
  have localized : AllWell entered := bound_states_keep_allocation _ _ old
    (fun state result well found => entering_preserves_allocation encoding 20 (.fromEnd 2) (.text "temp") state result well found)
  have temporary : AllWell capturedTemporary := bound_states_keep_allocation _ _ localized
    (fun state result well found => capturing_selected_cell_preserves_allocation encoding 20 (.fromEnd 2) state result well found)
  have bodyBound : AllWell body := mapped_states_keep_allocation _ _ temporary
    (fun state well => captured_write_preserves_allocation 1 (.text "old+") _ (growing_preserves_allocation state well))
  have restoredBound : AllWell restored := bound_states_keep_allocation _ _ bodyBound
    (fun state result well found => leaving_preserves_allocation encoding state result well found)
  exact mapped_states_keep_allocation _ _ restoredBound
    (fun state well => captured_write_preserves_allocation 0 (.text "temp+") state well)

def contents (state : ArrayScopes.State) : List Datum :=
  (shape encoding state.machine 20).map state.machine.core.state.heap.cells

def reference (state : ArrayScopes.State) (index : Nat) : Datum :=
  match state.machine.core.captured[index]? with
  | none => .undef
  | some location => state.machine.core.state.heap.cells location

theorem current_selector_restores_different_position :
    body.map (fun state => shape encoding state.machine 20) = some [4, 0, 3, 2, 5] ∧
    restored.map (fun state => shape encoding state.machine 20) = some [4, 0, 3, 1, 5] := by decide

theorem old_and_temporary_references_keep_cell_identity :
    restored.map (fun state => state.machine.core.captured) = some [3, 1] ∧
    restored.map (fun state => reference state 1) = some (.text "old+") ∧
    restored.map (fun state => reference state 0) = some (.text "temp") ∧
    escapedWrite.map contents = some [.text "head", .text "a", .text "temp+", .text "old+", .text "tail"] := by decide

theorem fixed_original_index_would_restore_wrong_position :
    ArrayLocal.replace [4, 0, 3, 2, 5] 1 1 ≠ [4, 0, 3, 1, 5] := by decide

def text : Datum → String
  | .text value => value
  | _ => "wrong"

def values (state : ArrayScopes.State) : String := String.intercalate "," ((contents state).map text)

def line (label : String) (state : ArrayScopes.State) : String :=
  s!"{label}:{values state}:{text (reference state 1)}:{text (reference state 0)}\n"

def observations : String :=
  (match body with | none => "missing body\n" | some state => line "inside" state) ++
  (match restored with | none => "missing restore\n" | some state => line "after" state) ++
  (match escapedWrite with | none => "missing escaped\n" | some state => s!"escaped:{values state}\n")

end PerlLocal.ArrayScopeExamples
