import PerlLocal.MixedPaths

namespace PerlLocal.MixedExamples
open Places AggregateViews MixedPaths

def encoding : MixedPaths.Encoding where
  entries := fun place =>
    if place = .hashElement 10 "bar" then [false, false]
    else if place = .hashElement 30 "baz" then [false, true]
    else if place = .hashElement 50 "a" then [true, false]
    else [true, true] -- hash 60 baz is the only other queried hash place
  arrays := fun object =>
    if object = 20 then [false, false]
    else if object = 40 then [false, true] else [true, false] -- queried array 70

def initial : MixedPaths.Machine where
  core := {
    state := {
      heap := {
        entries := fun place =>
          if place = .hashElement 10 "bar" then .cell 0
          else if place = .hashElement 30 "baz" then .cell 2
          else if place = .hashElement 50 "a" then .cell 3
          else if place = .hashElement 60 "baz" then .cell 4 else .absent
        cells := fun location => match location with
          | 0 => .arrayRef 20 | 1 => .hashRef 30 | 2 => .arrayRef 40
          | 3 => .text "b" | 4 => .arrayRef 70
          | 5 => .integer 1 | 6 => .integer 2 | 7 => .integer 3 | 8 => .integer 9 | _ => .undef
        arrays := fun _ => [] } -- mixed reads use the cell-handle shape provider exclusively
      scope := { view := .empty } }
    next := 9 }
  baseArrays := fun object =>
    if object = 20 then [1] else if object = 40 then [5, 6, 7] else if object = 70 then [8] else []

theorem initial_mixed_state_is_well_formed : MixedPaths.WellFormed initial := by
  constructor
  · constructor
    · intro place
      simp only [initial]
      repeat' split
      all_goals simp [HashAllocation.EntryBound]
    · intro key
      simp [initial, Views.get, HashAllocation.OverrideBound]
    · intro frame member
      simp [initial] at member
    · intro location member
      simp [initial] at member
  · intro object
    simp only [initial]
    repeat' split
    all_goals simp [ShapeBound]
  · intro key cells found
    simp [initial, Views.get] at found

def parents : List Hop := [.hash "bar", .array (.fromStart 0)]
def captured : Option Datum := MixedPaths.resolve encoding initial (.hashRef 10) parents

def entered : Option MixedPaths.Machine :=
  MixedPaths.localize encoding initial (.hashRef 10) parents "baz" (.hashRef 50)

def unshiftNewParent (machine : MixedPaths.Machine) : MixedPaths.Machine :=
  setShape encoding (MixedPaths.allocate (.hashRef 60) machine) 20
    (machine.core.next :: shape encoding machine 20)

theorem unshift_keeps_allocation_bounds (machine : MixedPaths.Machine) (well : MixedPaths.WellFormed machine) :
    MixedPaths.WellFormed (unshiftNewParent machine) := by
  apply setting_bounded_shape_preserves_allocation
  · exact allocation_preserves_all_array_roots machine (.hashRef 60) well
  · intro location member
    simp only [List.mem_cons] at member
    rcases member with equal | member
    · subst location
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (selected_shape_is_allocated encoding machine 20 well location member)

def body : Option MixedPaths.Machine := entered.map unshiftNewParent

def restored : Option MixedPaths.Machine := body.map leaveHash

def capturedBaz (machine : MixedPaths.Machine) : Datum :=
  match captured with
  | some (.hashRef object) => readHash machine.core.state.heap encoding.entries machine.core.state.scope.view object "baz"
  | _ => .undef

def currentBaz (machine : MixedPaths.Machine) : Datum :=
  match MixedPaths.resolve encoding machine (.hashRef 10) parents with
  | some (.hashRef object) => readHash machine.core.state.heap encoding.entries machine.core.state.scope.view object "baz"
  | _ => .undef

theorem topology_change_does_not_retarget_hash_localization :
    captured = some (.hashRef 30) ∧ body.map capturedBaz = some (.hashRef 50) ∧
    body.map currentBaz = some (.arrayRef 70) ∧ restored.map capturedBaz = some (.arrayRef 40) ∧
    restored.map currentBaz = some (.arrayRef 70) := by decide

theorem shape_edit_uses_new_cell_without_copying_old_elements :
    body.map (fun machine => shape encoding machine 20) = some [10, 1] ∧
    restored.map (fun machine => shape encoding machine 20) = some [10, 1] := by decide

def kind : Datum → String
  | .arrayRef _ => "ARRAY" | .hashRef _ => "HASH" | _ => "wrong"

def array (machine : MixedPaths.Machine) : Datum → String
  | .arrayRef object => arrayText ((shape encoding machine object).map machine.core.state.heap.cells)
  | _ => "wrong"

def observations : String :=
  (match body with
    | none => "missing body\n"
    | some machine =>
        let value := match capturedBaz machine with
          | .hashRef object => match readHash machine.core.state.heap encoding.entries machine.core.state.scope.view object "a" with
              | .text value => value | _ => "wrong"
          | _ => "wrong"
        s!"inside:{kind (capturedBaz machine)}:{value}:{kind (currentBaz machine)}:{array machine (currentBaz machine)}\n") ++
  (match restored with
    | none => "missing restored\n"
    | some machine =>
        s!"after:{kind (capturedBaz machine)}:{array machine (capturedBaz machine)}:{kind (currentBaz machine)}:{array machine (currentBaz machine)}\n")

end PerlLocal.MixedExamples
