import PerlLocal.HashPaths

namespace PerlLocal.PathExamples
open Places AggregateViews HashPaths

def encoding : Encoding := fun place =>
  if place = .hashElement 40 "branch" then [false, false, false]
  else if place = .hashElement 50 "leaf" then [false, false, true]
  else if place = .hashElement 10 "bar" then [false, true, false]
  else if place = .hashElement 30 "a" then [false, true, true]
  else if place = .hashElement 60 "leaf" then [true, false, false]
  else if place = .hashElement 70 "bar" then [true, false, true]
  else [true, true, true]

def initial : HashAllocation.Machine where
  state := {
    heap := {
      entries := fun place =>
        if place = .hashElement 10 "bar" then .cell 0
        else if place = .hashElement 30 "a" then .cell 1
        else if place = .hashElement 40 "branch" then .cell 2
        else if place = .hashElement 50 "leaf" then .cell 3
        else if place = .hashElement 60 "leaf" then .cell 4
        else if place = .hashElement 70 "bar" then .cell 5 else .absent
      cells := fun location => match location with
        | 0 => .arrayRef 20 | 1 => .text "b" | 2 => .hashRef 50 | 3 => .hashRef 10
        | 4 => .hashRef 70 | 5 => .arrayRef 80 | _ => .undef
      arrays := fun object =>
        if object = 20 then [.integer 1, .integer 2, .integer 3]
        else if object = 80 then [.integer 9] else [] }
    scope := { view := .empty } }
  next := 6

theorem initial_path_heap_is_well_formed : HashAllocation.WellFormed initial := by
  constructor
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

def capturedContainer : Option ObjectId := HashPaths.resolve initial.state.heap encoding initial.state.scope.view
  40 ["branch", "leaf"]

def entered : Option HashAllocation.Machine := HashPaths.localize encoding 40 ["branch", "leaf"] "bar"
  (.hashRef 30) initial

def body : Option HashAllocation.Machine := entered.map
  (HashAllocation.assign encoding 40 "branch" (.hashRef 60))

def restored : Option HashAllocation.Machine := body.map HashAllocation.leave

def capturedBar (machine : HashAllocation.Machine) : Datum :=
  match capturedContainer with
  | none => .undef
  | some object => readHash machine.state.heap encoding machine.state.scope.view object "bar"

def currentBar (machine : HashAllocation.Machine) : Datum :=
  match HashPaths.resolve machine.state.heap encoding machine.state.scope.view 40 ["branch", "leaf"] with
  | none => .undef
  | some object => readHash machine.state.heap encoding machine.state.scope.view object "bar"

theorem deep_localization_resolves_original_container :
    capturedContainer = some 10 ∧ entered.isSome = true := by decide

theorem parent_rebinding_does_not_retarget_real_path_scope :
    body.map capturedBar = some (.hashRef 30) ∧ body.map currentBar = some (.arrayRef 80) ∧
    restored.map capturedBar = some (.arrayRef 20) ∧ restored.map currentBar = some (.arrayRef 80) := by decide

def array (machine : HashAllocation.Machine) : Datum → String
  | .arrayRef object => arrayText (machine.state.heap.arrays object)
  | _ => "wrong"

def kind : Datum → String
  | .arrayRef _ => "ARRAY"
  | .hashRef _ => "HASH"
  | _ => "wrong"

def observations : String :=
  (match body with
    | none => "missing body\n"
    | some machine =>
        let value := match capturedBar machine with
          | .hashRef object => match readHash machine.state.heap encoding machine.state.scope.view object "a" with
              | .text value => value | _ => "wrong"
          | _ => "wrong"
        s!"inside:{kind (capturedBar machine)}:{value}:{kind (currentBar machine)}:{array machine (currentBar machine)}\n") ++
  (match restored with
    | none => "missing restored\n"
    | some machine =>
        s!"after:{kind (capturedBar machine)}:{array machine (capturedBar machine)}:{kind (currentBar machine)}:{array machine (currentBar machine)}\n")

end PerlLocal.PathExamples
