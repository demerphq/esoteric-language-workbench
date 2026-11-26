import PerlLocal.HashScopes

/-! Independent explicit elaboration of the nested lexical-hash probe.
All object/cell identities are fixture allocations, not source addresses. -/

namespace PerlLocal.HashScopeExamples
open Places AggregateViews HashScopes

def encoding : Encoding := fun place =>
  if place = .hashElement 10 "bar" then [false, false, false]
  else if place = .hashElement 10 "other" then [false, false, true]
  else if place = .hashElement 30 "a" then [false, true, false]
  else if place = .hashElement 50 "a" then [false, true, true]
  else if place = .hashElement 60 "a" then [true, false, false]
  else if place = .hashElement 10 "new" then [true, false, true]
  else [true, true, true]

def initial : State where
  scope := { view := .empty }
  heap := {
    entries := fun place =>
      if place = .hashElement 10 "bar" then .cell 0
      else if place = .hashElement 10 "other" then .cell 6
      else if place = .hashElement 30 "a" then .cell 2
      else if place = .hashElement 50 "a" then .cell 5
      else if place = .hashElement 60 "a" then .cell 8 else .absent
    cells := fun location => match location with
      | 0 => .arrayRef 20 | 1 => .hashRef 30 | 2 => .text "b" | 3 => .arrayRef 40
      | 4 => .hashRef 50 | 5 => .text "inner" | 6 => .text "original"
      | 7 => .hashRef 60 | 8 => .text "replacement" | 9 => .text "kept" | _ => .undef
    arrays := fun object =>
      if object = 20 then [.integer 1, .integer 2, .integer 3]
      else if object = 40 then [.integer 9]
      else if object = 70 then [.integer 7] else [] }

def target : Place := .hashElement 10 "bar"
def oldArray : Datum := readHash initial.heap encoding initial.scope.view 10 "bar"
def outer : State := enter encoding target 1 initial
def escaped : Entry := entry outer.heap encoding outer.scope.view target
def inner : State := enter encoding target 3 outer
def innerCell : Entry := entry inner.heap encoding inner.scope.view target

def innerEdited : State := edits encoding [
  .pushArray 20 (.integer 4),
  .writeHash 10 "other" (.text "changed"),
  .bind (.hashElement 10 "new") (.cell 9),
  .bind target .absent,
  .bind target (.cell 4)] inner

def outerEdited : State := edits encoding [
  .writeHash 30 "a" (.text "B"), .bind target .absent, .bind target (.cell 7)] (leave innerEdited)

def afterScopes : State := leave outerEdited
def later : State := edit encoding (.writeHash 10 "bar" (.arrayRef 70)) afterScopes

def captured (state : State) : Entry → Datum
  | .cell location => state.heap.cells location
  | _ => .undef

def currentBar (state : State) : Datum := readHash state.heap encoding state.scope.view 10 "bar"

def hashA (state : State) : Datum → Datum
  | .hashRef object => readHash state.heap encoding state.scope.view object "a"
  | _ => .undef

theorem nested_delete_and_reinsert_preserves_captured_cells :
    currentBar innerEdited = .hashRef 50 ∧
    captured innerEdited escaped = .hashRef 30 ∧
    captured innerEdited innerCell = .arrayRef 40 ∧
    currentBar (leave innerEdited) = .hashRef 30 := by decide

theorem leaving_nested_scopes_keeps_mutations_and_unrelated_binding :
    currentBar afterScopes = .arrayRef 20 ∧
    afterScopes.heap.arrays 20 = [.integer 1, .integer 2, .integer 3, .integer 4] ∧
    hashA afterScopes (captured afterScopes escaped) = .text "B" ∧
    readHash afterScopes.heap encoding afterScopes.scope.view 10 "other" = .text "changed" ∧
    readHash afterScopes.heap encoding afterScopes.scope.view 10 "new" = .text "kept" ∧
    Views.get afterScopes.scope.view (encoding target) = none := by decide

theorem later_assignment_uses_restored_cell :
    currentBar later = .arrayRef 70 ∧ hashA later (captured later escaped) = .text "B" := by decide

/-- Popping an old root would discard this unrelated structural insertion. -/
theorem whole_root_restore_would_lose_unrelated_insertion :
    readHash afterScopes.heap encoding initial.scope.view 10 "new" = .undef ∧
    readHash afterScopes.heap encoding afterScopes.scope.view 10 "new" = .text "kept" := by decide

def text : Datum → String
  | .text value => value
  | _ => "wrong"

def array (state : State) : Datum → String
  | .arrayRef object => arrayText (state.heap.arrays object)
  | _ => "wrong"

def observations : String :=
  "inner:" ++ text (hashA innerEdited (currentBar innerEdited)) ++ ":" ++
    text (hashA innerEdited (captured innerEdited escaped)) ++ ":" ++
    array innerEdited (captured innerEdited innerCell) ++ ":" ++ array innerEdited oldArray ++ "\n" ++
  "outer:" ++ text (hashA outerEdited (currentBar outerEdited)) ++ ":" ++
    text (hashA outerEdited (captured outerEdited escaped)) ++ ":" ++
    text (readHash outerEdited.heap encoding outerEdited.scope.view 10 "other") ++ "\n" ++
  (match currentBar afterScopes with | .arrayRef _ => "after:ARRAY:" | _ => "wrong:") ++
    array afterScopes (currentBar afterScopes) ++ ":" ++
    text (hashA afterScopes (captured afterScopes escaped)) ++ ":" ++
    text (readHash afterScopes.heap encoding afterScopes.scope.view 10 "other") ++ ":" ++
    text (readHash afterScopes.heap encoding afterScopes.scope.view 10 "new") ++ "\n" ++
  "later:" ++ array later (currentBar later) ++ ":" ++
    text (hashA later (captured later escaped)) ++ "\n"

end PerlLocal.HashScopeExamples
