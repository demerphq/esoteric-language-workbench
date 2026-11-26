import PerlLocal.UnifiedScopes

namespace PerlLocal.UnifiedExamples
open Places AggregateViews MixedPaths UnifiedScopes

def encoding : MixedPaths.Encoding where
  entries := fun _ => [] -- only hash 10 x
  arrays := fun object => if object = 20 then [false] else [true] -- arrays 20 and 30

def initial : UnifiedScopes.State where
  machine := {
    core := {
      state := {
        heap := {
          entries := fun place => if place = .hashElement 10 "x" then .cell 0 else .absent
          cells := fun location => match location with
            | 0 => .text "old0" | 1 => .text "outer0" | 2 => .text "outer1"
            | 3 => .text "inner0" | _ => .undef
          arrays := fun _ => [] }
        scope := { view := .empty } }
      next := 4 }
    baseArrays := fun object => if object = 20 then [1, 2] else if object = 30 then [3] else [] }

theorem initial_unified_state_is_well_formed : UnifiedScopes.WellFormed initial := by
  constructor
  · constructor
    · constructor
      · intro place
        by_cases same : place = .hashElement 10 "x" <;> simp [initial, same, HashAllocation.EntryBound]
      · intro key; simp [initial, Views.get, HashAllocation.OverrideBound]
      · intro frame member; simp [initial] at member
      · intro root member; simp [initial] at member
    · intro object
      simp only [initial]
      repeat' split
      all_goals simp [ShapeBound]
    · intro key cells found; simp [initial, Views.get] at found
  · rfl
  · intro frame member; simp [initial] at member

def oldReferences : Option UnifiedScopes.State :=
  (captureArray encoding 20 (.fromEnd 1) (captureHash encoding 10 "x" initial)).bind
    (captureArray encoding 30 (.fromStart 0))

def outer : Option UnifiedScopes.State := oldReferences.map fun state =>
  captureHash encoding 10 "x" (enterHash encoding (.hashElement 10 "x") (.text "outer") state)

def middle : Option UnifiedScopes.State := (outer.bind
  (enterArray encoding 20 (.fromEnd 1) (.text "mid"))).bind (captureArray encoding 20 (.fromEnd 1))

def deep : Option UnifiedScopes.State := middle.map fun state =>
  captureHash encoding 10 "x" (enterHash encoding (.hashElement 10 "x") (.text "deep") state)

def inner : Option UnifiedScopes.State := (deep.bind
  (enterArray encoding 30 (.fromStart 0) (.text "inner"))).bind (captureArray encoding 30 (.fromStart 0))

def body : Option UnifiedScopes.State := inner.map fun state =>
  { writeCaptured 4 (.text "inner0+") (writeCaptured 5 (.text "outer1+")
      (writeCaptured 6 (.text "old0+") state)) with reason := .thrown "unwind" }

def caught : Option UnifiedScopes.State := body.map (unwindTo 1 encoding)

def afterScope : Option UnifiedScopes.State := caught.map fun state =>
  unwindTo 0 encoding { state with reason := .normal }

def AllWell (option : Option UnifiedScopes.State) : Prop :=
  ∀ state, option = some state → UnifiedScopes.WellFormed state

theorem mapped_states_preserve_allocation (option : Option UnifiedScopes.State)
    (transform : UnifiedScopes.State → UnifiedScopes.State) (well : AllWell option)
    (preserves : ∀ state, UnifiedScopes.WellFormed state → UnifiedScopes.WellFormed (transform state)) :
    AllWell (option.map transform) := by
  intro result found
  cases source : option with
  | none => simp [source] at found
  | some state =>
      simp [source] at found
      subst result
      exact preserves state (well state source)

theorem bound_states_preserve_allocation (option : Option UnifiedScopes.State)
    (transform : UnifiedScopes.State → Option UnifiedScopes.State) (well : AllWell option)
    (preserves : ∀ state result, UnifiedScopes.WellFormed state → transform state = some result → UnifiedScopes.WellFormed result) :
    AllWell (option.bind transform) := by
  intro result found
  cases source : option with
  | none => simp [source] at found
  | some state =>
      simp only [source, Option.bind_some] at found
      exact preserves state result (well state source) found

theorem actual_body_preserves_allocation : AllWell body := by
  have oldA : AllWell (captureArray encoding 20 (.fromEnd 1) (captureHash encoding 10 "x" initial)) :=
    fun result found => array_capture_preserves_allocation encoding 20 (.fromEnd 1) _ result
      (hash_capture_preserves_allocation encoding 10 "x" initial initial_unified_state_is_well_formed) found
  have old : AllWell oldReferences := bound_states_preserve_allocation _ _ oldA
    (fun state result well found => array_capture_preserves_allocation encoding 30 (.fromStart 0) state result well found)
  have outside : AllWell outer := mapped_states_preserve_allocation _ _ old
    (fun state well => hash_capture_preserves_allocation encoding 10 "x" _
      (hash_entry_preserves_allocation encoding (.hashElement 10 "x") (.text "outer") state well))
  have middleEntry : AllWell (outer.bind (enterArray encoding 20 (.fromEnd 1) (.text "mid"))) :=
    bound_states_preserve_allocation _ _ outside
      (fun state result well found => array_entry_preserves_allocation encoding 20 (.fromEnd 1) (.text "mid") state result well found)
  have middleBound : AllWell middle := bound_states_preserve_allocation _ _ middleEntry
    (fun state result well found => array_capture_preserves_allocation encoding 20 (.fromEnd 1) state result well found)
  have deepBound : AllWell deep := mapped_states_preserve_allocation _ _ middleBound
    (fun state well => hash_capture_preserves_allocation encoding 10 "x" _
      (hash_entry_preserves_allocation encoding (.hashElement 10 "x") (.text "deep") state well))
  have innerEntry : AllWell (deep.bind (enterArray encoding 30 (.fromStart 0) (.text "inner"))) :=
    bound_states_preserve_allocation _ _ deepBound
      (fun state result well found => array_entry_preserves_allocation encoding 30 (.fromStart 0) (.text "inner") state result well found)
  have innerBound : AllWell inner := bound_states_preserve_allocation _ _ innerEntry
    (fun state result well found => array_capture_preserves_allocation encoding 30 (.fromStart 0) state result well found)
  apply mapped_states_preserve_allocation _ _ innerBound
  intro state well
  have updated := captured_write_preserves_allocation 4 (.text "inner0+") _
    (captured_write_preserves_allocation 5 (.text "outer1+") _
      (captured_write_preserves_allocation 6 (.text "old0+") state well))
  exact ⟨updated.machine, updated.legacyEmpty, updated.pending⟩

theorem actual_catch_and_outer_exit_preserve_allocation : AllWell afterScope := by
  have atCatch : AllWell caught := mapped_states_preserve_allocation _ _ actual_body_preserves_allocation
    (fun state well => finite_unwind_preserves_allocation encoding _ state well)
  apply mapped_states_preserve_allocation _ _ atCatch
  intro state well
  exact finite_unwind_preserves_allocation encoding _ _ ⟨well.machine, well.legacyEmpty, well.pending⟩

def hashValue (state : UnifiedScopes.State) : Datum :=
  readHash state.machine.core.state.heap encoding.entries state.machine.core.state.scope.view 10 "x"

def arrayValue (state : UnifiedScopes.State) (object : ObjectId) (selector : ArrayLocal.Selector) : Option Datum :=
  readArray encoding state.machine object selector

def reference (state : UnifiedScopes.State) (index : Nat) : Datum :=
  match state.machine.core.captured[index]? with
  | none => .undef
  | some location => state.machine.core.state.heap.cells location

theorem actual_heterogeneous_frame_order :
    caught.map (fun state => state.restored) = some [
      .array 30 (.fromStart 0) 3, .hash [] (some (.cell 4)), .array 20 (.fromEnd 1) 2] ∧
    caught.map (fun state => state.pending) = some [.hash [] none] ∧
    afterScope.map (fun state => state.restored) = some [
      .array 30 (.fromStart 0) 3, .hash [] (some (.cell 4)), .array 20 (.fromEnd 1) 2, .hash [] none] := by decide

theorem catch_boundary_keeps_outer_localization :
    caught.map hashValue = some (.text "outer") ∧
    caught.bind (fun state => arrayValue state 20 (.fromEnd 1)) = some (.text "outer1+") ∧
    caught.bind (fun state => arrayValue state 30 (.fromStart 0)) = some (.text "inner0+") ∧
    caught.map (fun state => state.reason) = some (.thrown "unwind") := by decide

theorem final_exit_restores_original_and_keeps_escaped_cells :
    afterScope.map hashValue = some (.text "old0+") ∧
    afterScope.map (fun state => [reference state 1, reference state 2, reference state 0, reference state 3]) =
      some [.text "deep", .text "mid", .text "inner", .text "outer"] ∧
    afterScope.map (fun state => state.machine.core.state.scope.frames.length) = some 0 := by decide

def blockedBody : Option UnifiedScopes.State := body.map fun state =>
  { state with machine := MixedPaths.setShape encoding state.machine 20 [] }

def blocked : Option UnifiedScopes.State := blockedBody.map (unwind 20 encoding)

theorem blocked_frame_preserves_completed_prefix_and_older_pending :
    blocked.map (fun state => state.restored) = some [.array 30 (.fromStart 0) 3, .hash [] (some (.cell 4))] ∧
    blocked.map (fun state => state.pending) = some [.array 20 (.fromEnd 1) 2, .hash [] none] ∧
    blocked.map (fun state => state.blocked) = some true ∧
    blocked.map hashValue = some (.text "outer") ∧
    blocked.bind (fun state => arrayValue state 30 (.fromStart 0)) = some (.text "inner0+") := by decide

def scheduled : Option UnifiedScopes.State := body.map fun state =>
  (actions ([Callbacks.Action.tick, .pause, .tick, .resume,
    .tick, .pause, .resume, .tick, .pause, .tick, .resume, .tick]) encoding { work := state }).work

theorem pauses_between_kinds_preserve_actual_cleanup_history :
    scheduled.map (fun state => state.restored) = afterScope.map (fun state => state.restored) ∧
    scheduled.map hashValue = some (.text "old0+") ∧
    scheduled.map (fun state => state.reason) = some (.thrown "unwind") := by decide

def text : Datum → String
  | .text value => value | _ => "wrong"

def arrayText (state : UnifiedScopes.State) (object : ObjectId) (selector : ArrayLocal.Selector) : String :=
  match arrayValue state object selector with | some value => text value | none => "unsupported"

def values (state : UnifiedScopes.State) : String :=
  String.intercalate "|" [text (hashValue state), arrayText state 20 (.fromEnd 1), arrayText state 30 (.fromStart 0)]

def observations : String :=
  (match body with | none => "missing body\n" | some state => s!"body:{values state}\n") ++
  (match caught with
    | none => "missing caught\n"
    | some state =>
        let error := match state.reason with | .thrown message => message | _ => "wrong"
        s!"caught:{error}|{values state}\n") ++
  (match afterScope with
    | none => "missing after\n"
    | some state => s!"after:{values state}|{text (reference state 1)}|{text (reference state 2)}|{text (reference state 0)}|{text (reference state 3)}\n")

end PerlLocal.UnifiedExamples
