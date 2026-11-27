import PerlLocal.EffectfulUnwind
import PerlLocal.TiedHash

/-! A prepared mixed cleanup stack with a concrete full-method tied-hash
backend. Callbacks inspect/mutate ACTUAL ordinary context; restoration order
changes what they see. This is not the source-to-save/install preparation bridge. -/

namespace PerlLocal.EffectfulExamples
open Places AggregateViews MixedPaths EffectfulUnwind
set_option maxRecDepth 16384

abbrev Work := EffectfulUnwind.State TiedHash.State TiedHash.Request TiedHash.Reply TiedHash.Code String

def encoding : MixedPaths.Encoding where
  entries := fun _ => [] -- only hash 10 x
  arrays := fun _ => [] -- only array 20

def machine : MixedPaths.Machine where
  core := {
    state := {
      heap := {
        entries := fun place => if place = .hashElement 10 "x" then .cell 0 else .absent
        cells := fun location => if location = 0 then .text "base" else if location = 1 then .text "arr" else .undef
        arrays := fun _ => [] }
      scope := { view := .empty } }
    next := 2 }
  baseArrays := fun object => if object = 20 then [1] else []

def outer : UnifiedScopes.State := UnifiedScopes.enterHash encoding (.hashElement 10 "x") (.text "outer") { machine }

def escaped : Entry := entry outer.machine.core.state.heap encoding.entries outer.machine.core.state.scope.view (.hashElement 10 "x")

def middle : Option UnifiedScopes.State := UnifiedScopes.enterArray encoding 20 (.fromStart 0) (.text "mid")
  { machine := outer.machine }

def backend : TiedHash.State where
  entries := fun key => if key = "x" then some (.bytes "temp") else if key = "z" then some (.bytes "new") else none
  failures := [
    TiedHash.fault (.delete "z") .after "delete-error",
    TiedHash.fault (.store "x" (.bytes "old")) .after "store-error"]

def initial : Option Work := middle.map fun arrayEntry =>
  let innerEntry := UnifiedScopes.enterHash encoding (.hashElement 10 "x") (.text "deep") { machine := arrayEntry.machine }
  let pending := innerEntry.pending.map Frame.ordinary ++ [.callback 101 (.delete "z")] ++
    arrayEntry.pending.map Frame.ordinary ++ [.callback 100 (.store "x" (.bytes "old"))] ++ outer.pending.map Frame.ordinary
  EffectfulUnwind.begin { machine := innerEntry.machine, backend } pending (.thrown "body-error")

def hashValue (context : Context TiedHash.State) : Datum :=
  readHash context.machine.core.state.heap encoding.entries context.machine.core.state.scope.view 10 "x"

def arrayValue (context : Context TiedHash.State) : Option Datum :=
  readArray encoding context.machine 20 (.fromStart 0)

def text : Datum → String
  | .text value => value | _ => "wrong"

def seen (label : String) (context : Context TiedHash.State) : String :=
  let array := match arrayValue context with | some value => text value | none => "unsupported"
  s!"seen-{label}:{text (hashValue context)}:{array} "

def writeCurrentHash (context : Context TiedHash.State) : Context TiedHash.State :=
  { context with machine := { context.machine with core := { context.machine.core with
    state := HashScopes.edit encoding.entries (.writeHash 10 "x" (.text "outer-written")) context.machine.core.state } } }

def driver : Driver TiedHash.State TiedHash.Request TiedHash.Reply TiedHash.Code String where
  start request context := TiedHash.provider.start request context.backend
  tick code context :=
    let result := TiedHash.provider.tick code context.backend
    let updated := { context with backend := result.state }
    match code with
    | .perform (.delete "z") => {
        state := writeCurrentHash updated
        events := result.events ++ [seen "delete" context]
        result := result.result }
    | .perform (.store "x" (.bytes "old")) => {
        state := updated
        events := result.events ++ [seen "store" context]
        result := result.result }
    | _ => { state := updated, events := result.events, result := result.result }

theorem current_hash_write_keeps_legacy_frames (context : Context TiedHash.State) :
    (writeCurrentHash context).machine.core.state.scope.frames = context.machine.core.state.scope.frames := by
  simp [writeCurrentHash, HashScopes.edit]
  split <;> rfl

theorem concrete_driver_is_hygienic : Hygienic driver := by
  intro code context empty
  cases code with
  | announce request => exact empty
  | fail error => exact empty
  | perform request =>
      cases request with
      | «exists» key => exact empty
      | fetch key => exact empty
      | delete key =>
          by_cases same : key = "z"
          · subst key
            simpa [driver, LegacyEmpty, current_hash_write_keeps_legacy_frames] using
              (current_hash_write_keeps_legacy_frames { context with backend := (TiedHash.provider.tick (.perform (.delete "z")) context.backend).state }).trans empty
          · simpa [driver, same, LegacyEmpty] using empty
      | store key value =>
          by_cases same : key = "x"
          · subst key
            cases value with
            | undef => simpa [driver, LegacyEmpty] using empty
            | integer number => simpa [driver, LegacyEmpty] using empty
            | reference location => simpa [driver, LegacyEmpty] using empty
            | bytes string =>
                by_cases old : string = "old" <;> simpa [driver, LegacyEmpty, old] using empty
          · simp [driver, same, LegacyEmpty]
            exact empty

def final : Option Work := initial.map (EffectfulUnwind.run 50 encoding driver)
def afterMutation : Option Work := initial.map (EffectfulUnwind.run 4 encoding driver)

def paused : Option Work := initial.map fun state =>
  (EffectfulUnwind.actions (TiedHash.pauseEveryTick 50) encoding driver { work := state }).work

def effects (state : Work) : String := String.join (state.trace.filterMap fun event => match event with
  | .effect value => some value | _ => none)

def escapedValue (state : Work) : Datum := match escaped with
  | .cell location => state.context.machine.core.state.heap.cells location
  | _ => .undef

theorem callback_error_keeps_mutations_and_older_cleanup_runs :
    final.map (fun state => state.reason) = some (.thrown "store-error") ∧
    final.map (fun state => hashValue state.context) = some (.text "base") ∧
    final.bind (fun state => arrayValue state.context) = some (.text "arr") ∧
    final.map escapedValue = some (.text "outer-written") ∧
    final.map (fun state => state.context.backend.entries "x") = some (some (.bytes "old")) ∧
    final.map (fun state => state.context.backend.entries "z") = some none := by decide

theorem callbacks_observe_chronological_ordinary_restoration :
    final.map effects = some "Dz seen-delete:outer:mid Sx=old seen-store:outer-written:arr " := by decide

theorem mutation_then_pending_throw_keeps_callback_occurrence_active :
    afterMutation.map (fun state => activeLabel state.cursor) = some [(101, .delete "z")] ∧
    afterMutation.map (fun state => state.reason) = some (.thrown "body-error") ∧
    afterMutation.map (fun state => hashValue state.context) = some (.text "outer-written") ∧
    afterMutation.map (fun state => state.context.backend.entries "z") = some none := by decide

def hasPendingDeleteThrow (state : Work) : Bool := match state.cursor with
  | .active 0 101 (.delete "z") (.fail "delete-error") _ => true
  | _ => false

theorem post_mutation_resume_code_is_the_pending_throw :
    afterMutation.map hasPendingDeleteThrow = some true := by decide

def blockedAfterCallback : Option Work := afterMutation.map fun state =>
  let shortened := { state with context := { state.context with
    machine := MixedPaths.setShape encoding state.context.machine 20 [] } }
  EffectfulUnwind.run 50 encoding driver shortened

theorem callback_failure_survives_unsupported_older_restoration :
    blockedAfterCallback.map (fun state => state.blocked) = some true ∧
    blockedAfterCallback.map (fun state => state.reason) = some (.thrown "delete-error") ∧
    blockedAfterCallback.map escapedValue = some (.text "outer-written") ∧
    blockedAfterCallback.map (fun state => dispatchLabels state.trace) = some [(101, .delete "z")] ∧
    blockedAfterCallback.map (fun state => (pendingFrames state.cursor).length) = some 3 := by decide

theorem identical_scheduling_does_not_replay_callback_effects :
    paused.map effects = final.map effects ∧
    paused.map (fun state => state.reason) = final.map (fun state => state.reason) ∧
    paused.map (fun state => dispatchLabels state.trace) = some [
      (101, .delete "z"), (100, .store "x" (.bytes "old"))] := by decide

theorem arbitrary_work_paused_after_each_tick_is_identical (state : Work) :
    (EffectfulUnwind.actions (TiedHash.pauseEveryTick 50) encoding driver { work := state }).work =
      EffectfulUnwind.run 50 encoding driver state := by
  rw [administrative_suspension_keeps_full_effectful_state]
  rfl

def repeatedRequests : Option Work := initial.map fun state =>
  let request := TiedHash.Request.store "x" (.bytes "old")
  let extra := [Frame.callback 200 request, .ordinary (.array 20 (.fromStart 0) 1), .callback 201 request]
  EffectfulUnwind.run 70 encoding driver { state with cursor := .ready (extra ++ pendingFrames state.cursor) }

theorem repeated_requests_keep_distinct_occurrences :
    repeatedRequests.map (fun state => dispatchLabels state.trace) = some [
      (200, .store "x" (.bytes "old")), (201, .store "x" (.bytes "old")),
      (101, .delete "z"), (100, .store "x" (.bytes "old"))] ∧
    repeatedRequests.map (fun state => activeLabel state.cursor) = some [] ∧
    repeatedRequests.map (fun state => completedCallbacks state.completed) = some [
      (200, .store "x" (.bytes "old")), (201, .store "x" (.bytes "old")),
      (101, .delete "z"), (100, .store "x" (.bytes "old"))] := by decide

theorem prepared_example_has_empty_legacy_stack (state : Work) (prepared : initial = some state) :
    LegacyEmpty state.context := by
  change some _ = some state at prepared
  have same := Option.some.inj prepared
  subst state
  rfl

theorem final_example_has_empty_legacy_stack (state : Work) (finished : final = some state) :
    LegacyEmpty state.context := by
  cases prepared : initial with
  | none => simp [final, prepared] at finished
  | some start =>
      simp [final, prepared] at finished
      subst state
      exact run_preserves_legacy_hygiene encoding driver concrete_driver_is_hygienic 50 start
        (prepared_example_has_empty_legacy_stack start prepared)

def outcomeText (state : Work) : String := match state.reason with
  | .thrown error => error | .normal => "normal" | .cancelled => "cancelled"

def backendText (state : Work) : String := match state.context.backend.entries "x" with
  | some (.bytes value) => value | _ => "wrong"

def observations : String := match final with
  | none => "missing initial preparation\n"
  | some state =>
      let array := match arrayValue state.context with | some value => text value | none => "unsupported"
      let presence := if (state.context.backend.entries "z").isSome then "present" else "absent"
      s!"body {effects state}end={outcomeText state} ordinary={text (hashValue state.context)} array={array} escaped={text (escapedValue state)} backend={backendText state} z={presence}\n"

end PerlLocal.EffectfulExamples
