import PerlLocal.Reentrant
import PerlLocal.EffectfulExamples

namespace PerlLocal.ReentrantExamples
open Places AggregateViews MixedPaths Reentrant
set_option maxRecDepth 16384

inductive Code where
  | perform (request : String)
  | fail (error : String)

abbrev Callback := Reentrant.Work String Unit Code String
abbrev Work := EffectfulUnwind.State Bool String Unit Callback String

def encoding := EffectfulExamples.encoding
def machine := EffectfulExamples.machine

def hashText (context : EffectfulUnwind.Context Bool) : String :=
  EffectfulExamples.text (readHash context.machine.core.state.heap encoding.entries context.machine.core.state.scope.view 10 "x")
def arrayText (context : EffectfulUnwind.Context Bool) : String :=
  match readArray encoding context.machine 20 (.fromStart 0) with
  | some datum => EffectfulExamples.text datum
  | none => "unsupported"

def mutateAndCapture (context : EffectfulUnwind.Context Bool) : EffectfulUnwind.Context Bool :=
  let captured := UnifiedScopes.captureHash encoding 10 "x" { machine := context.machine }
  let written := HashScopes.edit encoding.entries (.writeHash 10 "x" (.text "nested-written")) captured.machine.core.state
  { context with machine := { captured.machine with core := { captured.machine.core with state := written } } }

def primitive : Reentrant.Driver Bool String Unit Code String where
  start request _ := .perform request
  tick code context := match code with
    | .fail error => { state := context, events := [], result := .raised error }
    | .perform request =>
        if request = "mutate" then
          let updated := mutateAndCapture context
          { state := updated, events := [s!"inner={hashText updated}:{arrayText updated} "], result := .more (.fail "inner-error") }
        else { state := context, events := [s!"{request}={hashText context}:{arrayText context} "], result := .returned () }

def elaborate : Elaborator Bool String Unit String := fun request context =>
  if request = "restore-x" then
    .localHash (.hashElement 10 "x") (.text "callback")
      (.call "inner" (fun outcome => match outcome with
        | .returned _ => .finish (.raised "wrong inner success")
        | .raised "inner-error" => .primitive "caught" (fun _ => .finish
            (if context.backend then .raised "outer-error" else .returned ()))
        | .raised _ => .finish (.raised "wrong inner failure")))
  else if request = "inner" then
    .localHash (.hashElement 10 "x") (.text "nested")
      (.localArray 20 (.fromStart 0) (.text "nested-array")
        (.primitive "mutate" Program.finish))
  else .primitive "older" Program.finish

def driver := Reentrant.driver encoding primitive elaborate

def initial (rethrow : Bool) : Work :=
  let outer := UnifiedScopes.enterHash encoding (.hashElement 10 "x") (.text "outer") { machine }
  EffectfulUnwind.begin { machine := outer.machine, backend := rethrow }
    ([.callback 7 "restore-x", .callback 7 "restore-older"] ++ outer.pending.map EffectfulUnwind.Frame.ordinary) .normal

def final (rethrow : Bool) : Work := EffectfulUnwind.run 70 encoding driver (initial rethrow)

def effects (state : Work) : String := String.join (state.trace.filterMap fun event => match event with
  | .effect value => some value | _ => none)

def escaped (state : Work) : String := match state.context.machine.core.captured with
  | cell :: _ => EffectfulExamples.text (state.context.machine.core.state.heap.cells cell)
  | [] => "missing"

def observation (rethrow : Bool) : String :=
  let state := final rethrow
  let error := match state.reason with | .normal => "ok" | .thrown error => error | .cancelled => "cancelled"
  effects state ++ s!"end={error} escaped={escaped state} final={hashText state.context}:{arrayText state.context}\n"

def observations := observation false ++ observation true

theorem nested_return_and_throw_match_observed_restoration :
    observations = "inner=nested-written:nested-array caught=callback:arr older=outer:arr end=ok escaped=nested-written final=base:arr\ninner=nested-written:nested-array caught=callback:arr older=outer:arr end=outer-error escaped=nested-written final=base:arr\n" := by decide

def afterMutation (rethrow : Bool) : Work := EffectfulUnwind.run 7 encoding driver (initial rethrow)

def pendingThrow (state : Work) : Bool := match state.cursor with
  | .active _ _ _ callback _ => match callback.cursor with
      | .primitive (.fail "inner-error") _ => true
      | _ => false
  | _ => false

theorem mutation_prefix_retains_nested_throw_and_all_older_work :
    pendingThrow (afterMutation true) = true ∧
    hashText (afterMutation true).context = "nested-written" ∧
    arrayText (afterMutation true).context = "nested-array" ∧
    effects (afterMutation true) = "inner=nested-written:nested-array " ∧
    (EffectfulUnwind.completedFrames (afterMutation true).completed) = [] := by decide

theorem paused_nested_throw_resumes_without_replay (rethrow : Bool) :
    (EffectfulUnwind.actions (TiedHash.pauseEveryTick 70) encoding driver { work := initial rethrow }).work = final rethrow := by
  rw [EffectfulUnwind.administrative_suspension_keeps_full_effectful_state]
  rfl

theorem older_outer_cleanup_waits_for_nested_catch_and_unwind :
    (final true).context.machine.core.captured = [4] ∧
    escaped (final true) = "nested-written" ∧
    hashText (final true).context = "base" ∧
    (match (final true).cursor with | .ready [] => true | _ => false) = true ∧
    EffectfulUnwind.completedCallbacks (final true).completed = [(7, "restore-x"), (7, "restore-older")] := by decide

def stalled : Work :=
  let state := afterMutation true
  let shortened := { state with context := { state.context with
    machine := MixedPaths.setShape encoding state.context.machine 20 [] } }
  EffectfulUnwind.run 70 encoding driver shortened

def innerBlocked (state : Work) : Bool := match state.cursor with
  | .active _ _ _ callback _ => callback.blocked
  | _ => false

theorem unsupported_inner_restoration_retains_outer_occurrence :
    innerBlocked stalled = true ∧ stalled.blocked = false ∧
    effects stalled = "inner=nested-written:nested-array " ∧
    escaped stalled = "nested-written" ∧
    EffectfulUnwind.completedFrames stalled.completed = [] ∧
    EffectfulUnwind.activeLabel stalled.cursor = [(7, "restore-x")] := by decide

end PerlLocal.ReentrantExamples
