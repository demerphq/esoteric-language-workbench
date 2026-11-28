import PerlLocal.Lifetime

namespace PerlLocal.LifetimeExamples
open Lifetime

def initial : State := { slot := .text "base" }

def captureMany : Nat → State → State
  | 0, state => state
  | count + 1, state => captureMany count (captureValue state)

def dropMany : Nat → Nat → State → Option State
  | 0, _, state => some state
  | count + 1, index, state => (dropValue state).bind fun state =>
      dropMany count (index + 1) (emit s!"drop={index} " state)

def localCase (aliases : Nat) (fail : Bool) : Option State := do
  let entered := enterLocal (.object 0) (emit s!"aliases={aliases} fail={if fail then 1 else 0} " initial)
  let body := emit "body " (captureMany aliases entered)
  let restored ← leaveLocal body
  let caught := emit (if fail then "caught " else "normal ") restored
  let dropped ← dropMany aliases 1 caught
  return emit "after\n" dropped

def savedCase : Option State := do
  let entered := enterLocal (.object 0) { slot := .object 1 }
  let restored ← leaveLocal (emit "saved-owner body " entered)
  return emit "after\n" (assign (.text "base") (emit "restored " restored))

def valueText : Value → String
  | .text value => value
  | .object 0 => "temp"
  | .object 1 => "saved"
  | .object _ => "other"

def render : Event → String
  | .output value => value
  | .destroy identity visible _ => s!"destroy={valueText (.object identity)}/slot={valueText visible} "

def observations : String :=
  String.join (([0, 1, 2].flatMap fun aliases => [false, true].map fun fail =>
    (localCase aliases fail).map (fun state => String.join (state.events.map render)) |>.getD "unsupported") ++
      [(savedCase.map (fun state => String.join (state.events.map render))).getD "unsupported"])

theorem alias_multiplicity_and_exception_cases_finish_without_owners :
    [0, 1, 2].all (fun aliases => [false, true].all fun fail =>
      ((localCase aliases fail).map fun state => strongCount state 0 == 0 && state.saved.isEmpty && state.escaped.isEmpty).getD false) = true := by decide

theorem saved_object_survives_entry_and_is_released_after_restoration :
    savedCase.map (fun state => state.events) = some [
      .output "saved-owner body ", .destroy 0 (.object 1) false,
      .output "restored ", .destroy 1 (.text "base") false, .output "after\n"] := by decide

/-- Plain `$weak=$slot; weaken($weak)` elaborates as value capture then
weakening. Reading the weak value creates a distinct strong owner. -/
def weakEntry : Option State := weakenValue (captureValue (enterLocal (.object 2) initial))

def weakCase (mode : Nat) : Option State := do
  let entered ← weakEntry
  let held ← if mode = 0 then some entered else copyWeak 2 entered
  let restored ← leaveLocal (emit "body " held)
  let scope := emit s!"scope weak={if restored.weak.contains 2 then "live" else "cleared"} " restored
  let dropped ← if mode = 0 then some scope else if mode = 1 then dropValue scope else weakenValue scope
  return emit s!"after weak={if dropped.weak.contains 2 then "live" else "cleared"}\n" dropped

def renderWeak : Event → String
  | .output value => value
  | .destroy _ visible weakAlive => s!"destroy/slot={valueText visible} weak={if weakAlive then "live" else "cleared"} "

def weakObservations : String := String.join ([0, 1, 2].map fun mode =>
  let name := if mode = 0 then "weak-only" else if mode = 1 then "strong-copy" else "weaken-last"
  name ++ " " ++ ((weakCase mode).map fun state => String.join (state.events.map renderWeak)).getD "unsupported")

theorem weak_capture_does_not_add_a_strong_owner :
    weakEntry.map (fun state => strongCount state 2) = some 1 ∧
    weakEntry.map (fun state => state.weak) = some [2] := by decide

theorem weak_refs_remain_visible_in_destroy_then_clear :
    [0, 1, 2].all (fun mode => ((weakCase mode).map fun state =>
      state.weak.isEmpty && state.events.contains (.destroy 2 (.text "base") true)).getD false) = true := by decide

def destructions (events : List Event) : List Nat := events.filterMap fun event => match event with
  | .destroy identity _ _ => some identity
  | _ => none

theorem each_local_fixture_destroys_the_temporary_exactly_once :
    [0, 1, 2].all (fun aliases => [false, true].all fun fail =>
      ((localCase aliases fail).map fun state => destructions state.events == [0]).getD false) = true := by decide

theorem each_weak_fixture_destroys_exactly_once :
    [0, 1, 2].all (fun mode => ((weakCase mode).map fun state => destructions state.events == [2]).getD false) = true := by decide

end PerlLocal.LifetimeExamples
