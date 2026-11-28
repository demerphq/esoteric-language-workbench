import PerlLocal.WeakSlots

namespace PerlLocal.WeakSlotExamples
open WeakSlots

def object : Handle := { index := 0, generation := 1 }

def initial : State where
  registry := fun handle => if handle = object then true else false
  slot := .weak object
  owners := [.strong object]

def visible : Observed → String
  | .undef => "undef"
  | .text value => value
  | .object _ _ => "object"

def weakFlag : Observed → Nat
  | .object _ true => 1
  | _ => 0

def caseState (drop : Bool) : Option State := do
  let entered := enterLocal (.text "temp") (emit s!"drop={if drop then 1 else 0} " initial)
  let body := emit s!"body/visible={visible (observe entered.registry entered.slot)} " entered
  let changed ← if drop then dropOwner body else some body
  let restored ← leaveLocal (emit "end-body " changed)
  let observed := observe restored.registry restored.slot
  let reported := emit s!"restored={visible observed} weak={weakFlag observed} " restored
  let dropped ← if drop then some reported else dropOwner reported
  return emit s!"after={visible (observe dropped.registry dropped.slot)}\n" dropped

def render : Event → String
  | .output value => value
  | .destroy _ value => s!"destroy/visible={visible value} "

def observations : String := String.join ([false, true].map fun drop =>
  ((caseState drop).map fun state => String.join (state.events.map render)).getD "unsupported")

theorem saved_weak_lives_without_becoming_a_strong_owner :
    (enterLocal (.text "temp") initial).saved = [.weak object] ∧
    strongCount (enterLocal (.text "temp") initial) object = 1 := by decide

theorem referent_can_die_while_saved_without_a_frame_walk :
    (dropOwner (enterLocal (.text "temp") initial)).map (fun state => state.saved) = some [.weak object] ∧
    (dropOwner (enterLocal (.text "temp") initial)).map (fun state => state.registry object) = some false := by decide

theorem survival_restores_weak_but_death_restores_undefined_observation :
    (caseState false).map (fun state => state.events) = some [
      .output "drop=0 ", .output "body/visible=temp ", .output "end-body ",
      .output "restored=object weak=1 ", .destroy object (.object object true), .output "after=undef\n"] ∧
    (caseState true).map (fun state => state.events) = some [
      .output "drop=1 ", .output "body/visible=temp ", .destroy object (.text "temp"), .output "end-body ",
      .output "restored=undef weak=0 ", .output "after=undef\n"] := by decide

def sameTarget : Option State := do
  let entered := enterLocal (.strong object) initial
  let body ← dropOwner entered
  let inside := observe body.registry body.slot
  let restored ← leaveLocal (emit s!"inside={visible inside} weak={weakFlag inside} " body)
  let observed := observe restored.registry restored.slot
  return emit s!"after={visible observed} weak={weakFlag observed}\n" restored

def renderSame : Event → String
  | .output value => value
  | .destroy _ value => s!"destroy/visible={visible value} weak={weakFlag value} "

def sameObservations : String := ((sameTarget).map fun state => String.join (state.events.map renderSame)).getD "unsupported"

theorem same_target_is_weak_at_destruction_but_expired_afterward :
    sameObservations = "inside=object weak=0 destroy/visible=object weak=1 after=undef weak=0\n" := by decide

def manyTasks : World where
  registry := initial.registry
  frames := fun task => List.replicate task (.weak object)

theorem arbitrary_suspended_tasks_need_no_weak_frame_update (task : Nat) :
    (retireWorld object manyTasks).frames task = List.replicate task (.weak object) ∧
    ((retireWorld object manyTasks).frames task).map (observe (retireWorld object manyTasks).registry) =
      List.replicate task Observed.undef := by
  constructor
  · rfl
  · simp [retireWorld, manyTasks, List.map_replicate, observe, retire]

theorem reused_physical_index_does_not_resurrect_saved_weak :
    observe (publish (retire initial.registry object) { index := 0, generation := 2 }) (.weak object) = .undef := by decide

end PerlLocal.WeakSlotExamples
