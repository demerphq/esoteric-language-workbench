import PerlLocal.MultiTargetSingletonFinish
import PerlLocal.MultiTargetProgram
import PerlLocal.MultiTargetOverlapExamples

/-! A bounded initial-heap composition, with actual public peer pop,
localization, last-owner pop, registration and three uninterrupted default ticks.
This bounded topology is not a universal source-language compilation theorem. -/
namespace PerlLocal.MultiTargetSingletonProgram
open MultiTargetFinalization MultiTargetSingleton
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev config := MultiTargetOverlapExamples.config

inductive Input where
  | distinct | empty | equal
  deriving DecidableEq

def Input.base : Input → String
  | .distinct => "base" | .empty => "" | .equal => "same"
def Input.shared : Input → String
  | .distinct => "shared" | .empty => "" | .equal => "same"
def Input.canonical : Input → String
  | .distinct => "canonical" | .empty => "" | .equal => "same"
def Input.temporary : Input → String
  | .distinct => "temporary" | .empty => "" | .equal => "same"

def initial (input : Input) : State :=
  let raw : State := {
    cells := [some (.text input.base),some (.text input.shared),some (.strong (config.handles .first)),
      some (.text input.canonical),some (.weak (config.handles .first)),some (.weak (config.handles .first))]
    holders := .empty
    owners := OwnershipCounters.fromKeys targetKeys [.first]
    rows := fun target => match target with
      | .first => { live := true,canonical := some [3] }
      | .second => { live := false,canonical := none }
    tasks := fun who => {
      binding := if who = 0 then 4 else 5
      context := { object := { index := 99,generation := 0 },cells := [some 0,some 1,some 2] } }
    selected := 0 }
  { raw with holders := OwnershipCounters.fromKeys config.keys (roots raw) }

@[irreducible] def peerSelected (input : Input) := (MultiTargetGuest.select 1 (initial input)).getD (initial input)
@[irreducible] def peerPopped (input : Input) := (MultiTargetGuest.pop config 1 (peerSelected input)).getD (initial input)
@[irreducible] def ownerSelected (input : Input) := (MultiTargetGuest.select 0 (peerPopped input)).getD (initial input)
@[irreducible] def localized (input : Input) := (MultiTargetGuest.localize config 0 (.fromStart 0) input.temporary (ownerSelected input)).getD (initial input)
@[irreducible] def entered (input : Input) := (MultiTargetGuest.pop config 0 (localized input)).getD (initial input)
@[irreducible] def started (input : Input) := (MultiTargetCallback.start config 0 (entered input)).getD (initial input)
@[irreducible] def observed (input : Input) := (MultiTargetCallback.tick config 0 (started input)).getD (initial input)
@[irreducible] def cleared (input : Input) := (MultiTargetCallback.tick config 0 (observed input)).getD (initial input)
@[irreducible] def finished (input : Input) := (MultiTargetCallback.tick config 0 (cleared input)).getD (initial input)
@[irreducible] def restored (input : Input) := (MultiTargetGuest.leave config 0 (finished input)).getD (initial input)

def program (input : Input) : List MultiTargetProgram.Action := [
  .select 1,.pop 1,.select 0,.localize 0 (.fromStart 0) input.temporary,.pop 0,.start 0,
  .tick 0,.tick 0,.tick 0,.leave 0]

theorem every_instruction_is_an_actual_public_success (input : Input) :
    MultiTargetGuest.select 1 (initial input) = some (peerSelected input) ∧
    MultiTargetGuest.pop config 1 (peerSelected input) = some (peerPopped input) ∧
    MultiTargetGuest.select 0 (peerPopped input) = some (ownerSelected input) ∧
    MultiTargetGuest.localize config 0 (.fromStart 0) input.temporary (ownerSelected input) = some (localized input) ∧
    MultiTargetGuest.pop config 0 (localized input) = some (entered input) ∧
    MultiTargetCallback.start config 0 (entered input) = some (started input) ∧
    MultiTargetCallback.tick config 0 (started input) = some (observed input) ∧
    MultiTargetCallback.tick config 0 (observed input) = some (cleared input) ∧
    MultiTargetCallback.tick config 0 (cleared input) = some (finished input) ∧
    MultiTargetGuest.leave config 0 (finished input) = some (restored input) := by
  have actual (result : Option State) (fallback : State) (defined : result.isSome = true) :
      result = some (result.getD fallback) := by
    cases result with
    | none => cases defined
    | some after => rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [restored,finished,cleared,observed,started,entered,localized,ownerSelected,peerPopped,peerSelected]
  all_goals apply actual
  all_goals cases input <;> rfl

theorem one_initial_heap_runs_the_whole_program (input : Input) :
    MultiTargetProgram.run config (program input) (initial input) = some (restored input) := by
  obtain ⟨selectPeer,popPeer,selectOwner,localizeOwner,popOwner,startOwner,observeOwner,clearOwner,finishOwner,restoreOwner⟩ :=
    every_instruction_is_an_actual_public_success input
  simp only [program,MultiTargetProgram.run,MultiTargetProgram.execute,selectPeer,popPeer,selectOwner,localizeOwner,
    popOwner,startOwner,observeOwner,clearOwner,finishOwner,restoreOwner,Option.bind_some]

/-- Counts come from public entry/ticks, not independently admitted phases. -/
theorem actual_entry_supplies_invocation_identity_and_holder_progression (input : Input) :
    OwnershipCounters.get config.keys (localized input).holders 2 = 1 ∧
    OwnershipCounters.get targetKeys (localized input).owners .first = 1 ∧
    (entered input).cells.length = 8 ∧
    ((entered input).tasks 0).callback.map (fun cap => (cap.control.invocation,cap.control.arguments)) = some (some 7,[7]) ∧
    OwnershipCounters.get config.keys (entered input).holders 7 = 2 ∧
    OwnershipCounters.get config.keys (observed input).holders 7 = 2 ∧
    OwnershipCounters.get config.keys (cleared input).holders 7 = 1 ∧
    OwnershipCounters.get config.keys (finished input).holders 7 = 0 ∧
    CellOwners.lookup (finished input).cells 7 = none := by
  cases input <;> unfold finished cleared observed started entered localized ownerSelected peerPopped peerSelected
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_completion_has_one_event_one_return_and_no_retained_argument (input : Input) :
    (peerPopped input).events = [] ∧
    (finished input).events = [.destroy (config.handles .first) (.text input.canonical)] ∧
    (finished input).returned = [(.first,0,0)] ∧
    ((finished input).tasks 0).callback.isNone = true ∧
    ((finished input).tasks 0).argumentObserver = some 7 ∧
    observedArgumentAlive (finished input) 0 = false ∧
    weakAlive config (finished input) (config.handles .first) = false ∧
    ((restored input).tasks 0).context.cells = [some 0,some 1] ∧
    CellOwners.lookup (restored input).cells 0 = some (.text input.base) ∧
    CellOwners.lookup (restored input).cells 1 = some (.text input.shared) := by
  cases input <;> unfold restored finished cleared observed started entered localized ownerSelected peerPopped peerSelected
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end PerlLocal.MultiTargetSingletonProgram
