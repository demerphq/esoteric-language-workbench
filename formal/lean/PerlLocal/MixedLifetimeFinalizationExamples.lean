import PerlLocal.MixedLifetimeFinalizationLaws
import PerlLocal.MixedLifetimeWeakExamples

namespace PerlLocal.MixedLifetimeFinalizationExamples
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def initial : Runtime 1 := { memory := MixedLifetimeWeakExamples.frameState }
def entered : Runtime 1 := (leaveArray config initial).getD initial
def observed : Runtime 1 := (observeArgument entered).getD initial

def duringNone : Runtime 1 := (clearArguments config 1 observed).getD initial
def afterNone : Runtime 1 := (returnFromCallback config duringNone).getD initial

def valueRescued : Runtime 1 := (rescueValue config observed).getD initial
def duringValue : Runtime 1 := (clearArguments config 1 valueRescued).getD initial
def afterValue : Runtime 1 := (returnFromCallback config duringValue).getD initial
def secondValue : Runtime 1 := (dropRescuedValue config afterValue).getD initial
def finalValue : Runtime 1 := (returnFromCallback config secondValue).getD initial

def mutated : Runtime 1 := (writeReferentText config 2 "changed" observed).getD initial
def localized : Runtime 1 := (localArgument config "local" mutated).getD initial
def localizedCleared : Runtime 1 := (clearArguments config 1 localized).getD initial
def unlocalized : Runtime 1 := (leaveArgument config localizedCleared).getD initial
def cellRescued : Runtime 1 := (rescueCell config unlocalized).getD initial
def duringCell : Runtime 1 := (clearArguments config 1 cellRescued).getD initial
def afterCell : Runtime 1 := (returnFromCallback config duringCell).getD initial
def secondCell : Runtime 1 := (dropRescuedCell config afterCell).getD initial
def finalCell : Runtime 1 := (returnFromCallback config secondCell).getD initial

theorem callback_entry_comes_from_the_actual_final_array_pop :
    leaveArray config initial = some entered ∧ entered.active.isSome = true ∧
    (entered.memory.tasks 0).pending = [] ∧ (entered.memory.tasks 0).view = some [2,3,4] ∧
    entered.invocation = some 6 ∧ entered.arguments = [6] ∧
    CellOwners.lookup entered.memory.cells 6 = some (.strong config.target) ∧
    OwnershipCounters.get config.keys entered.memory.holders 6 = 2 ∧
    MixedLifetime.owners config entered.memory = 1 ∧
    entered.memory.registry config.target = true ∧
    readArray entered.memory 0 2 = some "old" ∧
    entered.dispatched = [0] ∧ entered.nextTicket = 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem clearing_arguments_keeps_the_actual_invocation_scalar :
    observeArgument entered = some observed ∧ clearArguments config 1 observed = some duringNone ∧
    duringNone.arguments = [] ∧ duringNone.invocation = some 6 ∧
    weakArgumentAlive duringNone = true ∧ duringNone.memory.registry config.target = true ∧
    OwnershipCounters.get config.keys duringNone.memory.holders 6 = 1 ∧
    OwnershipCounters.get TargetLifetime.encoding duringNone.memory.objects () = 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem no_rescue_retires_scalar_and_object_after_return :
    returnFromCallback config duringNone = some afterNone ∧
    weakArgumentAlive afterNone = false ∧ afterNone.memory.registry config.target = false ∧
    afterNone.active.isSome = false ∧ afterNone.dispatched = [0] ∧
    (afterNone.memory.tasks 0).view = none ∧ afterNone.memory.canonical = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem value_rescue_expires_only_the_argument_scalar :
    rescueValue config observed = some valueRescued ∧ clearArguments config 1 valueRescued = some duringValue ∧
    returnFromCallback config duringValue = some afterValue ∧
    weakArgumentAlive afterValue = false ∧ afterValue.memory.registry config.target = true ∧
    (afterValue.memory.tasks 0).copies = [.strong config.target] ∧
    MixedLifetime.owners config afterValue.memory = 1 ∧ afterValue.active.isSome = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem readonly_is_scalar_identity_and_local_rebinding_is_distinct :
    writeArgument config 0 .undef observed = none ∧ weakenArgument config observed = none ∧
    localArgument config "local" mutated = some localized ∧ readArgument localized 0 = some (.text "local") ∧
    clearArguments config 1 localized = some localizedCleared ∧ localizedCleared.arguments = [] ∧
    leaveArgument config localizedCleared = some unlocalized ∧ readArgument unlocalized 0 = some (.strong config.target) ∧
    writeReferentText config 2 "changed" observed = some mutated ∧
    readArray mutated.memory 0 2 = some "changed" ∧
    writable mutated 6 = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cell_rescue_retains_the_one_actual_readonly_scalar :
    rescueCell config unlocalized = some cellRescued ∧ clearArguments config 1 cellRescued = some duringCell ∧
    returnFromCallback config duringCell = some afterCell ∧
    weakArgumentAlive afterCell = true ∧ afterCell.memory.registry config.target = true ∧
    CellOwners.lookup afterCell.memory.cells 6 = some (.strong config.target) ∧
    OwnershipCounters.get config.keys afterCell.memory.holders 6 = 1 ∧
    MixedLifetime.owners config afterCell.memory = 1 ∧
    MixedLifetimeFinalization.writeCaptured config 0 .undef afterCell = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem dropping_rescues_reenters_the_same_dispatcher_with_a_new_ticket :
    dropRescuedValue config afterValue = some secondValue ∧ secondValue.dispatched = [0,1] ∧
    returnFromCallback config secondValue = some finalValue ∧
    weakArgumentAlive finalValue = false ∧ finalValue.memory.registry config.target = false ∧
    dropRescuedCell config afterCell = some secondCell ∧ secondCell.dispatched = [0,1] ∧
    returnFromCallback config secondCell = some finalCell ∧
    weakArgumentAlive finalCell = false ∧ finalCell.memory.registry config.target = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The atomic no-rescue projection has the same guest observations and old
cell contents, while fresh invocation allocation leaves an extra tombstone. -/
theorem no_rescue_refines_the_existing_atomic_execution :
    afterNone.memory.events = MixedLifetimeWeakExamples.finalState.events ∧
    afterNone.memory.registry = MixedLifetimeWeakExamples.finalState.registry ∧
    afterNone.memory.canonical = MixedLifetimeWeakExamples.finalState.canonical ∧
    (afterNone.memory.tasks 0).binding = (MixedLifetimeWeakExamples.finalState.tasks 0).binding ∧
    (afterNone.memory.tasks 0).view = (MixedLifetimeWeakExamples.finalState.tasks 0).view ∧
    (afterNone.memory.tasks 0).pending = (MixedLifetimeWeakExamples.finalState.tasks 0).pending ∧
    afterNone.memory.cells = MixedLifetimeWeakExamples.finalState.cells ++ [none] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Checkpoint where
  | entered | observed | duringNone | afterNone | valueRescued | duringValue | afterValue
  | secondValue | finalValue | localized | localizedCleared | unlocalized | mutated | cellRescued | duringCell
  | afterCell | secondCell | finalCell

def atCheckpoint : Checkpoint → Runtime 1
  | .entered => entered | .observed => observed | .duringNone => duringNone | .afterNone => afterNone
  | .valueRescued => valueRescued | .duringValue => duringValue | .afterValue => afterValue
  | .secondValue => secondValue | .finalValue => finalValue | .localized => localized
  | .localizedCleared => localizedCleared | .unlocalized => unlocalized | .mutated => mutated | .cellRescued => cellRescued
  | .duringCell => duringCell | .afterCell => afterCell | .secondCell => secondCell | .finalCell => finalCell

theorem every_executed_callback_boundary_has_exact_ownership (checkpoint : Checkpoint) :
    Ownership config (atCheckpoint checkpoint) := by
  have certificate : (atCheckpoint checkpoint).memory.holders =
      OwnershipCounters.fromKeys config.keys (MixedLifetimeFinalization.roots (atCheckpoint checkpoint)) := by
    cases checkpoint <;> rfl
  have counts : ∀ cell, OwnershipCounters.get config.keys (atCheckpoint checkpoint).memory.holders cell =
      OwnershipCounters.occurrences cell (MixedLifetimeFinalization.roots (atCheckpoint checkpoint)) := by
    intro cell
    rw [certificate, OwnershipCounters.initialized_table_is_exact]
  refine ⟨counts, ?_, ?_, ?_, ?_⟩
  · intro cell
    rw [counts]
    cases checkpoint <;>
      (rcases cell with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | cell)))))))) <;> rfl)
  · cases checkpoint <;> rfl
  · cases checkpoint <;> rfl
  · cases checkpoint <;> rfl

private def bit (value : Bool) : String := if value then "1" else "0"
private def pair (runtime : Runtime 1) : String :=
  bit (weakArgumentAlive runtime) ++ "/" ++ bit (observerAlive runtime.memory)
private def calls (runtime : Runtime 1) : String := toString runtime.dispatched.length
private def readonlyAssignment : Bool := (writeArgument config 0 .undef observed).isNone
private def readonlyWeakening : Bool := (weakenArgument config observed).isNone
private def localText : String :=
  match readArgument localized 0 with | some (.text text) => text | _ => "unsupported"
private def mutatedText : String := (readArray mutated.memory 0 2).getD "unsupported"

def observations152 : String :=
  "none D" ++ calls duringNone ++ " during=" ++ pair duringNone ++ " after=" ++ pair afterNone ++
    " released=" ++ pair afterNone ++ "/" ++ calls afterNone ++ "\n" ++
  "value D" ++ calls duringValue ++ " during=" ++ pair duringValue ++ " after=" ++ pair afterValue ++
    " D" ++ calls finalValue ++ " released=" ++ pair finalValue ++ "/" ++ calls finalValue ++ "\n" ++
  "cell D" ++ calls duringCell ++ " local=" ++ localText ++ " readonly=" ++ bit readonlyAssignment ++ "/" ++ bit readonlyWeakening ++
    "/" ++ mutatedText ++ " during=" ++ pair duringCell ++ " after=" ++ pair afterCell ++
    " escaped-readonly=" ++ bit (MixedLifetimeFinalization.writeCaptured config 0 .undef afterCell).isNone ++
    " D" ++ calls finalCell ++ " released=" ++ pair finalCell ++ "/" ++ calls finalCell ++ "\n"

theorem actual_callback_ownership_matches_probe152 : observations152 =
    "none D1 during=1/1 after=0/0 released=0/0/1\nvalue D1 during=1/1 after=0/1 D2 released=0/0/2\ncell D1 local=local readonly=1/1/changed during=1/1 after=1/1 escaped-readonly=1 D2 released=0/0/2\n" := by rfl

end PerlLocal.MixedLifetimeFinalizationExamples
