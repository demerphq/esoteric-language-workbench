import PerlLocal.StructuralArrayLifetime
import PerlLocal.StructuralArrayLifetimeLaws
import PerlLocal.MixedLifetimeExamples

namespace PerlLocal.StructuralArrayLifetimeExamples
open StructuralArrayLifetime
open MixedLifetimeFinalizationLaws
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def config : StructuralArrayLifetime.Config := {
  outer := { index := 71,generation := 1 }
  child := { MixedLifetimeExamples.config with observedIndex := 0 } }

def initial : State := bootstrap config [some (.weak config.child.target),some (.text "a"),
  some (.strong config.child.target),some (.text "c"),some (.text "saved")] [4] [some 1,some 2,some 3]
def entered := (enter config (.fromStart 1) "temp" initial).getD initial
def shiftedStage := (shift config entered).getD initial
def shifted := (finish config shiftedStage).getD initial
def restoredStage := (leave config shifted).getD initial
def restored := (finish config restoredStage).getD initial
def poppedStage := (pop config restored).getD initial
def popped := (finish config poppedStage).getD initial

def childEntered : Execution := (StructuralArrayLifetime.step config (.ready poppedStage)).getD (.ready initial)
def callbackSnapshot : State :=
  match childEntered with
  | .ready state => state
  | .callback context cursor => { context,runtime := cursor.runtime }

theorem actual_shift_and_exit_restore_against_the_current_sequence :
    enter config (.fromStart 1) "temp" initial = some entered ∧
    shift config entered = some shiftedStage ∧ finish config shiftedStage = some shifted ∧
    leave config shifted = some restoredStage ∧ finish config restoredStage = some restored ∧
    entered.context.cells = [some 1,some 5,some 3] ∧
    shifted.context.cells = [some 5,some 3] ∧ restored.context.cells = [some 5,some 2] ∧
    restoredStage.context.releases = [3] ∧
    restored.runtime.memory.events = [] ∧ restored.runtime.memory.registry config.child.target = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_pop_dispatches_the_saved_child_and_preserves_the_moved_temporary :
    pop config restored = some poppedStage ∧ poppedStage.context.cells = [some 5] ∧
    poppedStage.context.releases = [2] ∧ StructuralArrayLifetime.step config (.ready poppedStage) = some childEntered ∧
    callbackSnapshot.context.cells = [some 5] ∧ callbackSnapshot.context.releases = [] ∧
    callbackSnapshot.runtime.active.isSome = true ∧
    callbackSnapshot.runtime.memory.events = [.destroy config.child.target (.text "saved")] ∧
    finish config poppedStage = some popped ∧ popped.context.cells = [some 5] ∧
    CellOwners.lookup popped.runtime.memory.cells 5 = some (.text "temp") ∧
    popped.runtime.memory.registry config.child.target = false ∧
    popped.runtime.memory.canonical = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def spliceInitial : State := bootstrap config [some (.weak config.child.target),some (.strong config.child.target),
  some (.text "tail"),some (.text "removed")] [3] [some 1,some 2]
def aliased := aliasOuter spliceInitial
def spliceStage := (splicePrefix config 1 aliased).getD spliceInitial
def spliced := (finish config spliceStage).getD spliceInitial

theorem an_outer_container_alias_adds_no_child_owner_or_positional_inventory :
    aliased.context.aliases = 2 ∧ aliased.context.roots = spliceInitial.context.roots ∧
    aliased.runtime = spliceInitial.runtime ∧ splicePrefix config 1 aliased = some spliceStage ∧
    finish config spliceStage = some spliced ∧ spliced.context.cells = [some 2] ∧
    spliced.runtime.memory.events = [.destroy config.child.target (.text "removed")] ∧
    spliced.runtime.memory.registry config.child.target = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def textInitial : State := bootstrap config [some (.weak config.child.target),some (.text "a"),some (.text "b"),some (.text "c")]
  [] [some 1,some 2,some 3]
def textEntered := (enter config (.fromStart 1) "temp" textInitial).getD textInitial
def pushed := (push config "d" textEntered).getD textInitial
def pushRestored := ((leave config pushed).bind (finish config)).getD textInitial
def extensionEntered := (enter config (.fromStart 2) "temp" textInitial).getD textInitial
def cleared := ((clear config extensionEntered).bind (finish config)).getD textInitial
def extended := ((leave config cleared).bind (finish config)).getD textInitial

theorem push_survives_local_exit_and_positive_restoration_recreates_actual_holes :
    push config "d" textEntered = some pushed ∧
    (leave config pushed).bind (finish config) = some pushRestored ∧
    pushRestored.context.cells = [some 1,some 2,some 3,some 5] ∧
    (clear config extensionEntered).bind (finish config) = some cleared ∧ cleared.context.cells = [] ∧
    (leave config cleared).bind (finish config) = some extended ∧
    extended.context.cells = [none,none,some 3] ∧
    CellOwners.lookup extended.runtime.memory.cells 3 = some (.text "c") := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem whole_clear_releases_reverse_positions_but_prefix_splice_releases_forward :
    ((clear config textInitial).getD textInitial).context.releases = [3,2,1] ∧
    ((splicePrefix config 3 textInitial).getD textInitial).context.releases = [1,2,3] := ⟨rfl,rfl⟩

def aliasInitial : State := bootstrap config [some (.weak config.child.target),some (.strong config.child.target),some (.text "saved")]
  [2] [some 1]
def captured := (capture config 0 aliasInitial).getD aliasInitial
def capturedPop := ((pop config captured).bind (finish config)).getD aliasInitial
def captureReleased := ((dropCapture config capturedPop).bind (drive config 10)).bind Execution.quiescent |>.getD aliasInitial
def duplicateInitial : State := bootstrap config [some (.weak config.child.target),some (.strong config.child.target),some (.text "saved")]
  [2] [some 1,some 1]
def oneDuplicate := ((pop config duplicateInitial).bind (finish config)).getD duplicateInitial
def noDuplicate := ((pop config oneDuplicate).bind (finish config)).getD duplicateInitial

theorem actual_scalar_alias_and_duplicate_positions_retain_one_payload_owner :
    capture config 0 aliasInitial = some captured ∧
    (pop config captured).bind (finish config) = some capturedPop ∧
    capturedPop.context.cells = [] ∧ capturedPop.runtime.memory.events = [] ∧
    capturedPop.runtime.memory.registry config.child.target = true ∧
    ((dropCapture config capturedPop).bind (drive config 10)).bind Execution.quiescent = some captureReleased ∧
    captureReleased.runtime.memory.events = [.destroy config.child.target (.text "saved")] ∧
    OwnershipCounters.get TargetLifetime.encoding duplicateInitial.runtime.memory.objects () = 1 ∧
    (pop config duplicateInitial).bind (finish config) = some oneDuplicate ∧
    oneDuplicate.runtime.memory.events = [] ∧
    (pop config oneDuplicate).bind (finish config) = some noDuplicate ∧
    noDuplicate.runtime.memory.events = [.destroy config.child.target (.text "saved")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Checkpoint where
  | initial | entered | shiftedStage | shifted | restoredStage | restored | poppedStage | callback | popped
  | aliased | spliceStage | spliced | textEntered | pushed | pushRestored | cleared | extended
  | captured | capturedPop | captureReleased | duplicate | oneDuplicate | noDuplicate

def atCheckpoint : Checkpoint → State
  | .initial => initial | .entered => entered | .shiftedStage => shiftedStage | .shifted => shifted
  | .restoredStage => restoredStage | .restored => restored | .poppedStage => poppedStage
  | .callback => callbackSnapshot | .popped => popped | .aliased => aliased | .spliceStage => spliceStage
  | .spliced => spliced | .textEntered => textEntered | .pushed => pushed | .pushRestored => pushRestored
  | .cleared => cleared | .extended => extended | .captured => captured | .capturedPop => capturedPop
  | .captureReleased => captureReleased | .duplicate => duplicateInitial | .oneDuplicate => oneDuplicate | .noDuplicate => noDuplicate

theorem every_actual_structural_boundary_has_exact_shared_heap_ownership (checkpoint : Checkpoint) :
    FramedOwnership config.child (atCheckpoint checkpoint).context.roots (atCheckpoint checkpoint).runtime := by
  have certificate : (atCheckpoint checkpoint).runtime.memory.holders = OwnershipCounters.fromKeys config.child.keys
      ((atCheckpoint checkpoint).context.roots ++ MixedLifetimeFinalization.roots (atCheckpoint checkpoint).runtime) := by
    cases checkpoint <;> rfl
  have counts : ∀ cell, OwnershipCounters.get config.child.keys (atCheckpoint checkpoint).runtime.memory.holders cell =
      OwnershipCounters.occurrences cell ((atCheckpoint checkpoint).context.roots ++ MixedLifetimeFinalization.roots (atCheckpoint checkpoint).runtime) := by
    intro cell
    rw [certificate,OwnershipCounters.initialized_table_is_exact]
  refine ⟨counts,?_,?_,?_,?_⟩
  · intro cell
    rw [counts]
    cases checkpoint <;>
      (rcases cell with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | cell))))))) <;> rfl)
  · cases checkpoint <;> rfl
  · cases checkpoint <;> rfl
  · cases checkpoint <;> rfl

theorem every_executed_structural_boundary_has_admitted_child_and_outer_roles (checkpoint : Checkpoint) :
    MixedLifetimeCallbackDomain.Domain config.child (atCheckpoint checkpoint).runtime ∧
      StructuralArrayLifetimeLaws.AdmittedLayout config (atCheckpoint checkpoint) := by
  cases checkpoint <;> exact ⟨⟨by decide,by decide,by decide,by decide⟩,⟨by decide,by decide,by decide,by decide,by decide⟩⟩

private def events (state : State) : String := String.join (state.runtime.memory.events.map fun event =>
  match event with | .destroy _ (.text text) => "D(" ++ text ++ ") " | _ => "unsupported ")
private def weak (state : State) : String :=
  match WeakSlots.observe state.runtime.memory.registry ((MixedLifetime.readParent state.runtime.memory 0).getD .undef) with
  | .undef => "gone" | _ => "live"
private def cellText (state : State) (cell : Option Nat) : String :=
  match cell.bind (CellOwners.lookup state.runtime.memory.cells) with
  | some (.text text) => text
  | some (.strong target) => if target = config.child.target then
      (MixedLifetime.readArray state.runtime.memory 0 config.child.observedIndex).getD "unsupported" else "unsupported"
  | _ => ""
private def values (state : State) : String := String.intercalate "," (state.context.cells.map (cellText state))

def observations151 : String :=
  events spliced ++ "splice=" ++ weak spliced ++ "/" ++ toString spliced.context.cells.length ++ "\n" ++
  "push=" ++ values pushRestored ++ "\n" ++
  "shift=" ++ values restored ++ " " ++ events popped ++ "saved=" ++ weak popped ++ "/" ++ values popped ++ "\n" ++
  "extend=" ++ toString extended.context.cells.length ++ "/" ++
    String.intercalate "," (extended.context.cells.map fun cell => if cell.isSome then "present" else "hole") ++
    "/" ++ cellText extended (extended.context.cells[2]?.join) ++ "\n"

theorem structural_ownership_matches_the_elaborated_probe151 : observations151 =
    "D(removed) splice=gone/1\npush=a,b,c,d\nshift=temp,saved D(saved) saved=gone/temp\nextend=3/hole,hole,present/c\n" := rfl

def observations158 : String :=
  "captured=" ++ weak capturedPop ++ "/" ++ toString capturedPop.context.cells.length ++ " " ++
  events captureReleased ++ "released=" ++ weak captureReleased ++ "\n" ++
  "duplicate=" ++ weak oneDuplicate ++ "/" ++ toString oneDuplicate.context.cells.length ++ " " ++
  events noDuplicate ++ "released=" ++ weak noDuplicate ++ "\n"

theorem scalar_alias_holdings_match_the_elaborated_probe158 : observations158 =
    "captured=live/0 D(saved) released=gone\nduplicate=live/1 D(saved) released=gone\n" := rfl

theorem the_actual_final_callback_keeps_the_published_outer_array :
    popped.context.cells = poppedStage.context.cells ∧ popped.context.pending = poppedStage.context.pending := by
  have preserved := StructuralArrayLifetimeLaws.every_completed_cleanup_prefix_keeps_the_published_outer_state config
    12 (.ready poppedStage) (.ready popped) (by rfl)
  exact ⟨preserved.1,preserved.2.1⟩

end PerlLocal.StructuralArrayLifetimeExamples
