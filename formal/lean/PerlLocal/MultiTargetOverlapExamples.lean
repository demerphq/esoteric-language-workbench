import PerlLocal.MultiTargetGuest
import PerlLocal.MultiTargetProgram
import PerlLocal.StructuralArrayLifetimeExamples

/-! Actual operations from identical admitted structural views. This proposed
async witness is not an ordinary-Perl oracle or yet a generic runtime invariant. -/
namespace PerlLocal.MultiTargetOverlapExamples
open MultiTargetFinalization
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def config : MultiTargetFinalization.Config := {
  keys := StructuralArrayLifetimeExamples.config.child.keys
  handles := fun target => match target with
    | .first => { index := 0,generation := 7 }
    | .second => { index := 1,generation := 9 }
  distinctIndex := by decide }

def initial : State :=
  let raw : State := {
    cells := [some (.text "base"),some (.text "b"),some (.strong (config.handles .first)),
      some (.strong (config.handles .second)),some (.text "A"),some (.text "B"),
      some (.weak (config.handles .first)),some (.weak (config.handles .second))]
    holders := .empty
    owners := OwnershipCounters.fromKeys targetKeys [.first,.second]
    rows := fun target => { live := true,canonical := some [match target with | .first => 4 | .second => 5] }
    tasks := fun who => {
      binding := if who = 0 then 6 else 7
      context := { object := { index := 99,generation := 0 },cells := [some 0,some 1,some 2,some 3] } }
    selected := 0 }
  { raw with holders := OwnershipCounters.fromKeys config.keys (MultiTargetFinalization.roots raw) }

@[irreducible] def ownerLocal := (MultiTargetGuest.localize config 0 (.fromStart 0) "owner-local" initial).getD initial
@[irreducible] def ownerDropsB := (MultiTargetGuest.pop config 0 ownerLocal).getD ownerLocal
@[irreducible] def peerSelected := (MultiTargetGuest.select 1 ownerDropsB).getD ownerDropsB
@[irreducible] def peerLocal := (MultiTargetGuest.localize config 1 (.fromStart 0) "peer-local" peerSelected).getD peerSelected
@[irreducible] def peerDropsA := (MultiTargetGuest.removeAt config 1 2 peerLocal).getD peerLocal
@[irreducible] def ownerSelected := (MultiTargetGuest.select 0 peerDropsA).getD peerDropsA
@[irreducible] def aEntered := (MultiTargetGuest.pop config 0 ownerSelected).getD ownerSelected
@[irreducible] def aStarted := (MultiTargetCallback.start config 0 aEntered).getD aEntered
@[irreducible] def aObserved := (MultiTargetCallback.tick config 0 aStarted).getD aStarted
@[irreducible] def aParked := (MultiTargetMessaging.requestPeer config 0 1 aObserved).getD aObserved

def request : Request := {
  identity := 0
  target := .first
  handle := config.handles .first
  ticket := 0
  owner := 0
  peer := 1
  position := 1 }

@[irreducible] def bEntered := (MultiTargetPeerOperation.pop config request aParked).getD aParked
@[irreducible] def bStarted := (MultiTargetCallback.start config 1 bEntered).getD bEntered
@[irreducible] def bObserved := (MultiTargetCallback.tick config 1 bStarted).getD bStarted
@[irreducible] def bCleared := (MultiTargetCallback.tick config 1 bObserved).getD bObserved
@[irreducible] def bFinished := (MultiTargetCallback.tick config 1 bCleared).getD bCleared
@[irreducible] def replied := (MultiTargetMessaging.reply config request 1 "after-B" bFinished).getD bFinished
@[irreducible] def aResumed := (MultiTargetMessaging.resumeAck config request replied).getD replied
@[irreducible] def aCleared := (MultiTargetCallback.tick config 0 aResumed).getD aResumed
@[irreducible] def aFinished := (MultiTargetCallback.tick config 0 aCleared).getD aCleared
@[irreducible] def ownerRestored := (MultiTargetGuest.leave config 0 aFinished).getD aFinished
@[irreducible] def peerAgain := (MultiTargetGuest.select 1 ownerRestored).getD ownerRestored
@[irreducible] def peerRestored := (MultiTargetGuest.leave config 1 peerAgain).getD peerAgain

theorem actual_preparation_uses_supported_operations_on_initially_identical_views :
    (initial.tasks 0).context.cells = (initial.tasks 1).context.cells ∧
      MultiTargetGuest.localize config 0 (.fromStart 0) "owner-local" initial = some ownerLocal ∧
      MultiTargetGuest.pop config 0 ownerLocal = some ownerDropsB ∧
      MultiTargetGuest.select 1 ownerDropsB = some peerSelected ∧
      MultiTargetGuest.localize config 1 (.fromStart 0) "peer-local" peerSelected = some peerLocal ∧
      MultiTargetGuest.removeAt config 1 2 peerLocal = some peerDropsA ∧
      MultiTargetGuest.select 0 peerDropsA = some ownerSelected := by
  unfold ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_last_owner_A_enters_observes_then_parks :
    MultiTargetGuest.pop config 0 ownerSelected = some aEntered ∧
      MultiTargetCallback.start config 0 aEntered = some aStarted ∧
      MultiTargetCallback.tick config 0 aStarted = some aObserved ∧
      MultiTargetMessaging.requestPeer config 0 1 aObserved = some aParked := by
  unfold aParked aObserved aStarted aEntered ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem actual_peer_last_release_starts_and_completes_B_before_reply :
    MultiTargetPeerOperation.pop config request aParked = some bEntered ∧
      MultiTargetCallback.start config 1 bEntered = some bStarted ∧
      MultiTargetCallback.tick config 1 bStarted = some bObserved ∧
      MultiTargetCallback.tick config 1 bObserved = some bCleared ∧
      MultiTargetCallback.tick config 1 bCleared = some bFinished := by
  unfold bFinished bCleared bObserved bStarted bEntered aParked aObserved aStarted aEntered
    ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_peer_reply_resumes_and_completes_A_then_restores_both_locals :
    MultiTargetMessaging.reply config request 1 "after-B" bFinished = some replied ∧
      MultiTargetMessaging.resumeAck config request replied = some aResumed ∧
      MultiTargetCallback.tick config 0 aResumed = some aCleared ∧
      MultiTargetCallback.tick config 0 aCleared = some aFinished ∧
      MultiTargetGuest.leave config 0 aFinished = some ownerRestored ∧
      MultiTargetGuest.select 1 ownerRestored = some peerAgain ∧
      MultiTargetGuest.leave config 1 peerAgain = some peerRestored := by
  unfold peerRestored peerAgain ownerRestored aFinished aCleared aResumed replied bFinished bCleared bObserved bStarted
    bEntered aParked aObserved aStarted aEntered ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


def weakAtBinding (state : State) (who : Fin 2) : Bool :=
  match CellOwners.lookup state.cells (state.tasks who).binding with
  | some (.weak handle) => weakAlive config state handle
  | _ => false

def textAt (state : State) (who : Fin 2) (index : Nat) : Option String := do
  let some cell ← ArrayLocal.getAt (state.tasks who).context.cells index | none
  let .text text ← CellOwners.lookup state.cells cell | none
  some text

theorem both_real_episodes_share_one_arena_with_distinct_guards_arguments_and_tickets :
    bEntered.nextTicket = 2 ∧ bEntered.dispatched = [0,1] ∧
      bEntered.tasks 0 = aParked.tasks 0 ∧ bEntered.rows .first = aParked.rows .first ∧
      (bEntered.rows .second).active = some { identity := 1,task := 1,argument := 11,continuation := none } ∧
      CellOwners.lookup bEntered.cells 10 = some (.strong (config.handles .first)) ∧
      CellOwners.lookup bEntered.cells 11 = some (.strong (config.handles .second)) ∧
      OwnershipCounters.get config.keys bEntered.holders 10 = 2 ∧ OwnershipCounters.get config.keys bEntered.holders 11 = 2 ∧
      OwnershipCounters.get targetKeys bEntered.owners .first = 1 ∧ OwnershipCounters.get targetKeys bEntered.owners .second = 1 ∧
      weakAtBinding bEntered 0 = true ∧ weakAtBinding bEntered 1 = true := by
  unfold bEntered aParked aObserved aStarted aEntered ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem B_retires_first_and_returns_to_peer_work_while_A_remains_parked :
    bFinished.tasks 0 = aParked.tasks 0 ∧ bFinished.rows .first = aParked.rows .first ∧
      (bFinished.tasks 1).callback = none ∧ (bFinished.tasks 1).peerWork = some { request,stage := .afterPop } ∧
      bFinished.returned = [(.second,1,1)] ∧ weakAtBinding bFinished 0 = true ∧ weakAtBinding bFinished 1 = false ∧
      CellOwners.lookup bFinished.cells 10 = some (.strong (config.handles .first)) ∧ CellOwners.lookup bFinished.cells 11 = none ∧
      MultiTargetPeerOperation.matchingWaitingRequest config request bFinished = true ∧
      textAt bFinished 0 0 = some "owner-local" ∧ textAt bFinished 1 0 = some "peer-local" := by
  unfold bFinished bCleared bObserved bStarted bEntered aParked aObserved aStarted aEntered
    ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem A_resumes_original_local_argument_and_ticket_against_the_updated_shared_heap :
    aResumed.cells = replied.cells ∧ aResumed.nextTicket = 2 ∧ aResumed.dispatched = [0,1] ∧
      textAt aResumed 0 0 = some "owner-local" ∧ textAt aResumed 1 0 = some "peer-local" ∧
      textAt aResumed 0 1 = some "after-B" ∧ textAt aResumed 1 1 = some "after-B" ∧
      (aResumed.tasks 0).callback = (replied.tasks 0).callback.map (fun cap =>
        { cap with mode := .running,control := { cap.control with paused := false } }) ∧
      CellOwners.lookup aResumed.cells 10 = some (.strong (config.handles .first)) ∧
      weakAtBinding aResumed 0 = true ∧ weakAtBinding aResumed 1 = false := by
  unfold aResumed replied bFinished bCleared bObserved bStarted bEntered aParked aObserved aStarted aEntered
    ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem both_actual_local_scopes_restore_after_B_then_A_complete_once :
    peerRestored.returned = [(.second,1,1),(.first,0,0)] ∧
      peerRestored.events = [.destroy (config.handles .first) (.text "A"),.destroy (config.handles .second) (.text "B")] ∧
      peerRestored.dispatched = [0,1] ∧ weakAtBinding peerRestored 0 = false ∧ weakAtBinding peerRestored 1 = false ∧
      (peerRestored.tasks 0).context.pending = [] ∧ (peerRestored.tasks 1).context.pending = [] ∧
      textAt peerRestored 0 0 = some "base" ∧ textAt peerRestored 1 0 = some "base" ∧
      textAt peerRestored 0 1 = some "after-B" ∧ textAt peerRestored 1 1 = some "after-B" ∧
      CellOwners.lookup peerRestored.cells 10 = none ∧ CellOwners.lookup peerRestored.cells 11 = none := by
  unfold peerRestored peerAgain ownerRestored aFinished aCleared aResumed replied bFinished bCleared bObserved bStarted
    bEntered aParked aObserved aStarted aEntered ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem early_crossed_generation_and_duplicate_actions_cannot_advance_the_protocol :
    MultiTargetMessaging.resumeAck config request aParked = none ∧
      MultiTargetMessaging.resumeAck config request bFinished = none ∧
      MultiTargetMessaging.reply config request 1 "too-early" bEntered = none ∧
      MultiTargetMessaging.resumeAck config { request with ticket := 1 } replied = none ∧
      MultiTargetMessaging.resumeAck config { request with handle := { index := 0,generation := 8 } } replied = none ∧
      weakAlive config bEntered { index := 0,generation := 8 } = false ∧
      MultiTargetCallback.finish config 1 bFinished = none ∧ MultiTargetCallback.tick config 1 bFinished = none ∧
      MultiTargetPeerOperation.pop config request bFinished = none ∧
      MultiTargetMessaging.reply config request 1 "again" replied = none ∧
      MultiTargetMessaging.resumeAck config request aResumed = none ∧ MultiTargetCallback.finish config 0 aFinished = none := by
  unfold aFinished aCleared aResumed replied bFinished bCleared bObserved bStarted bEntered aParked aObserved aStarted aEntered
    ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem argument_weak_observers_survive_callback_removal_without_owning_the_scalar :
    (bFinished.tasks 0).argumentObserver = some 10 ∧ observedArgumentAlive bFinished 0 = true ∧
      (bFinished.tasks 1).argumentObserver = some 11 ∧ observedArgumentAlive bFinished 1 = false ∧
      (peerRestored.tasks 0).argumentObserver = some 10 ∧ (peerRestored.tasks 1).argumentObserver = some 11 ∧
      observedArgumentAlive peerRestored 0 = false ∧ observedArgumentAlive peerRestored 1 = false := by
  unfold peerRestored peerAgain ownerRestored aFinished aCleared aResumed replied bFinished bCleared bObserved bStarted
    bEntered aParked aObserved aStarted aEntered ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


def actions : List MultiTargetProgram.Action := [
  .localize 0 (.fromStart 0) "owner-local",.pop 0,.select 1,.localize 1 (.fromStart 0) "peer-local",
  .removeAt 1 2,.select 0,.pop 0,.start 0,.tick 0,.request 0 1,.peerPop request,.start 1,.tick 1,.tick 1,.tick 1,
  .reply request 1 "after-B",.resume request,.tick 0,.tick 0,.leave 0,.select 1,.leave 1]

theorem the_authoritative_overlap_program_returns_the_actual_restored_state :
    MultiTargetProgram.run config actions initial = some peerRestored := by
  unfold peerRestored peerAgain ownerRestored aFinished aCleared aResumed replied bFinished bCleared bObserved bStarted
    bEntered aParked aObserved aStarted aEntered ownerSelected peerDropsA peerLocal peerSelected ownerDropsB ownerLocal
  rfl

end PerlLocal.MultiTargetOverlapExamples
