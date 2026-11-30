import PerlLocal.StructuralArrayExecutionPreservation
import PerlLocal.StructuralArrayLifetimeExamples

/-! The default callback returns while two real scalar holders remain queued.
The ready input is a bounded admitted fixture; actual entry capabilities,
callback execution/layout, return-to-ready and both tail releases use generic laws. -/
namespace PerlLocal.StructuralArrayQueueExamples
open StructuralArrayLifetime StructuralArrayLifetimeLaws
open MixedLifetimeFinalizationLaws MixedLifetimeCallbackCursor
open StructuralArrayExecutionInvariant
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def initial : State := bootstrap config
  [some (.weak config.child.target),some (.strong config.child.target),some (.text "saved"),
    some (.text "tail-a"),some (.text "tail-b")] [2] [some 1,some 3,some 4]
def staged := (splicePrefix config 3 initial).getD initial
def entered := (StructuralArrayLifetime.step config (.ready staged)).getD (.ready initial)
def enteredCursor : Cursor 1 := match entered with
  | .callback _ cursor => cursor
  | .ready state => { runtime := state.runtime,code := [],ticket := 0,task := 0 }
def queuedContext : StructuralArrayLifetime.Context := contextOf entered
def commands : List MixedLifetimeCallbackCursor.Command := [.tick,.pause,.resume,.tick,.tick]
def returned := (MixedLifetimeCallbackCursor.run config.child commands enteredCursor).getD enteredCursor
def readyAfterCallback : Execution := (StructuralArrayLifetime.step config (.callback queuedContext returned)).getD (.ready initial)
def firstTail : Execution := (StructuralArrayLifetime.step config readyAfterCallback).getD (.ready initial)
def secondTail : Execution := (StructuralArrayLifetime.step config firstTail).getD (.ready initial)

theorem initial_inventory_has_exact_ownership :
    FramedOwnership config.child initial.context.roots initial.runtime := by
  have exactTable : initial.runtime.memory.holders = OwnershipCounters.fromKeys config.child.keys
      (initial.context.roots ++ MixedLifetimeFinalization.roots initial.runtime) := rfl
  have counted : ∀ cell, OwnershipCounters.get config.child.keys initial.runtime.memory.holders cell =
      OwnershipCounters.occurrences cell (initial.context.roots ++ MixedLifetimeFinalization.roots initial.runtime) := by
    intro cell
    rw [exactTable,OwnershipCounters.initialized_table_is_exact]
  refine ⟨counted,?_,rfl,rfl,rfl⟩
  intro cell
  rw [counted]
  rcases cell with _ | (_ | (_ | (_ | (_ | cell)))) <;> rfl

theorem actual_splice_and_dequeue_derive_callback_ownership :
    Accounted config entered := by
  have queued := actual_prefix_splice_preserves_relative_ownership (retained := []) config 3 initial staged
    initial_inventory_has_exact_ownership rfl rfl rfl
  exact actual_ready_cleanup_step_preserves_shared_heap_ownership config staged entered queued rfl rfl rfl rfl rfl

theorem actual_splice_has_an_admitted_ready_input : Ready config staged := by
  have owned := actual_prefix_splice_preserves_relative_ownership (retained := []) config 3 initial staged
    initial_inventory_has_exact_ownership rfl rfl rfl
  refine ⟨owned,⟨by decide,by decide,by decide,by decide⟩,?_,?_,rfl,rfl,?_,?_,
    ⟨by decide,by decide,by decide,by decide,by decide⟩⟩
  · refine ⟨?_,?_,?_⟩
    · intro who
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who
      rfl
    · intro who frame member
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who
      cases member
    · intro who
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who
      rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · intro identity impossible
    cases impossible
  · exact ⟨List.Pairwise.nil,True.intro⟩

theorem the_entered_callback_has_the_admitted_framed_boundary :
    StructuralArrayCallbackPhase.Boundary config queuedContext enteredCursor := by
  have running := StructuralArrayDequeuePhase.actual_ready_cleanup_step_preserves_the_full_execution_invariant
    config staged entered actual_splice_has_an_admitted_ready_input rfl
  change Running config queuedContext enteredCursor at running
  exact running.boundary

theorem actual_suspended_callback_returns_with_its_two_element_tail_owned :
    Running config queuedContext returned ∧ Valid config readyAfterCallback := by
  have initialRunning := StructuralArrayDequeuePhase.actual_ready_cleanup_step_preserves_the_full_execution_invariant
    config staged entered actual_splice_has_an_admitted_ready_input rfl
  change Running config queuedContext enteredCursor at initialRunning
  have running := StructuralArrayExecutionPreservation.every_successful_default_callback_schedule_preserves_full_running
    config queuedContext commands enteredCursor returned initialRunning rfl rfl
  exact ⟨running,(actual_completed_child_returns_to_ready_with_its_entire_tail config queuedContext returned
    readyAfterCallback running rfl rfl).1⟩

theorem both_actual_tail_releases_preserve_the_full_execution_invariant :
    Valid config firstTail ∧ Valid config secondTail := by
  have ready := actual_suspended_callback_returns_with_its_two_element_tail_owned.2
  have first := StructuralArrayDequeuePhase.actual_ready_cleanup_step_preserves_the_full_execution_invariant config
    { context := queuedContext,runtime := returned.runtime } firstTail ready rfl
  have second := StructuralArrayDequeuePhase.actual_ready_cleanup_step_preserves_the_full_execution_invariant config
    { context := { queuedContext with releases := [4] },runtime := (match firstTail with
      | .ready state => state.runtime | .callback _ cursor => cursor.runtime) }
    secondTail first rfl
  exact ⟨first,second⟩

theorem both_actual_tail_releases_preserve_shared_heap_ownership :
    Accounted config firstTail ∧ Accounted config secondTail := by
  have full := both_actual_tail_releases_preserve_the_full_execution_invariant
  exact ⟨full.1.ownership,full.2.ownership⟩

theorem returning_to_ready_does_not_skip_or_replay_the_actual_tail :
    queuedContext.releases = [3,4] ∧ returned.done = true ∧
    (contextOf readyAfterCallback).releases = [3,4] ∧ readyAfterCallback.quiescent = none ∧
    (contextOf firstTail).releases = [4] ∧ firstTail.quiescent = none ∧
    (contextOf secondTail).releases = [] ∧ secondTail.quiescent.isSome = true ∧
    CellOwners.lookup returned.runtime.memory.cells 3 = some (.text "tail-a") ∧
    CellOwners.lookup returned.runtime.memory.cells 4 = some (.text "tail-b") ∧
    (match secondTail with | .ready state => state.runtime.memory.events | .callback _ cursor => cursor.runtime.memory.events) =
      [.destroy config.child.target (.text "saved")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end PerlLocal.StructuralArrayQueueExamples
