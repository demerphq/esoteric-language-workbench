import PerlLocal.TaskFinalizerRendezvousLaws
import PerlLocal.TaskStructuralProgramExamples

/-! Proposed async policy witness, with actual last-owner dispatch and actual
peer work during suspension. Ordinary Perl supplies no async oracle. -/
namespace PerlLocal.TaskFinalizerRendezvousExamples
open TaskFinalizerCapsule TaskFinalizerRendezvous TaskFinalizerRendezvousLaws
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def initial := TaskStructuralViewExamples.initial
def ownerLocal := (TaskStructuralViews.executeAndDrain config (.localize (.fromStart 0) "owner-local") initial).getD initial
def selectedPeer := (TaskStructuralViews.select 1 ownerLocal).getD initial
def peerLocal := (TaskStructuralViews.executeAndDrain config (.localize (.fromStart 0) "peer-local") selectedPeer).getD initial
def peerRemoved := (TaskStructuralViews.executeAndDrain config .pop peerLocal).getD initial
def selectedOwner := (TaskStructuralViews.select 0 peerRemoved).getD initial
def published := (TaskStructuralViews.publish config .pop selectedOwner).getD initial
def entered := (StructuralArrayLifetime.step config (.ready (TaskStructuralViews.focus published))).getD
  (.ready (TaskStructuralViews.focus initial))
def cursor : MixedLifetimeCallbackCursor.Cursor 2 := match entered with
  | .callback _ cursor => cursor
  | .ready state => { runtime := state.runtime,code := [],task := 0,ticket := 0 }
def callbackContext : StructuralArrayLifetime.Context := StructuralArrayLifetimeLaws.contextOf entered

def source : TaskFinalizerRendezvous.Pool := {
  state := pack cursor
  contexts := fun who => if who = 0 then callbackContext else published.contexts who }
@[irreducible] def observed := (TaskFinalizerRendezvous.tick config.child source).getD source
@[irreducible] def requested := (requestPeer 1 observed).getD observed
@[irreducible] def replied := (reply 1 "peer-update" requested).getD requested
@[irreducible] def resumed := (resumeOwner replied).getD replied
@[irreducible] def argumentCleared := (TaskFinalizerRendezvous.tick config.child resumed).getD resumed
@[irreducible] def finished := (TaskFinalizerRendezvous.tick config.child argumentCleared).getD argumentCleared

def prefixActions : List TaskStructuralProgram.Action := [
  .guest (.localize (.fromStart 0) "owner-local"),.select 1,
  .guest (.localize (.fromStart 0) "peer-local"),.guest .pop,.select 0]

theorem actual_source_prefix_has_publication_support : TaskStructuralProgram.Admitted config prefixActions initial := by
  refine ⟨⟨ownerLocal,rfl⟩,?_⟩
  change TaskStructuralProgram.Admitted config [.select 1,.guest (.localize (.fromStart 0) "peer-local"),.guest .pop,.select 0] ownerLocal
  change TaskStructuralProgram.Admitted config [.guest (.localize (.fromStart 0) "peer-local"),.guest .pop,.select 0] selectedPeer
  refine ⟨⟨peerLocal,rfl⟩,?_⟩
  change TaskStructuralProgram.Admitted config [.guest .pop,.select 0] peerLocal
  exact ⟨⟨(TaskStructuralViews.publish config .pop peerLocal).getD initial,rfl⟩,True.intro⟩

theorem actual_source_prefix_derives_full_pool_readiness : TaskStructuralCleanup.ReadyPool config selectedOwner := by
  obtain ⟨after,executed,valid,_⟩ := TaskStructuralProgram.admitted_finite_interleaving_is_total_and_preserves_full_pool_readiness
    config prefixActions initial TaskStructuralProgramExamples.initial_two_task_language_heap_is_admitted_ready rfl rfl
      actual_source_prefix_has_publication_support
  have expected : TaskStructuralProgram.run config prefixActions initial = some selectedOwner := rfl
  have same := Option.some.inj (executed.symm.trans expected)
  subst after
  exact valid

theorem actual_final_release_publishes_the_real_owner_callback :
    TaskStructuralViews.publish config .pop selectedOwner = some published ∧
      StructuralArrayLifetime.step config (.ready (TaskStructuralViews.focus published)) = some (.callback callbackContext cursor) ∧
      cursor.task = 0 ∧ cursor.runtime.memory.selected = 0 ∧ cursor.runtime.active.isSome = true := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_entry_derives_the_full_capsule_boundary : Boundary config.child source := by
  have ready := (TaskStructuralPublication.successful_guest_publication_establishes_full_pool_readiness config .pop
    selectedOwner published actual_source_prefix_derives_full_pool_readiness actual_final_release_publishes_the_real_owner_callback.1).1
  have full := StructuralArrayExecutionPreservation.actual_default_cleanup_step_preserves_the_full_execution_invariant
    config (.ready (TaskStructuralViews.focus published)) (.callback callbackContext cursor) ready.focused rfl
      actual_final_release_publishes_the_real_owner_callback.2.1
  have boundary := full.boundary
  have reordered := equal_retained_multiplicities_preserve_the_full_callback_boundary config.child
    (TaskStructuralCleanup.peerRoots published ++ callbackContext.roots) (retained source) cursor boundary
      (by
        intro cell
        change OwnershipCounters.occurrences cell ((published.contexts 1).roots ++ callbackContext.roots) =
          OwnershipCounters.occurrences cell (callbackContext.roots ++ (published.contexts 1).roots)
        simp only [CounterRelease.occurrences_append,Nat.add_comm])
  exact packing_an_owner_aligned_cursor_preserves_its_full_boundary config.child (retained source) cursor reordered rfl


theorem the_rendezvous_uses_only_actual_successful_transitions :
    TaskFinalizerRendezvous.tick config.child source = some observed ∧
    requestPeer 1 observed = some requested ∧ reply 1 "peer-update" requested = some replied ∧
    resumeOwner replied = some resumed ∧
    TaskFinalizerRendezvous.tick config.child resumed = some argumentCleared ∧
    TaskFinalizerRendezvous.tick config.child argumentCleared = some finished := by
  unfold finished argumentCleared resumed replied requested observed
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem the_entire_peer_dependent_trace_derives_full_boundaries :
    Boundary config.child observed ∧ Boundary config.child requested ∧ Boundary config.child replied ∧
      Boundary config.child resumed ∧ Boundary config.child argumentCleared ∧ Boundary config.child finished := by
  have actual := the_rendezvous_uses_only_actual_successful_transitions
  have first := (actual_default_owner_tick_preserves_full_boundary_and_advances_once config.child source observed
    actual_entry_derives_the_full_capsule_boundary rfl rfl actual.1).1
  have parked := (successful_request_preserves_full_boundary_and_parks_the_actual_position config.child 1 observed requested first actual.2.1).1
  have peer := (successful_peer_reply_preserves_full_boundary_and_saved_cursor config.child 1 "peer-update"
    requested replied parked actual.2.2.1).1
  have resumedValid := (successful_acknowledged_resume_preserves_full_boundary_and_current_heap config.child
    replied resumed peer actual.2.2.2.1).1
  have clear := (actual_default_owner_tick_preserves_full_boundary_and_advances_once config.child resumed argumentCleared
    resumedValid (by unfold resumed replied requested observed; rfl) (by unfold resumed replied requested observed; rfl) actual.2.2.2.2.1).1
  have complete := (actual_default_owner_tick_preserves_full_boundary_and_advances_once config.child argumentCleared finished
    clear (by unfold argumentCleared resumed replied requested observed; rfl)
      (by unfold argumentCleared resumed replied requested observed; rfl) actual.2.2.2.2.2).1
  exact ⟨first,parked,peer,resumedValid,clear,complete⟩

def weakTargetAlive (pool : TaskFinalizerRendezvous.Pool) : Bool :=
  match MixedLifetime.readParent pool.state.shared.memory 0 with
  | some (.weak target) => pool.state.shared.memory.registry target
  | _ => false

theorem suspended_owner_keeps_its_local_argument_and_actual_episode :
    requested.state.shared.memory.selected = 1 ∧ requested.state.control.task = 0 ∧ requested.state.control.next = 1 ∧
      readText requested 0 0 = some "owner-local" ∧ readText requested 1 0 = some "peer-local" ∧
      argumentTarget requested = some config.child.target ∧
      MixedLifetimeFinalization.writable (focus requested.state.shared requested.state.control).runtime 7 = false ∧
      weakTargetAlive requested = true ∧ associated requested = true := by
  unfold requested observed
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem peer_changes_the_current_shared_scalar_without_consuming_owner_control :
    readText replied 0 1 = some "peer-update" ∧ readText replied 1 1 = some "peer-update" ∧
      replied.state.control = requested.state.control ∧ weakTargetAlive replied = true ∧
      (focus replied.state.shared replied.state.control).runtime.weakArgument = some 7 ∧
      CellOwners.lookup replied.state.shared.memory.cells 7 = some (.strong config.child.target) := by
  unfold replied requested observed
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resumed_owner_uses_current_heap_with_original_local_argument_and_pc :
    resumed.state.shared.memory.selected = 0 ∧ resumed.state.control.next = 1 ∧ resumed.state.control.paused = false ∧
      readText resumed 0 0 = some "owner-local" ∧ readText resumed 1 0 = some "peer-local" ∧
      readText resumed 0 1 = some "peer-update" ∧ argumentTarget resumed = some config.child.target ∧ weakTargetAlive resumed = true := by
  unfold resumed replied requested observed
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_completion_retires_once_and_preserves_both_live_local_views :
    finished.state.control.done = true ∧ finished.state.control.next = 3 ∧ finished.state.shared.active = none ∧
      weakTargetAlive finished = false ∧ CellOwners.lookup finished.state.shared.memory.cells 7 = none ∧
      readText finished 0 0 = some "owner-local" ∧ readText finished 1 0 = some "peer-local" ∧
      readText finished 0 1 = some "peer-update" ∧
      finished.state.shared.memory.events = [.destroy config.child.target (.text "c")] ∧
      finished.state.shared.dispatched = [0] := by
  unfold finished argumentCleared resumed replied requested observed
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem request_reply_resume_and_native_instructions_are_not_replayed :
    finished.events = [.instruction 0,.requested 0 1 "owner-local" (some config.child.target),
      .replied 0 "peer-local",.resumed 0 1 "owner-local",.instruction 1,.instruction 2] ∧
      resumeOwner requested = none ∧ reply 1 "again" replied = none ∧ resumeOwner resumed = none ∧
      MixedLifetimeFinalization.beginEpisode config.child (focus requested.state.shared requested.state.control).runtime = none ∧
      MixedLifetimeCallbackCursor.start (focus requested.state.shared requested.state.control).runtime config.callback = none := by
  unfold finished argumentCleared resumed replied requested observed
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem owner_guest_return_waits_for_the_real_native_callback_return :
    guestReturn requested = none ∧ guestReturn replied = none ∧ guestReturn resumed = none ∧
      guestReturn argumentCleared = none ∧
      guestReturn finished = some (focus finished.state.shared finished.state.control).runtime := by
  unfold finished argumentCleared resumed replied requested observed
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩


def actions : List Action := [.tick,.request 1,.reply 0 1 "peer-update",.resume 0,.tick,.tick]

theorem the_whole_authoritative_schedule_returns_the_actual_completed_boundary :
    TaskFinalizerRendezvous.run config.child actions source = some finished ∧ Boundary config.child finished := by
  constructor
  · unfold finished argumentCleared resumed replied requested observed
    rfl
  · exact the_entire_peer_dependent_trace_derives_full_boundaries.2.2.2.2.2

end PerlLocal.TaskFinalizerRendezvousExamples
