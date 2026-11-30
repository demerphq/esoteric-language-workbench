import PerlLocal.TaskFinalizerRendezvousExamples

/-! Two waits with the same active ticket and PC. A delayed first reply must
not acknowledge the second outstanding request. -/
namespace PerlLocal.TaskFinalizerTwoRequests
open TaskFinalizerRendezvous TaskFinalizerRendezvousLaws TaskFinalizerCapsule
open TaskFinalizerRendezvousExamples (resumed)
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

@[irreducible] def secondWait := (requestPeer 1 resumed).getD resumed
@[irreducible] def secondReply := (deliver 1 1 "second-peer-update" secondWait).getD secondWait
@[irreducible] def secondResume := (resumeOwner secondReply).getD secondReply
@[irreducible] def cleared := (TaskFinalizerRendezvous.tick config.child secondResume).getD secondResume
@[irreducible] def finished := (TaskFinalizerRendezvous.tick config.child cleared).getD cleared

def expectedRequest : Request := { identity := 1,ticket := 0,owner := 0,peer := 1,position := 1 }

theorem successive_waits_keep_ticket_and_pc_but_advance_request_identity :
    requestPeer 1 resumed = some secondWait ∧ secondWait.mode = .waiting expectedRequest ∧
      secondWait.state.control.ticket = resumed.state.control.ticket ∧
      secondWait.state.control.next = resumed.state.control.next ∧ secondWait.nextRequest = 2 := by
  unfold secondWait TaskFinalizerRendezvousExamples.resumed TaskFinalizerRendezvousExamples.replied
    TaskFinalizerRendezvousExamples.requested TaskFinalizerRendezvousExamples.observed
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem a_delayed_duplicate_first_reply_cannot_complete_the_second_wait :
    deliver 0 1 "stale-first-update" secondWait = none ∧ resumeOwner secondWait = none ∧
      TaskFinalizerRendezvous.tick config.child secondWait = none := by
  have waiting := successive_waits_keep_ticket_and_pc_but_advance_request_identity.2.1
  have stale := transport_rejects_an_earlier_request_identity_without_acknowledging secondWait expectedRequest
    0 1 "stale-first-update" waiting (by decide)
  have blocked := waiting_for_a_peer_blocks_owner_instruction_and_guest_return config.child secondWait expectedRequest waiting
  exact ⟨stale,blocked.2.2,blocked.1⟩

theorem the_actual_second_reply_then_resume_and_finish_all_succeed :
    deliver 1 1 "second-peer-update" secondWait = some secondReply ∧
      resumeOwner secondReply = some secondResume ∧
      TaskFinalizerRendezvous.tick config.child secondResume = some cleared ∧
      TaskFinalizerRendezvous.tick config.child cleared = some finished := by
  unfold finished cleared secondResume secondReply secondWait TaskFinalizerRendezvousExamples.resumed
    TaskFinalizerRendezvousExamples.replied TaskFinalizerRendezvousExamples.requested TaskFinalizerRendezvousExamples.observed
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem both_same_position_waits_derive_full_boundaries_and_native_completion :
    Boundary config.child secondWait ∧ Boundary config.child secondReply ∧
      Boundary config.child secondResume ∧ Boundary config.child cleared ∧ Boundary config.child finished := by
  have first := TaskFinalizerRendezvousExamples.the_entire_peer_dependent_trace_derives_full_boundaries.2.2.2.1
  have waiting := (successful_request_preserves_full_boundary_and_parks_the_actual_position config.child 1 resumed secondWait first
    successive_waits_keep_ticket_and_pc_but_advance_request_identity.1).1
  have actual := the_actual_second_reply_then_resume_and_finish_all_succeed
  have replied := (successful_peer_reply_preserves_full_boundary_and_saved_cursor config.child 1 "second-peer-update"
    secondWait secondReply waiting (successful_transport_delivery_is_an_actual_current_peer_reply _ _ _ _ _ actual.1).1).1
  have resumedValid := (successful_acknowledged_resume_preserves_full_boundary_and_current_heap config.child secondReply secondResume replied actual.2.1).1
  have code : secondResume.state.control.code = [.observe,.clear,.finish] := by
    unfold secondResume secondReply secondWait TaskFinalizerRendezvousExamples.resumed TaskFinalizerRendezvousExamples.replied
      TaskFinalizerRendezvousExamples.requested TaskFinalizerRendezvousExamples.observed
    rfl
  have noPrivate : secondResume.state.control.waiting = none := by
    unfold secondResume secondReply secondWait TaskFinalizerRendezvousExamples.resumed TaskFinalizerRendezvousExamples.replied
      TaskFinalizerRendezvousExamples.requested TaskFinalizerRendezvousExamples.observed
    rfl
  have clear := actual_default_owner_tick_preserves_full_boundary_and_advances_once config.child secondResume cleared resumedValid code noPrivate actual.2.2.1
  have complete := actual_default_owner_tick_preserves_full_boundary_and_advances_once config.child cleared finished
    clear.1 clear.2.2.1 clear.2.2.2 actual.2.2.2
  exact ⟨waiting,replied,resumedValid,clear.1,complete.1⟩

theorem only_the_matching_second_reply_updates_the_actual_resumed_heap :
    readText secondResume 0 1 = some "second-peer-update" ∧
      secondResume.state.control.next = 1 ∧ finished.state.control.next = 3 ∧
      TaskFinalizerRendezvousExamples.weakTargetAlive finished = false ∧
      finished.state.shared.memory.events = [.destroy config.child.target (.text "c")] ∧
      finished.state.shared.dispatched = [0] := by
  unfold finished cleared secondResume secondReply secondWait TaskFinalizerRendezvousExamples.resumed
    TaskFinalizerRendezvousExamples.replied TaskFinalizerRendezvousExamples.requested TaskFinalizerRendezvousExamples.observed
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem an_old_ack_is_rejected_even_when_the_new_ack_can_resume :
    secondReply.mode = .answered expectedRequest ∧
      resumeFromAck 0 secondReply = none ∧ resumeFromAck 1 secondReply = some secondResume := by
  have answered : secondReply.mode = .answered expectedRequest := by
    unfold secondReply secondWait TaskFinalizerRendezvousExamples.resumed TaskFinalizerRendezvousExamples.replied
      TaskFinalizerRendezvousExamples.requested TaskFinalizerRendezvousExamples.observed
    rfl
  have stale := transport_rejects_an_old_ack_even_after_the_new_reply_is_ready secondReply expectedRequest 0 answered (by decide)
  refine ⟨answered,stale,?_⟩
  simp only [resumeFromAck,answered,expectedRequest,↓reduceIte]
  exact the_actual_second_reply_then_resume_and_finish_all_succeed.2.1

end PerlLocal.TaskFinalizerTwoRequests
