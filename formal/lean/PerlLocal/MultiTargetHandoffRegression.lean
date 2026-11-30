import PerlLocal.MultiTargetOverlapExamples
import PerlLocal.MultiTargetInvariant

/-! Reachable scheduler regression: peer replies with B retained in a local
frame, then starts B before A consumes the acknowledgement. The public handoff
must wait for B; identity matching alone would strand its runnable capsule. -/
namespace PerlLocal.MultiTargetHandoffRegression
open MultiTargetFinalization
open MultiTargetOverlapExamples (config request)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

@[irreducible] def heldB := (MultiTargetGuest.localize config 1 (.fromStart 2) "held-B"
  MultiTargetOverlapExamples.peerDropsA).getD MultiTargetOverlapExamples.peerDropsA
@[irreducible] def ownerSelected := (MultiTargetGuest.select 0 heldB).getD heldB
@[irreducible] def aEntered := (MultiTargetGuest.pop config 0 ownerSelected).getD ownerSelected
@[irreducible] def aStarted := (MultiTargetCallback.start config 0 aEntered).getD aEntered
@[irreducible] def aObserved := (MultiTargetCallback.tick config 0 aStarted).getD aStarted
@[irreducible] def aParked := (MultiTargetMessaging.requestPeer config 0 1 aObserved).getD aObserved
@[irreducible] def plainRemoved := (MultiTargetPeerOperation.pop config request aParked).getD aParked
@[irreducible] def replied := (MultiTargetMessaging.reply config request 1 "before-late-B" plainRemoved).getD plainRemoved
@[irreducible] def restoredB := (MultiTargetGuest.leave config 1 replied).getD replied
@[irreducible] def lateBEntered := (MultiTargetGuest.pop config 1 restoredB).getD restoredB
@[irreducible] def lateBStarted := (MultiTargetCallback.start config 1 lateBEntered).getD lateBEntered
@[irreducible] def lateBObserved := (MultiTargetCallback.tick config 1 lateBStarted).getD lateBStarted
@[irreducible] def lateBCleared := (MultiTargetCallback.tick config 1 lateBObserved).getD lateBObserved
@[irreducible] def lateBFinished := (MultiTargetCallback.tick config 1 lateBCleared).getD lateBCleared
@[irreducible] def aResumed := (MultiTargetMessaging.resumeAck config request lateBFinished).getD lateBFinished

/-- Deliberately bypass the public scheduler preflight, solely to discriminate
this regression from an earlier message/ticket or phase rejection. -/
@[irreducible] def bypassed := (MultiTargetMessaging.resumeMatched config request lateBEntered).getD lateBEntered

def actions : List MultiTargetProgram.Action := [
  .localize 1 (.fromStart 2) "held-B",.select 0,.pop 0,.start 0,.tick 0,.request 0 1,.peerPop request,
  .reply request 1 "before-late-B",.leave 1,.pop 1,.start 1,.tick 1,.tick 1,.tick 1,.resume request]

theorem the_alternate_prefix_is_an_actual_supported_program_without_handbuilt_rows :
    MultiTargetProgram.run config actions MultiTargetOverlapExamples.peerDropsA = some aResumed := by
  unfold aResumed lateBFinished lateBCleared lateBObserved lateBStarted lateBEntered restoredB replied plainRemoved
    aParked aObserved aStarted aEntered ownerSelected heldB MultiTargetOverlapExamples.peerDropsA
    MultiTargetOverlapExamples.peerLocal MultiTargetOverlapExamples.peerSelected MultiTargetOverlapExamples.ownerDropsB
    MultiTargetOverlapExamples.ownerLocal
  rfl

theorem the_peer_can_authentically_start_B_after_reply_and_before_A_resumes :
    MultiTargetMessaging.reply config request 1 "before-late-B" plainRemoved = some replied ∧
      MultiTargetGuest.leave config 1 replied = some restoredB ∧ MultiTargetGuest.pop config 1 restoredB = some lateBEntered ∧
      lateBEntered.selected = 1 ∧ (lateBEntered.tasks 1).callback.isSome = true ∧
      ((lateBEntered.tasks 0).callback.map fun cap => cap.mode) = some (.answered request) ∧
      MultiTargetInvariant.scheduler lateBEntered = true := by
  unfold lateBEntered restoredB replied plainRemoved aParked aObserved aStarted aEntered ownerSelected heldB
    MultiTargetOverlapExamples.peerDropsA MultiTargetOverlapExamples.peerLocal MultiTargetOverlapExamples.peerSelected
    MultiTargetOverlapExamples.ownerDropsB MultiTargetOverlapExamples.ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem identity_matching_alone_would_steal_selection_and_strand_B :
    MultiTargetMessaging.resumeMatched config request lateBEntered = some bypassed ∧
      bypassed.selected = 0 ∧ (bypassed.tasks 1).callback.isSome = true ∧
      MultiTargetInvariant.scheduler bypassed = false ∧ MultiTargetMessaging.resumeAck config request lateBEntered = none := by
  unfold bypassed lateBEntered restoredB replied plainRemoved aParked aObserved aStarted aEntered ownerSelected heldB
    MultiTargetOverlapExamples.peerDropsA MultiTargetOverlapExamples.peerLocal MultiTargetOverlapExamples.peerSelected
    MultiTargetOverlapExamples.ownerDropsB MultiTargetOverlapExamples.ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem the_busy_peer_can_finish_before_the_original_ack_handoff_succeeds :
    MultiTargetCallback.start config 1 lateBEntered = some lateBStarted ∧
      MultiTargetCallback.tick config 1 lateBStarted = some lateBObserved ∧
      MultiTargetCallback.tick config 1 lateBObserved = some lateBCleared ∧
      MultiTargetCallback.tick config 1 lateBCleared = some lateBFinished ∧
      MultiTargetMessaging.resumeAck config request lateBFinished = some aResumed ∧
      MultiTargetInvariant.scheduler aResumed = true ∧ aResumed.nextTicket = 2 ∧
      MultiTargetOverlapExamples.textAt aResumed 0 1 = some "before-late-B" := by
  unfold aResumed lateBFinished lateBCleared lateBObserved lateBStarted lateBEntered restoredB replied plainRemoved
    aParked aObserved aStarted aEntered ownerSelected heldB MultiTargetOverlapExamples.peerDropsA
    MultiTargetOverlapExamples.peerLocal MultiTargetOverlapExamples.peerSelected MultiTargetOverlapExamples.ownerDropsB
    MultiTargetOverlapExamples.ownerLocal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end PerlLocal.MultiTargetHandoffRegression
