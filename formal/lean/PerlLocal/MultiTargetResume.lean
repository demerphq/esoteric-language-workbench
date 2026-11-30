import PerlLocal.MultiTargetControlFrame

/-! Actual guarded acknowledgment handoff on the current shared state. No
historical callback-entry heap or frontier is supplied to resume. -/
namespace PerlLocal.MultiTargetResume
open MultiTargetFinalization MultiTargetGuestGuards MultiTargetGuestPeers
open MultiTargetControlFrame
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def runningCap (cap : Capsule) : Capsule :=
  { cap with mode := .running,control := { cap.control with paused := false } }

def resumed (who : Fin 2) (cap : Capsule) (before : State) : State :=
  { MultiTargetCallback.setCapsule before who (runningCap cap) with selected := who }

theorem valid_selected_idle_task_is_available_for_guest_execution
    (cfg : Config) (who : Fin 2) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (selected : before.selected = who) (idle : (before.tasks who).callback = none)
    (noWork : (before.tasks who).peerWork = none) :
    MultiTargetGuest.available cfg who before = true := by
  have domain := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at domain
  have task := List.all_eq_true.mp domain.1.2 who (every_task_is_in_the_two_task_inventory who)
  simp only [Bool.and_eq_true] at task
  have context := of_decide_eq_true task.1.1.1.2
  simp only [MultiTargetGuest.available,selected,idle,noWork,Option.isNone_none,
    context.1,context.2,List.isEmpty_nil,task.1.2,decide_true,Bool.and_self]

theorem successful_guarded_resume_is_the_actual_answered_control_update
    (cfg : Config) (request : Request) (before after : State)
    (actual : MultiTargetMessaging.resumeAck cfg request before = some after) :
    ∃ cap, (before.tasks request.owner).callback = some cap ∧ cap.mode = .answered request ∧
      request.peer ≠ request.owner ∧ after = resumed request.owner cap before := by
  unfold MultiTargetMessaging.resumeAck at actual
  split at actual
  · unfold MultiTargetMessaging.resumeMatched at actual
    simp only [Bind.bind,Option.bind_eq_some_iff] at actual
    obtain ⟨cap,stored,actual⟩ := actual
    cases mode : cap.mode <;> simp only [mode] at actual
    all_goals first | cases actual | skip
    split at actual
    · rename_i accepted
      have checked := accepted
      simp only [Bool.and_eq_true] at checked
      have facts := of_decide_eq_true checked.1.1.1
      cases actual
      refine ⟨cap,stored,?_,facts.2.2.2.2.2,?_⟩
      · simpa only [facts.1] using mode
      · rfl
    · cases actual
  · cases actual

theorem resumed_running_capsule_keeps_its_complete_contract
    (cfg : Config) (who : Fin 2) (request : Request) (cap : Capsule) (before : State)
    (original : capsuleContract cfg before who cap = true)
    (answered : cap.mode = .answered request) :
    capsuleContract cfg (resumed who cap before) who (runningCap cap) = true := by
  have original := original
  simp only [capsuleContract,Bool.and_eq_true] at original ⊢
  have modes := original.2
  simp only [answered,Bool.and_eq_true] at modes
  refine ⟨⟨⟨original.1.1.1,original.1.1.2⟩,?_⟩,?_⟩
  · have structural := of_decide_eq_true original.1.2
    apply decide_eq_true
    obtain ⟨observer,next,frames,waiting,arguments⟩ := structural
    refine ⟨?_,next,frames,waiting,?_⟩
    · simpa only [resumed,runningCap,MultiTargetCallback.setCapsule,setTask,↓reduceIte] using observer
    · simp only [runningCap]
      by_cases early : cap.control.next < 2
      · simpa only [early,↓reduceIte] using arguments
      · simpa only [early,↓reduceIte] using arguments
  · change (!cap.control.awaitingStart && !false) = true
    simp only [Bool.not_false,Bool.and_true]
    exact modes.1.1.1

theorem resumed_owner_keeps_both_directions_of_guard_authorization
    (cfg : Config) (owner peer : Fin 2) (cap : Capsule) (before : State) (request : Request)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks owner).callback = some cap)
    (answered : cap.mode = .answered request)
    (different : peer ≠ owner) (idle : (before.tasks peer).callback = none) :
    MultiTargetInvariant.guardsAndCapsules cfg (resumed owner cap before) = true := by
  have ownContract := resumed_running_capsule_keeps_its_complete_contract cfg owner request cap before
    (valid_source_supplies_each_actual_capsule_contract cfg before owner cap valid stored) answered
  have sameGuard (target : Target) : MultiTargetSymmetryValidity.guardContract (resumed owner cap before) target =
      MultiTargetSymmetryValidity.guardContract before target := by
    unfold MultiTargetSymmetryValidity.guardContract
    simp only [resumed,MultiTargetCallback.setCapsule,setTask]
    cases active : (before.rows target).active with
    | none => rfl
    | some ticket =>
      by_cases selected : ticket.task = owner
      · simp only [selected,↓reduceIte,stored,runningCap]
      · simp only [selected,↓reduceIte]
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro target member
    have original := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.guards).1 target member
    change MultiTargetSymmetryValidity.guardContract (resumed owner cap before) target = true
    exact (sameGuard target).trans original
  · apply List.all_eq_true.mpr
    intro task _member
    by_cases selected : task = owner
    · subst task
      have currentSlot : ((resumed owner cap before).tasks owner).callback = some (runningCap cap) := by
        simp only [resumed,MultiTargetCallback.setCapsule,setTask,↓reduceIte]
      rw [currentSlot]
      exact ownContract
    · have isPeer : task = peer := by omega
      subst task
      simp only [resumed,MultiTargetCallback.setCapsule,setTask,different,↓reduceIte,idle]

theorem actual_guarded_resume_preserves_complete_current_state_validity
    (cfg : Config) (request : Request) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (actual : MultiTargetMessaging.resumeAck cfg request before = some after) :
    MultiTargetInvariant.Valid cfg after := by
  have ready := MultiTargetMessaging.a_successful_ack_handoff_requires_the_selected_peer_to_be_idle cfg request before after actual
  obtain ⟨cap,stored,answered,different,same⟩ := successful_guarded_resume_is_the_actual_answered_control_update cfg request before after actual
  subst after
  have available := valid_selected_idle_task_is_available_for_guest_execution cfg request.peer before valid ready.1 ready.2.1 ready.2.2
  have noWork := guest_availability_excludes_every_pending_peer_work_record cfg request.peer before valid available
  have foreign := a_foreign_capsule_at_a_guest_source_is_answered_and_returns_to_guest cfg request.peer request.owner before cap valid available (Ne.symm different) stored
  have frame := actual_guarded_resume_keeps_current_storage_and_owning_roots cfg request before _ actual
  have stable := control_frame_preserves_ownership_domain_and_episode_accounting cfg before _ valid frame
  have guards := resumed_owner_keeps_both_directions_of_guard_authorization cfg request.owner request.peer cap before request valid stored answered different ready.2.1
  have currentNoWork : ∀ task, ((resumed request.owner cap before).tasks task).peerWork = none := by
    intro task
    by_cases owner : task = request.owner <;>
      simp only [resumed,MultiTargetCallback.setCapsule,setTask,owner,↓reduceIte,noWork]
  have currentCapsules : ∀ task currentCap, ((resumed request.owner cap before).tasks task).callback = some currentCap →
      currentCap.returnTo = .guest ∧ ∀ waiting, currentCap.mode ≠ .waiting waiting := by
    intro task currentCap callback
    by_cases owner : task = request.owner
    · subst task
      simp only [resumed,MultiTargetCallback.setCapsule,setTask,↓reduceIte,Option.some.injEq] at callback
      subst currentCap
      exact ⟨foreign.2,by intro waiting impossible; cases impossible⟩
    · have isPeer : task = request.peer := by omega
      subst task
      simp only [resumed,MultiTargetCallback.setCapsule,setTask,different,↓reduceIte,ready.2.1] at callback
      cases callback
  have peers := empty_peer_work_and_nonwaiting_guest_capsules_satisfy_peer_continuations cfg _ currentNoWork currentCapsules
  have scheduled : MultiTargetInvariant.scheduler (resumed request.owner cap before) = true := by
    apply List.all_eq_true.mpr
    intro task _member
    by_cases owner : task = request.owner
    · subst task
      simp only [resumed,MultiTargetCallback.setCapsule,setTask,↓reduceIte,runningCap,decide_true]
    · have isPeer : task = request.peer := by omega
      subst task
      simp only [resumed,MultiTargetCallback.setCapsule,setTask,different,↓reduceIte,ready.2.1]
  exact ⟨stable.1,guards,stable.2.1,peers,scheduled,stable.2.2.1,stable.2.2.2⟩

end PerlLocal.MultiTargetResume
