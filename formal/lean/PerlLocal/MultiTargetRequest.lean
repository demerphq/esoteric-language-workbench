import PerlLocal.MultiTargetResume

/-! Atomic publication of both sides of an actual peer request on the current
shared state: a waiting owner and the selected peer's matching work record. -/
namespace PerlLocal.MultiTargetRequest
open MultiTargetFinalization MultiTargetGuestGuards MultiTargetGuestPeers MultiTargetControlFrame
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def requestFor (cfg : Config) (who peer : Fin 2) (cap : Capsule) (before : State) : Request := {
  identity := before.nextRequest,target := cap.target,handle := cfg.handles cap.target
  ticket := cap.control.ticket,owner := who,peer,position := cap.control.next }

def parkedCap (request : Request) (cap : Capsule) : Capsule :=
  { cap with mode := .waiting request,control := { cap.control with paused := true } }

def requested (cfg : Config) (who peer : Fin 2) (cap : Capsule) (before : State) : State :=
  let request := requestFor cfg who peer cap before
  let parked := MultiTargetCallback.setCapsule before who (parkedCap request cap)
  let after := setTask parked peer { parked.tasks peer with peerWork := some { request,stage := .needsPop } }
  { after with selected := peer,nextRequest := before.nextRequest+1 }

structure Admission (cfg : Config) (who peer : Fin 2) (cap : Capsule) (before : State) : Prop where
  associated : MultiTargetCallback.associated cfg before who cap = true
  selected : before.selected = who
  position : cap.control.next = 1
  different : who ≠ peer
  registered : !cap.control.awaitingStart = true
  unpaused : !cap.control.paused = true
  peerIdle : (before.tasks peer).callback = none
  peerNoWork : (before.tasks peer).peerWork = none

theorem successful_peer_request_is_both_sides_of_the_actual_handoff
    (cfg : Config) (who peer : Fin 2) (before after : State)
    (actual : MultiTargetMessaging.requestPeer cfg who peer before = some after) :
    ∃ cap, (before.tasks who).callback = some cap ∧ cap.mode = .running ∧
      Admission cfg who peer cap before ∧ after = requested cfg who peer cap before := by
  unfold MultiTargetMessaging.requestPeer at actual
  simp only [Bind.bind,Option.bind_eq_some_iff] at actual
  obtain ⟨cap,stored,actual⟩ := actual
  cases mode : cap.mode <;> simp only [mode] at actual
  all_goals first | cases actual | skip
  split at actual
  · rename_i accepted
    have checked := accepted
    simp only [Bool.and_eq_true] at checked
    have header := of_decide_eq_true checked.1.1.1.1.2
    cases actual
    exact ⟨cap,stored,mode,
      ⟨checked.1.1.1.1.1,header.1,header.2.1,header.2.2,checked.1.1.1.2,checked.1.1.2,
        Option.isNone_iff_eq_none.mp checked.1.2,Option.isNone_iff_eq_none.mp checked.2⟩,rfl⟩
  · cases actual

theorem absence_of_waiting_capsules_excludes_pending_peer_work
    (cfg : Config) (before : State) (valid : MultiTargetInvariant.Valid cfg before)
    (noWaiting : ∀ task cap request, (before.tasks task).callback = some cap → cap.mode = .waiting request → False) :
    ∀ task, (before.tasks task).peerWork = none := by
  intro task
  cases work : (before.tasks task).peerWork with
  | none => rfl
  | some pending =>
    have forward := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).1 task (every_task_is_in_the_two_task_inventory task)
    simp only [work] at forward
    have matched := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp forward).1).2
    unfold MultiTargetPeerOperation.matchingWaitingRequest at matched
    cases callback : (before.tasks pending.request.owner).callback with
    | none => simp only [callback] at matched; cases matched
    | some cap =>
      simp only [callback] at matched
      cases mode : cap.mode with
      | starting | running | answered request => simp only [mode] at matched; cases matched
      | waiting request => exact False.elim (noWaiting _ cap request callback mode)

theorem admitted_two_task_request_source_has_no_pending_work
    (cfg : Config) (who peer : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (admission : Admission cfg who peer cap before) :
    (∀ task, (before.tasks task).peerWork = none) ∧ cap.returnTo = .guest := by
  have noWaiting : ∀ task current request, (before.tasks task).callback = some current → current.mode = .waiting request → False := by
    intro task current request callback waiting
    by_cases owner : task = who
    · rw [owner,stored] at callback
      have same := Option.some.inj callback
      subst current
      rw [running] at waiting
      cases waiting
    · have isPeer : task = peer := by have different := admission.different; omega
      rw [isPeer,admission.peerIdle] at callback
      cases callback
  have noWork := absence_of_waiting_capsules_excludes_pending_peer_work cfg before valid noWaiting
  refine ⟨noWork,?_⟩
  have reverse := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).2 who (every_task_is_in_the_two_task_inventory who)
  rw [stored] at reverse
  have link := ((Bool.and_eq_true _ _).mp reverse).2
  cases site : cap.returnTo with
  | guest => rfl
  | peer request => simp only [site,noWork] at link; cases link

theorem actual_requested_owner_and_peer_slots_match_the_published_request
    (cfg : Config) (who peer : Fin 2) (cap : Capsule) (before : State)
    (admission : Admission cfg who peer cap before) :
    let request := requestFor cfg who peer cap before
    let after := requested cfg who peer cap before
    (after.tasks who).callback = some (parkedCap request cap) ∧
      (after.tasks peer).callback = none ∧
      (after.tasks peer).peerWork = some { request,stage := .needsPop } ∧
      (after.tasks who).peerWork = (before.tasks who).peerWork ∧ after.selected = peer := by
  simp only [requested,MultiTargetCallback.setCapsule,setTask,admission.different,Ne.symm admission.different,
    ↓reduceIte,admission.peerIdle,and_self]

theorem actual_published_request_matches_the_current_waiting_owner
    (cfg : Config) (who peer : Fin 2) (cap : Capsule) (before : State)
    (admission : Admission cfg who peer cap before) :
    MultiTargetPeerOperation.matchingWaitingRequest cfg (requestFor cfg who peer cap before)
      (requested cfg who peer cap before) = true := by
  have associated := admission.associated
  unfold MultiTargetCallback.associated at associated
  cases active : (before.rows cap.target).active with
  | none => rw [active] at associated; cases associated
  | some ticket =>
    simp only [active,Bool.and_eq_true] at associated
    have facts := of_decide_eq_true associated.1.1
    have slots := actual_requested_owner_and_peer_slots_match_the_published_request cfg who peer cap before admission
    simp only [MultiTargetPeerOperation.matchingWaitingRequest,requestFor,requested,parkedCap,
      MultiTargetCallback.setCapsule,setTask,admission.different,Ne.symm admission.different,↓reduceIte,
      active,facts.1,facts.2.2.1,facts.2.2.2.1,admission.registered,and_self,decide_true,Bool.and_self]
    exact admission.registered

theorem actual_published_request_is_aligned_and_fresh_at_the_waiting_capsule
    (cfg : Config) (who peer : Fin 2) (cap : Capsule) (before : State)
    (admission : Admission cfg who peer cap before) :
    MultiTargetInvariant.requestAligned cfg (requested cfg who peer cap before) who
      (parkedCap (requestFor cfg who peer cap before) cap) (requestFor cfg who peer cap before) = true := by
  exact decide_eq_true ⟨rfl,rfl,rfl,rfl,Ne.symm admission.different,rfl,Nat.lt_succ_self before.nextRequest⟩

theorem actual_parked_owner_keeps_its_complete_capsule_contract
    (cfg : Config) (who peer : Fin 2) (cap : Capsule) (before : State)
    (original : capsuleContract cfg before who cap = true)
    (admission : Admission cfg who peer cap before) :
    capsuleContract cfg (requested cfg who peer cap before) who
      (parkedCap (requestFor cfg who peer cap before) cap) = true := by
  have original := original
  simp only [capsuleContract,Bool.and_eq_true] at original ⊢
  refine ⟨⟨⟨admission.associated,original.1.1.2⟩,?_⟩,?_⟩
  · have structural := of_decide_eq_true original.1.2
    obtain ⟨observer,next,frames,waiting,arguments⟩ := structural
    apply decide_eq_true
    refine ⟨?_,next,frames,waiting,?_⟩
    · simpa only [requested,parkedCap,MultiTargetCallback.setCapsule,setTask,admission.different,Ne.symm admission.different,↓reduceIte] using observer
    · simpa only [parkedCap,admission.position,show (1 : Nat) < 2 from by decide,↓reduceIte] using arguments
  · simp only [parkedCap,Bool.and_eq_true]
    exact ⟨⟨⟨admission.registered,True.intro⟩,decide_eq_true admission.position⟩,
      actual_published_request_is_aligned_and_fresh_at_the_waiting_capsule cfg who peer cap before admission⟩

theorem requested_owner_keeps_both_directions_of_guard_authorization
    (cfg : Config) (who peer : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap)
    (admission : Admission cfg who peer cap before) :
    MultiTargetInvariant.guardsAndCapsules cfg (requested cfg who peer cap before) = true := by
  have contract := actual_parked_owner_keeps_its_complete_capsule_contract cfg who peer cap before
    (valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored) admission
  have slots := actual_requested_owner_and_peer_slots_match_the_published_request cfg who peer cap before admission
  have sameGuard (target : Target) :
      MultiTargetSymmetryValidity.guardContract (requested cfg who peer cap before) target =
        MultiTargetSymmetryValidity.guardContract before target := by
    unfold MultiTargetSymmetryValidity.guardContract
    simp only [requested,MultiTargetCallback.setCapsule,setTask,admission.different,Ne.symm admission.different,↓reduceIte]
    cases active : (before.rows target).active with
    | none => rfl
    | some ticket =>
      by_cases owner : ticket.task = who
      · simp only [owner,admission.different,↓reduceIte,stored,parkedCap]
      · by_cases worker : ticket.task = peer
        · simp only [owner,worker,↓reduceIte,admission.peerIdle]
        · simp only [owner,worker,↓reduceIte]
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro target member
    have old := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.guards).1 target member
    change MultiTargetSymmetryValidity.guardContract (requested cfg who peer cap before) target = true
    exact (sameGuard target).trans old
  · apply List.all_eq_true.mpr
    intro task _member
    by_cases owner : task = who
    · subst task
      rw [slots.1]
      exact contract
    · have isPeer : task = peer := by have different := admission.different; omega
      subst task
      rw [slots.2.1]

theorem actual_peer_request_preserves_complete_current_state_validity
    (cfg : Config) (who peer : Fin 2) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (actual : MultiTargetMessaging.requestPeer cfg who peer before = some after) :
    MultiTargetInvariant.Valid cfg after := by
  obtain ⟨cap,stored,running,admission,same⟩ := successful_peer_request_is_both_sides_of_the_actual_handoff cfg who peer before after actual
  subst after
  have source := admitted_two_task_request_source_has_no_pending_work cfg who peer cap before valid stored running admission
  have slots := actual_requested_owner_and_peer_slots_match_the_published_request cfg who peer cap before admission
  have matched := actual_published_request_matches_the_current_waiting_owner cfg who peer cap before admission
  have frame := actual_peer_request_keeps_current_storage_and_owning_roots cfg who peer before _ actual
  have stable := control_frame_preserves_ownership_domain_and_episode_accounting cfg before _ valid frame
  have guards := requested_owner_keeps_both_directions_of_guard_authorization cfg who peer cap before valid stored admission
  have peers : MultiTargetInvariant.peerContinuations cfg (requested cfg who peer cap before) = true := by
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨?_,?_⟩
    · apply List.all_eq_true.mpr
      intro task _member
      by_cases owner : task = who
      · subst task
        rw [slots.2.2.2.1,source.1 who]
      · have isPeer : task = peer := by have different := admission.different; omega
        subst task
        rw [slots.2.2.1]
        simp only [matched,slots.2.1,Option.isNone_none,Bool.and_true]
        exact decide_eq_true rfl
    · apply List.all_eq_true.mpr
      intro task _member
      by_cases owner : task = who
      · subst task
        rw [slots.1]
        simp only [parkedCap,source.2,requestFor,slots.2.2.1,slots.2.2.2.1,source.1 who,
          decide_true,Option.isNone_none,Bool.and_self]
      · have isPeer : task = peer := by have different := admission.different; omega
        subst task
        rw [slots.2.1]
  have scheduled : MultiTargetInvariant.scheduler (requested cfg who peer cap before) = true := by
    apply List.all_eq_true.mpr
    intro task _member
    by_cases owner : task = who
    · subst task
      rw [slots.1]
      rfl
    · have isPeer : task = peer := by have different := admission.different; omega
      subst task
      rw [slots.2.1]
  exact ⟨stable.1,guards,stable.2.1,peers,scheduled,stable.2.2.1,stable.2.2.2⟩

/-- The exposed observed capability supplies the owner half of request
admission. Availability of a distinct idle peer remains a separate condition. -/
theorem observed_continuation_can_publish_a_valid_actual_peer_request
    (cfg : Config) (target : Target) (who peer : Fin 2) (original current : State)
    (valid : MultiTargetInvariant.Valid cfg current)
    (ready : MultiTargetDefaultGuest.ObservedContinuation cfg target who original current)
    (different : who ≠ peer) (peerIdle : (current.tasks peer).callback = none)
    (peerNoWork : (current.tasks peer).peerWork = none) :
    ∃ after, MultiTargetMessaging.requestPeer cfg who peer current = some after ∧
      MultiTargetInvariant.Valid cfg after ∧ after.selected = peer := by
  obtain ⟨cap,stored,_target,running,position,_ticket,_invocation,_arguments,registered,unpaused,selected,associated⟩ := ready
  let after := requested cfg who peer cap current
  have differentDecision : decide (who ≠ peer) = true := decide_eq_true different
  have actual : MultiTargetMessaging.requestPeer cfg who peer current = some after := by
    simp only [MultiTargetMessaging.requestPeer,stored,Bind.bind,Option.bind_some,running,associated,
      selected,position,different,differentDecision,and_self,true_and,decide_true,registered,unpaused,Bool.not_false,
      peerIdle,peerNoWork,Option.isNone_none,Bool.and_self,↓reduceIte,after,requested,requestFor,parkedCap]
  exact ⟨after,actual,actual_peer_request_preserves_complete_current_state_validity cfg who peer current after valid actual,rfl⟩

/-- Repeated requests after a legitimate reply need only the CURRENT PC-1
capsule; its ticket and the shared frontier need not equal an old entry state. -/
theorem current_valid_running_one_position_capsule_can_request_an_idle_peer
    (cfg : Config) (who peer : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 1) (different : who ≠ peer)
    (peerIdle : (before.tasks peer).callback = none) (peerNoWork : (before.tasks peer).peerWork = none) :
    ∃ after, MultiTargetMessaging.requestPeer cfg who peer before = some after ∧
      MultiTargetInvariant.Valid cfg after ∧ after.selected = peer := by
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have flags := contract.2
  simp only [running,Bool.and_eq_true] at flags
  have schedule := List.all_eq_true.mp valid.scheduler who (every_task_is_in_the_two_task_inventory who)
  simp only [stored,running] at schedule
  have selected := of_decide_eq_true schedule
  have differentDecision : decide (who ≠ peer) = true := decide_eq_true different
  let after := requested cfg who peer cap before
  have actual : MultiTargetMessaging.requestPeer cfg who peer before = some after := by
    simp only [MultiTargetMessaging.requestPeer,stored,Bind.bind,Option.bind_some,running,contract.1.1.1,
      selected,position,differentDecision,true_and,decide_true,flags.1,flags.2,peerIdle,peerNoWork,
      Option.isNone_none,Bool.and_self,↓reduceIte,after,requested,requestFor,parkedCap]
  exact ⟨after,actual,actual_peer_request_preserves_complete_current_state_validity cfg who peer before after valid actual,rfl⟩

end PerlLocal.MultiTargetRequest
