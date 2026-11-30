import PerlLocal.MultiTargetGuestOwnership

/-! Guest availability excludes outstanding peer work in this two-task
scheduler. An answered foreign callback may remain parked with its request. -/
namespace PerlLocal.MultiTargetGuestPeers
open MultiTargetFinalization MultiTargetSingletonPop MultiTargetSingletonEntryOwnership
open MultiTargetSingletonInitialBody MultiTargetSingletonRetirement
set_option autoImplicit false

theorem every_task_is_in_the_two_task_inventory (task : Fin 2) :
    task ∈ ([0,1] : List (Fin 2)) := by
  have possibilities : task = 0 ∨ task = 1 := by omega
  rcases possibilities with zero | one
  · rw [zero]; exact List.mem_cons_self
  · rw [one]; exact List.mem_cons_of_mem _ List.mem_cons_self

theorem guest_availability_excludes_every_waiting_owner
    (cfg : Config) (who : Fin 2) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (owner : Fin 2) (cap : Capsule) (request : Request)
    (callback : (before.tasks owner).callback = some cap)
    (waiting : cap.mode = .waiting request) : False := by
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have idle := Option.isNone_iff_eq_none.mp accepted.1.1.1.1.2
  have peerIdle := Option.isNone_iff_eq_none.mp accepted.1.1.1.2
  have different : owner ≠ who := by
    intro same
    rw [same,idle] at callback
    cases callback
  have guards := (Bool.and_eq_true _ _).mp valid.guards
  have capsule := List.all_eq_true.mp guards.2 owner (every_task_is_in_the_two_task_inventory owner)
  rw [callback] at capsule
  have modeContract := ((Bool.and_eq_true _ _).mp capsule).2
  rw [waiting] at modeContract
  have aligned := ((Bool.and_eq_true _ _).mp modeContract).2
  have requestFacts := of_decide_eq_true aligned
  have differentPeer : request.peer ≠ owner := requestFacts.2.2.2.2.1
  have isSelectedPeer : request.peer = who := by omega
  have reverse := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).2 owner (every_task_is_in_the_two_task_inventory owner)
  rw [callback] at reverse
  have link := ((Bool.and_eq_true _ _).mp reverse).1
  simp only [waiting,isSelectedPeer,peerIdle] at link
  cases link

theorem guest_availability_excludes_every_pending_peer_work_record
    (cfg : Config) (who : Fin 2) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true) :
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
      | waiting request => exact False.elim (guest_availability_excludes_every_waiting_owner cfg who before valid available _ cap request callback mode)

theorem a_foreign_capsule_at_a_guest_source_is_answered_and_returns_to_guest
    (cfg : Config) (who peer : Fin 2) (before : State) (cap : Capsule)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (different : peer ≠ who) (callback : (before.tasks peer).callback = some cap) :
    (∃ request, cap.mode = .answered request) ∧ cap.returnTo = .guest := by
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have selected := of_decide_eq_true accepted.1.1.1.1.1
  have scheduled := List.all_eq_true.mp valid.scheduler peer (every_task_is_in_the_two_task_inventory peer)
  simp only [callback] at scheduled
  refine ⟨?_,?_⟩
  · cases mode : cap.mode with
    | starting | running =>
      simp only [mode] at scheduled
      have ownsSelection := of_decide_eq_true scheduled
      exact False.elim (different (ownsSelection.symm.trans selected))
    | waiting request => exact False.elim (guest_availability_excludes_every_waiting_owner cfg who before valid available peer cap request callback mode)
    | answered request => exact ⟨request,rfl⟩
  · have reverse := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).2 peer (every_task_is_in_the_two_task_inventory peer)
    rw [callback] at reverse
    have link := ((Bool.and_eq_true _ _).mp reverse).2
    cases site : cap.returnTo with
    | guest => rfl
    | peer request =>
      simp only [site,guest_availability_excludes_every_pending_peer_work_record cfg who before valid available peer] at link
      cases link

theorem every_actual_guest_phase_keeps_all_peer_work_slots_empty
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    ∀ task, ((MultiTargetGuestControl.stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).tasks task).peerWork = none := by
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have selected := of_decide_eq_true accepted.1.1.1.1.1
  have sourceSelected : (releasePrefix cfg who remaining outgoing before).selected = who := selected
  have noWork := guest_availability_excludes_every_pending_peer_work_record cfg who before valid available
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest _ entered actual
  have framed := MultiTargetGuestControl.each_guest_phase_keeps_the_other_row_and_unselected_tasks cfg who before remaining outgoing entered children drained phase selected actual cleanup
  intro task
  by_cases own : task = who
  · subst task
    have entryPeer : (entered.tasks who).peerWork = none := by
      have preserved := footprint.selectedPeerWork
      simpa only [releasePrefix,debtInput,setTask,selected,↓reduceIte,noWork] using preserved
    cases phase with
    | entered | registered | observed | cleared =>
      simpa only [MultiTargetGuestControl.stateAt,cleared,clearStage,observed,registered,
        MultiTargetCallback.setCapsule,setTask,sourceSelected,↓reduceIte] using entryPeer
    | returned =>
      obtain ⟨cells,holders,same⟩ := (cleanup rfl).nonstorage
      simpa only [MultiTargetGuestControl.stateAt,retireAndReturn,same,canonicalInput,invocationPrefix,
        cleared,clearStage,observed,registered,MultiTargetCallback.setCapsule,setRow,setTask,sourceSelected,↓reduceIte] using entryPeer
  · rw [framed.2 task own]
    exact noWork task

theorem every_actual_guest_phase_has_only_guest_returning_nonwaiting_capsules
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    ∀ task cap, ((MultiTargetGuestControl.stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).tasks task).callback = some cap →
      cap.returnTo = .guest ∧ ∀ request, cap.mode ≠ .waiting request := by
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have selected := of_decide_eq_true accepted.1.1.1.1.1
  have sourceSelected : (releasePrefix cfg who remaining outgoing before).selected = who := selected
  have framed := MultiTargetGuestControl.each_guest_phase_keeps_the_other_row_and_unselected_tasks cfg who before remaining outgoing entered children drained phase selected actual cleanup
  have stored := (actual_entry_stores_its_exact_ticket_and_capsule cfg .first .guest _ entered actual).2
  rw [sourceSelected] at stored
  intro task cap callback
  by_cases own : task = who
  · subst task
    cases phase with
    | entered =>
      have same := Option.some.inj (stored.symm.trans callback)
      subst cap
      exact ⟨rfl,by intro request impossible; cases impossible⟩
    | registered | observed | cleared =>
      simp only [MultiTargetGuestControl.stateAt,cleared,clearStage,observed,registered,
        MultiTargetCallback.setCapsule,setTask,sourceSelected,↓reduceIte,Option.some.injEq] at callback
      subst cap
      exact ⟨rfl,by intro request impossible; cases impossible⟩
    | returned =>
      simp only [MultiTargetGuestControl.stateAt,retireAndReturn,setTask,sourceSelected,↓reduceIte] at callback
      cases callback
  · rw [framed.2 task own] at callback
    obtain ⟨⟨request,answered⟩,guest⟩ := a_foreign_capsule_at_a_guest_source_is_answered_and_returns_to_guest cfg who task before cap valid available own callback
    refine ⟨guest,?_⟩
    intro other impossible
    rw [answered] at impossible
    cases impossible

theorem empty_peer_work_and_nonwaiting_guest_capsules_satisfy_peer_continuations
    (cfg : Config) (current : State)
    (noWork : ∀ task, (current.tasks task).peerWork = none)
    (capsules : ∀ task cap, (current.tasks task).callback = some cap →
      cap.returnTo = .guest ∧ ∀ request, cap.mode ≠ .waiting request) :
    MultiTargetInvariant.peerContinuations cfg current = true := by
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro task _member
    simp only [noWork]
  · apply List.all_eq_true.mpr
    intro task _member
    cases callback : (current.tasks task).callback with
    | none => rfl
    | some cap =>
      have allowed := capsules task cap callback
      cases mode : cap.mode with
      | waiting request => exact False.elim (allowed.2 request mode)
      | starting | running | answered request =>
        simp only [mode,allowed.1,noWork,Option.isNone_none,Bool.and_self]

theorem every_actual_guest_phase_preserves_peer_continuations
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    MultiTargetInvariant.peerContinuations cfg (MultiTargetGuestControl.stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) = true :=
  empty_peer_work_and_nonwaiting_guest_capsules_satisfy_peer_continuations cfg _
    (every_actual_guest_phase_keeps_all_peer_work_slots_empty cfg who before remaining outgoing entered children drained phase valid available actual cleanup)
    (every_actual_guest_phase_has_only_guest_returning_nonwaiting_capsules cfg who before remaining outgoing entered children drained phase valid available actual cleanup)

end PerlLocal.MultiTargetGuestPeers
