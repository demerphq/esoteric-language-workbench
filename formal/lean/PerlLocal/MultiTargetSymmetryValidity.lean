import PerlLocal.MultiTargetSymmetryFinish

/-! Whole validity under logical target renaming. Active-row enumeration may
be permuted, but dispatch and return chronology are never reordered. -/
namespace PerlLocal.MultiTargetSymmetryValidity
open MultiTargetFinalization MultiTargetSymmetry MultiTargetSymmetryEntry MultiTargetSymmetryCallback
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

theorem request_alignment_is_invariant_under_logical_target_swap
    (cfg : Config) (before : State) (who : Fin 2) (cap : Capsule) (request : Request) :
    MultiTargetInvariant.requestAligned (swapConfig cfg) (swapState before) who (swapCapsule cap) (swapRequest request) =
      MultiTargetInvariant.requestAligned cfg before who cap request := by
  simp only [MultiTargetInvariant.requestAligned,swapState,swapCapsule,swapRequest,swapConfig,
    swapping_target_names_twice_is_identity,swapped_target_equality_is_exact]

theorem entire_capsule_contract_is_invariant_under_logical_target_swap
    (cfg : Config) (before : State) (who : Fin 2) (cap : Capsule) :
    MultiTargetGuestGuards.capsuleContract (swapConfig cfg) (swapState before) who (swapCapsule cap) =
      MultiTargetGuestGuards.capsuleContract cfg before who cap := by
  unfold MultiTargetGuestGuards.capsuleContract
  rw [current_capsule_association_is_invariant_under_target_swap]
  have control : (swapCapsule cap).control = cap.control := rfl
  have mode : (swapCapsule cap).mode = swapMode cap.mode := rfl
  have observer : ((swapState before).tasks who).argumentObserver = (before.tasks who).argumentObserver := rfl
  have bound : MultiTargetInvariant.observerBound (swapState before) cap.control.weakArgument = MultiTargetInvariant.observerBound before cap.control.weakArgument := rfl
  rw [control,observer,bound,mode]
  cases capMode : cap.mode with
  | starting | running => rfl
  | waiting request | answered request => simp only [swapMode,request_alignment_is_invariant_under_logical_target_swap]

def guardContract (before : State) (target : Target) : Bool :=
  match (before.rows target).active with
  | none => true
  | some ticket => match (before.tasks ticket.task).callback with
    | none => false
    | some cap => decide (cap.target = target ∧ cap.control.ticket = ticket.identity ∧
        cap.control.task = ticket.task ∧ ticket.identity ∈ before.dispatched)

theorem each_row_guard_contract_is_invariant_under_logical_target_swap
    (before : State) (target : Target) :
    guardContract (swapState before) (swapTarget target) = guardContract before target := by
  unfold guardContract
  simp only [swapState,swapping_target_names_twice_is_identity]
  cases active : (before.rows target).active with
  | none => rfl
  | some ticket =>
    cases callback : (before.tasks ticket.task).callback with
    | none => simp only [swapTask,callback,Option.map_none]
    | some cap => simp only [swapTask,callback,Option.map_some,swapCapsule,swapped_target_equality_is_exact]

theorem complete_guards_and_capsules_are_invariant_under_logical_target_swap
    (cfg : Config) (before : State) :
    MultiTargetInvariant.guardsAndCapsules (swapConfig cfg) (swapState before) =
      MultiTargetInvariant.guardsAndCapsules cfg before := by
  have forward : ([Target.first,.second].all (guardContract (swapState before))) =
      ([Target.first,.second].all (guardContract before)) := by
    have first := each_row_guard_contract_is_invariant_under_logical_target_swap before .second
    have second := each_row_guard_contract_is_invariant_under_logical_target_swap before .first
    simp only [swapTarget] at first second
    simp only [List.all_cons,List.all_nil,Bool.and_true,first,second]
    exact Bool.and_comm _ _
  have backward (who : Fin 2) :
      (match ((swapState before).tasks who).callback with
        | none => true
        | some cap => MultiTargetGuestGuards.capsuleContract (swapConfig cfg) (swapState before) who cap) =
      (match (before.tasks who).callback with
        | none => true
        | some cap => MultiTargetGuestGuards.capsuleContract cfg before who cap) := by
    have slot : ((swapState before).tasks who).callback = (before.tasks who).callback.map swapCapsule := rfl
    rw [slot]
    cases callback : (before.tasks who).callback with
    | none => rfl
    | some cap => simp only [Option.map_some,entire_capsule_contract_is_invariant_under_logical_target_swap]
  change (([Target.first,.second].all (guardContract (swapState before))) &&
      (([0,1] : List (Fin 2)).all fun who => match ((swapState before).tasks who).callback with
        | none => true | some cap => MultiTargetGuestGuards.capsuleContract (swapConfig cfg) (swapState before) who cap)) =
    (([Target.first,.second].all (guardContract before)) &&
      (([0,1] : List (Fin 2)).all fun who => match (before.tasks who).callback with
        | none => true | some cap => MultiTargetGuestGuards.capsuleContract cfg before who cap))
  rw [forward]
  simp only [List.all_cons,List.all_nil,Bool.and_true,backward]

theorem swapped_return_site_equality_is_exact (left right : ReturnSite) :
    swapReturnSite left = swapReturnSite right ↔ left = right := by
  constructor
  · intro same
    have restored := congrArg swapReturnSite same
    simpa only [swapping_return_sites_twice_is_identity] using restored
  · intro same; exact congrArg swapReturnSite same

def peerWorkContract (cfg : Config) (before : State) (who : Fin 2) : Bool :=
  match (before.tasks who).peerWork with
  | none => true
  | some work => decide (work.request.peer = who) && MultiTargetPeerOperation.matchingWaitingRequest cfg work.request before &&
      match work.stage with
      | .needsPop | .afterPop => (before.tasks who).callback.isNone
      | .awaitingChild => match (before.tasks who).callback with
        | none => false
        | some child => decide (child.returnTo = .peer work.request ∧ child.target ≠ work.request.target)

theorem actual_peer_work_contract_is_invariant_under_logical_target_swap
    (cfg : Config) (before : State) (who : Fin 2) :
    peerWorkContract (swapConfig cfg) (swapState before) who = peerWorkContract cfg before who := by
  have slot : ((swapState before).tasks who).peerWork = (before.tasks who).peerWork.map swapPeerWork := rfl
  unfold peerWorkContract
  rw [slot]
  cases work : (before.tasks who).peerWork with
  | none => rfl
  | some pending =>
    simp only [Option.map_some]
    have request : (swapPeerWork pending).request = swapRequest pending.request := rfl
    have stage : (swapPeerWork pending).stage = pending.stage := rfl
    rw [request,stage,actual_waiting_request_matching_is_invariant_under_target_swap]
    have peer : (swapRequest pending.request).peer = pending.request.peer := rfl
    rw [peer]
    have callbackSlot : ((swapState before).tasks who).callback = (before.tasks who).callback.map swapCapsule := rfl
    cases pending.stage with
    | needsPop | afterPop =>
      rw [callbackSlot]
      cases callback : (before.tasks who).callback <;> rfl
    | awaitingChild =>
      rw [callbackSlot]
      cases callback : (before.tasks who).callback with
      | none => rfl
      | some child =>
        have siteEquality := swapped_return_site_equality_is_exact child.returnTo (.peer pending.request)
        change (swapReturnSite child.returnTo = .peer (swapRequest pending.request) ↔ child.returnTo = .peer pending.request) at siteEquality
        simp only [Option.map_some,swapCapsule,siteEquality]
        have target : (swapRequest pending.request).target = swapTarget pending.request.target := rfl
        simp only [target,ne_eq,swapped_target_equality_is_exact]

def peerReturnContract (before : State) (who : Fin 2) (cap : Capsule) : Bool :=
  (match cap.mode with
    | .waiting request => match (before.tasks request.peer).peerWork with
      | none => false | some work => decide (work.request = request)
    | .answered request => (before.tasks request.peer).peerWork.isNone
    | _ => true) &&
  (match cap.returnTo with
    | .guest => (before.tasks who).peerWork.isNone
    | .peer request => match (before.tasks who).peerWork with
      | none => false
      | some work => decide (work.request = request ∧ work.stage = .awaitingChild ∧ request.peer = who))

theorem actual_peer_return_contract_is_invariant_under_logical_target_swap
    (before : State) (who : Fin 2) (cap : Capsule) :
    peerReturnContract (swapState before) who (swapCapsule cap) = peerReturnContract before who cap := by
  unfold peerReturnContract
  congr 1
  · have mode : (swapCapsule cap).mode = swapMode cap.mode := rfl
    rw [mode]
    cases capMode : cap.mode with
    | starting | running => rfl
    | answered request =>
      simp only [swapMode,swapState,swapTask,swapRequest]
      cases work : (before.tasks request.peer).peerWork <;> rfl
    | waiting request =>
      simp only [swapMode,swapState,swapTask,swapRequest]
      cases work : (before.tasks request.peer).peerWork with
      | none => rfl
      | some pending =>
        have equality := swapped_request_equality_is_exact pending.request request
        simp only [swapRequest] at equality
        simp only [Option.map_some,swapPeerWork,swapRequest,equality]
  · have site : (swapCapsule cap).returnTo = swapReturnSite cap.returnTo := rfl
    rw [site]
    cases returnSite : cap.returnTo with
    | guest =>
      simp only [swapReturnSite,swapState,swapTask]
      cases work : (before.tasks who).peerWork <;> rfl
    | peer request =>
      simp only [swapReturnSite,swapState,swapTask]
      cases work : (before.tasks who).peerWork with
      | none => rfl
      | some pending =>
        have equality := swapped_request_equality_is_exact pending.request request
        simp only [swapRequest] at equality
        simp only [Option.map_some,swapPeerWork,swapRequest,equality]

theorem complete_peer_continuations_are_invariant_under_logical_target_swap
    (cfg : Config) (before : State) :
    MultiTargetInvariant.peerContinuations (swapConfig cfg) (swapState before) = MultiTargetInvariant.peerContinuations cfg before := by
  have backward (who : Fin 2) :
      (match ((swapState before).tasks who).callback with
        | none => true | some cap => peerReturnContract (swapState before) who cap) =
      (match (before.tasks who).callback with
        | none => true | some cap => peerReturnContract before who cap) := by
    have slot : ((swapState before).tasks who).callback = (before.tasks who).callback.map swapCapsule := rfl
    rw [slot]
    cases callback : (before.tasks who).callback with
    | none => rfl
    | some cap => simp only [Option.map_some,actual_peer_return_contract_is_invariant_under_logical_target_swap]
  change ((([0,1] : List (Fin 2)).all (peerWorkContract (swapConfig cfg) (swapState before))) &&
      (([0,1] : List (Fin 2)).all fun who => match ((swapState before).tasks who).callback with
        | none => true | some cap => peerReturnContract (swapState before) who cap)) =
    ((([0,1] : List (Fin 2)).all (peerWorkContract cfg before)) &&
      (([0,1] : List (Fin 2)).all fun who => match (before.tasks who).callback with
        | none => true | some cap => peerReturnContract before who cap))
  simp only [List.all_cons,List.all_nil,Bool.and_true,actual_peer_work_contract_is_invariant_under_logical_target_swap,backward]

theorem scheduler_selection_is_invariant_under_logical_target_swap (before : State) :
    MultiTargetInvariant.scheduler (swapState before) = MultiTargetInvariant.scheduler before := by
  have eachTask (who : Fin 2) :
      (match ((swapState before).tasks who).callback with
        | none => true
        | some cap => match cap.mode with
          | .starting | .running => decide ((swapState before).selected = who)
          | _ => true) =
      (match (before.tasks who).callback with
        | none => true
        | some cap => match cap.mode with
          | .starting | .running => decide (before.selected = who)
          | _ => true) := by
    have slot : ((swapState before).tasks who).callback = (before.tasks who).callback.map swapCapsule := rfl
    rw [slot]
    cases callback : (before.tasks who).callback with
    | none => rfl
    | some cap =>
      simp only [Option.map_some,swapCapsule]
      cases cap.mode <;> rfl
  change (([0,1] : List (Fin 2)).all fun who => match ((swapState before).tasks who).callback with
    | none => true
    | some cap => match cap.mode with
      | .starting | .running => decide ((swapState before).selected = who)
      | _ => true) = _
  simp only [List.all_cons,List.all_nil,Bool.and_true,eachTask,MultiTargetInvariant.scheduler]
  rfl

theorem canonical_inventory_permutation_preserves_membership (before : State) (child : Nat) :
    child ∈ MultiTargetGuestDomain.canonicalRoots (swapState before) ↔
      child ∈ MultiTargetGuestDomain.canonicalRoots before := by
  simp only [MultiTargetGuestDomain.canonicalRoots,swapState,swapTarget,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.mem_append]
  exact Or.comm

theorem complete_domain_is_preserved_by_logical_target_swap
    (cfg : Config) (before : State) (original : MultiTargetInvariant.domain cfg before = true) :
    MultiTargetInvariant.domain (swapConfig cfg) (swapState before) = true := by
  have original := original
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original ⊢
  refine ⟨⟨⟨⟨?_,?_⟩,original.1.1.2⟩,?_⟩,?_⟩
  · apply CellArenaLaws.payload_lookups_imply_all_cells before.cells _ rfl
    intro cell value present
    have admitted := CellArenaLaws.all_cells_implies_payload_lookup before.cells _ original.1.1.1.1 cell value present
    cases value with
    | undef | text text | weak handle => rfl
    | strong handle =>
      change (MultiTargetFinalization.resolve (swapConfig cfg) handle).isSome = true
      rw [relabeled_full_handle_resolution_keeps_physical_identity]
      cases resolved : MultiTargetFinalization.resolve cfg handle with
      | none => simp only [resolved] at admitted; cases admitted
      | some target => rfl
  · apply List.all_eq_true.mpr
    intro target _member
    exact List.all_eq_true.mp original.1.1.1.2 (swapTarget target)
      (by cases target <;> first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self)
  · apply List.all_eq_true.mpr
    intro who member
    have task := List.all_eq_true.mp original.1.2 who member
    simp only [Bool.and_eq_true] at task ⊢
    refine ⟨⟨⟨⟨task.1.1.1.1,task.1.1.1.2⟩,task.1.1.2⟩,?_⟩,task.2⟩
    change (MultiTargetFinalization.resolve (swapConfig cfg) (before.tasks who).context.object).isNone = true
    rw [relabeled_full_handle_resolution_keeps_physical_identity]
    cases resolved : MultiTargetFinalization.resolve cfg (before.tasks who).context.object with
    | none => rfl
    | some target => rw [resolved] at task; cases task.1.2
  · apply List.all_eq_true.mpr
    intro parent member
    have parentRoots : MultiTargetGuestDomain.parentRoots (swapState before) = MultiTargetGuestDomain.parentRoots before := by
      simp only [MultiTargetGuestDomain.parentRoots,swapState,swapping_task_tags_keeps_its_exact_owning_roots]
    change parent ∈ MultiTargetGuestDomain.parentRoots (swapState before) at member
    rw [parentRoots] at member
    apply List.all_eq_true.mpr
    intro child childMember
    have originalChild := (canonical_inventory_permutation_preserves_membership before child).mp childMember
    exact List.all_eq_true.mp (List.all_eq_true.mp original.2 parent member) child originalChild

theorem logical_row_swap_only_permutes_the_episode_inventory (before : State) :
    (MultiTargetInvariant.episodeIdentities (swapState before)).Perm (MultiTargetInvariant.episodeIdentities before) := by
  simp only [MultiTargetInvariant.episodeIdentities,swapState,swapTarget,List.filterMap_cons,List.filterMap_nil,
    List.map_map,Function.comp_def,swapReturn]
  cases first : (before.rows .first).active <;> cases second : (before.rows .second).active <;>
    simp only [Option.map_none,Option.map_some,List.nil_append,List.cons_append] <;>
    first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _

theorem unique_complete_episode_publication_survives_logical_target_swap
    (before : State) (original : MultiTargetInvariant.publication before = true) :
    MultiTargetInvariant.publication (swapState before) = true := by
  have original := original
  simp only [MultiTargetInvariant.publication,Bool.and_eq_true] at original ⊢
  have permutation := logical_row_swap_only_permutes_the_episode_inventory before
  have unique := permutation.symm.pairwise (of_decide_eq_true original.1.1) (fun different => Ne.symm different)
  have counted : (MultiTargetInvariant.episodeIdentities (swapState before)).length = (swapState before).dispatched.length :=
    permutation.length_eq.trans (of_decide_eq_true original.1.2)
  refine ⟨⟨decide_eq_true unique,decide_eq_true counted⟩,?_⟩
  apply List.all_eq_true.mpr
  intro identity member
  exact List.all_eq_true.mp original.2 identity (permutation.mem_iff.mp member)

/-- Every Valid field survives logical renaming. Only active-row inventory
enumeration is permuted; chronological dispatch and return lists keep order. -/
theorem complete_validity_is_preserved_by_logical_target_swap
    (cfg : Config) (before : State) (valid : MultiTargetInvariant.Valid cfg before) :
    MultiTargetInvariant.Valid (swapConfig cfg) (swapState before) :=
  ⟨logical_target_relabeling_preserves_complete_storage_ownership cfg before valid.ownership,
    (complete_guards_and_capsules_are_invariant_under_logical_target_swap cfg before).trans valid.guards,
    complete_domain_is_preserved_by_logical_target_swap cfg before valid.domain,
    (complete_peer_continuations_are_invariant_under_logical_target_swap cfg before).trans valid.peers,
    (scheduler_selection_is_invariant_under_logical_target_swap before).trans valid.scheduler,
    unique_complete_episode_publication_survives_logical_target_swap before valid.publication,
    valid.history⟩

end PerlLocal.MultiTargetSymmetryValidity
