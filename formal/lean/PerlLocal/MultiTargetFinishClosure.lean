import PerlLocal.MultiTargetFinishPrefix

/-! Closing the shared finish seam. These lemmas derive contracts from the
original valid source and a storage branch's separately derived footprint and
ownership. The consumed intermediate state is never scheduled. -/
namespace PerlLocal.MultiTargetFinishClosure
open MultiTargetFinalization MultiTargetFinishSource MultiTargetFinishPrefix
open MultiTargetGuestGuards MultiTargetGuestPeers MultiTargetGuestDomain
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

theorem consumed_current_state_preserves_all_contexts_and_observer_ids
    (who : Fin 2) (cap : Capsule) (before current : State)
    (footprint : Consumed who cap before current) :
    (∀ task, (current.tasks task).context = (before.tasks task).context) ∧
      (∀ task, (current.tasks task).argumentObserver = (before.tasks task).argumentObserver) := by
  constructor <;> intro task <;> by_cases same : task = who
  · subst task; exact footprint.context
  · rw [footprint.foreignTask task same]
  · subst task; exact footprint.observer
  · rw [footprint.foreignTask task same]

theorem every_current_canonical_child_retains_its_actual_plain_payload
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before) (footprint : Consumed who cap before current)
    (owned : MultiTargetInvariant.Ownership cfg current) :
    ∀ child, child ∈ canonicalRoots current →
      MixedLifetime.noStrongPayload (CellOwners.lookup current.cells child) = true := by
  intro child member
  have root : child ∈ roots current := List.mem_append_left _ member
  have nonzero : OwnershipCounters.occurrences child (roots current) ≠ 0 :=
    fun zero => ((OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero) root
  have positive : 0 < OwnershipCounters.get cfg.keys current.holders child := by rw [owned.counted]; omega
  have occupied := owned.occupied child
  rw [decide_eq_true positive] at occupied
  have originalMember := consumed_prefix_keeps_every_remaining_canonical_child_in_the_source who cap before current footprint child member
  obtain ⟨target,targetMember,childMember⟩ := List.mem_flatMap.mp originalMember
  have original := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original
  have plain := List.all_eq_true.mp (List.all_eq_true.mp original.1.1.1.2 target targetMember) child childMember
  cases loaded : CellOwners.lookup current.cells child with
  | none => rw [loaded] at occupied; cases occupied
  | some value =>
    have source := footprint.subheap child value loaded
    rw [source] at plain
    exact plain

theorem consumed_current_state_preserves_the_complete_domain
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before) (footprint : Consumed who cap before current)
    (owned : MultiTargetInvariant.Ownership cfg current) :
    MultiTargetInvariant.domain cfg current = true := by
  have original := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original ⊢
  have contexts := (consumed_current_state_preserves_all_contexts_and_observer_ids who cap before current footprint).1
  have observers := (consumed_current_state_preserves_all_contexts_and_observer_ids who cap before current footprint).2
  have bounds (observer : Option Nat) : MultiTargetInvariant.observerBound current observer = MultiTargetInvariant.observerBound before observer := by
    cases observer <;> simp only [MultiTargetInvariant.observerBound,footprint.length]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · exact CellArenaLaws.erasure_preserves_all_scalar_admission _ _ _ rfl original.1.1.1.1 footprint.subheap
  · apply List.all_eq_true.mpr
    intro target targetMember
    apply List.all_eq_true.mpr
    intro child childMember
    exact every_current_canonical_child_retains_its_actual_plain_payload cfg who cap before current valid footprint owned child
      (List.mem_flatMap.mpr ⟨target,targetMember,childMember⟩)
  · rw [footprint.readonly]
    apply List.all_eq_true.mpr
    intro cell member
    simpa only [footprint.length] using List.all_eq_true.mp original.1.1.2 cell member
  · apply List.all_eq_true.mpr
    intro task member
    have old := List.all_eq_true.mp original.1.2 task member
    simpa only [contexts,observers,bounds] using old
  · apply List.all_eq_true.mpr
    intro parent member
    apply List.all_eq_true.mpr
    intro child childMember
    have oldParent := consumed_prefix_keeps_every_remaining_parent_root_in_the_source who cap before current footprint parent member
    have oldChild := consumed_prefix_keeps_every_remaining_canonical_child_in_the_source who cap before current footprint child childMember
    exact List.all_eq_true.mp (List.all_eq_true.mp original.2 parent oldParent) child oldChild


theorem foreign_running_source_capsules_have_distinct_guarded_targets
    (cfg : Config) (who other : Fin 2) (cap foreign : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (different : other ≠ who) (stored : (before.tasks other).callback = some foreign) :
    foreign.target ≠ cap.target := by
  intro same
  obtain ⟨ticket,active,owner,_identity,_invocation,_loaded,_readonly⟩ :=
    ready_finish_has_the_actual_guard_and_strong_readonly_invocation cfg who cap before ready
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before other foreign valid stored
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have associated := contract.1.1.1
  simp only [MultiTargetCallback.associated,same,active,Bool.and_eq_true] at associated
  have fields := of_decide_eq_true associated.1.1
  exact different (fields.2.2.1.symm.trans owner)

theorem consumed_current_state_preserves_every_foreign_capsule_contract
    (cfg : Config) (who other : Fin 2) (cap foreign : Capsule) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (footprint : Consumed who cap before current) (owned : MultiTargetInvariant.Ownership cfg current)
    (different : other ≠ who) (stored : (before.tasks other).callback = some foreign) :
    capsuleContract cfg current other foreign = true := by
  have original := valid_source_supplies_each_actual_capsule_contract cfg before other foreign valid stored
  have target := foreign_running_source_capsules_have_distinct_guarded_targets cfg who other cap foreign before valid ready different stored
  obtain ⟨cell,invocation,loaded,_readonly⟩ :=
    current_foreign_invocation_roots_protect_the_actual_strong_payload cfg who other cap foreign before current valid footprint owned different stored
  have associated : MultiTargetCallback.associated cfg current other foreign = true := by
    have source := original
    simp only [capsuleContract,Bool.and_eq_true] at source
    have admitted := source.1.1.1
    unfold MultiTargetCallback.associated at admitted ⊢
    rw [footprint.foreignRow foreign.target target]
    cases active : (before.rows foreign.target).active with
    | none => rw [active] at admitted; cases admitted
    | some ticket =>
      simp only [active,Bool.and_eq_true] at admitted ⊢
      have fields := of_decide_eq_true admitted.1.1
      have sameCell : cell = ticket.argument := Option.some.inj (invocation.symm.trans fields.2.2.2.2.1)
      subst cell
      refine ⟨⟨decide_eq_true ⟨fields.1,fields.2.1,fields.2.2.1,fields.2.2.2.1,fields.2.2.2.2.1,loaded⟩,?_⟩,admitted.2⟩
      simpa only [writable,footprint.readonly] using admitted.1.2
  apply unchanged_capsule_contract_survives_with_current_association cfg before current other foreign original associated
  · rw [footprint.length]; exact Nat.le_refl _
  · rw [footprint.foreignTask other different]
  · exact footprint.nextRequest

theorem consumed_current_state_preserves_the_remaining_guard_contracts
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (footprint : Consumed who cap before current) (owned : MultiTargetInvariant.Ownership cfg current) :
    MultiTargetInvariant.guardsAndCapsules cfg current = true := by
  have original := (Bool.and_eq_true _ _).mp valid.guards
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro target member
    by_cases same : target = cap.target
    · subst target; simp only [footprint.guard]
    · have old := List.all_eq_true.mp original.1 target member
      rw [footprint.foreignRow target same]
      cases active : (before.rows target).active with
      | none => rfl
      | some ticket =>
        simp only [active] at old
        cases stored : (before.tasks ticket.task).callback with
        | none => rw [stored] at old; cases old
        | some foreign =>
          simp only [stored] at old
          have fields := of_decide_eq_true old
          have different : ticket.task ≠ who := by
            intro equal
            have sameSlot : foreign = cap := by
              rw [equal,ready.stored] at stored
              exact (Option.some.inj stored).symm
            exact same (fields.1.symm.trans (congrArg Capsule.target sameSlot))
          simpa only [footprint.foreignTask ticket.task different,stored,footprint.dispatched] using old
  · apply List.all_eq_true.mpr
    intro task _member
    by_cases same : task = who
    · subst task; simp only [footprint.callback]
    · have slot : (current.tasks task).callback = (before.tasks task).callback := congrArg MultiTargetFinalization.Task.callback (footprint.foreignTask task same)
      rw [slot]
      cases stored : (before.tasks task).callback with
      | none => rfl
      | some foreign =>
        exact consumed_current_state_preserves_every_foreign_capsule_contract cfg who task cap foreign before current valid ready footprint owned same stored


theorem actual_return_keeps_all_capsule_context_observer_and_selection_fields
    (who : Fin 2) (cap : Capsule) (current : State) :
    (∀ task, ((returnedState who cap current).tasks task).callback = (current.tasks task).callback) ∧
      (∀ task, ((returnedState who cap current).tasks task).context = (current.tasks task).context) ∧
      (∀ task, ((returnedState who cap current).tasks task).argumentObserver = (current.tasks task).argumentObserver) ∧
      (returnedState who cap current).readonly = current.readonly ∧
      (returnedState who cap current).nextRequest = current.nextRequest ∧
      (returnedState who cap current).selected = current.selected ∧
      (returnedState who cap current).dispatched = current.dispatched ∧
      (returnedState who cap current).nextTicket = current.nextTicket := by
  have taskFields (task : Fin 2) :
      ((returnedState who cap current).tasks task).callback = (current.tasks task).callback ∧
      ((returnedState who cap current).tasks task).context = (current.tasks task).context ∧
      ((returnedState who cap current).tasks task).argumentObserver = (current.tasks task).argumentObserver := by
    cases site : cap.returnTo <;> by_cases same : task = who <;>
      simp only [returnedState,site,setTask,same,↓reduceIte,and_self]
  refine ⟨fun task => (taskFields task).1,fun task => (taskFields task).2.1,fun task => (taskFields task).2.2,?_,?_,?_,?_,?_⟩
  all_goals cases site : cap.returnTo <;> simp only [returnedState,site,setTask]

theorem actual_return_preserves_derived_guard_and_domain_contracts
    (cfg : Config) (who : Fin 2) (cap : Capsule) (current : State)
    (guards : MultiTargetInvariant.guardsAndCapsules cfg current = true)
    (domain : MultiTargetInvariant.domain cfg current = true) :
    MultiTargetInvariant.guardsAndCapsules cfg (returnedState who cap current) = true ∧
      MultiTargetInvariant.domain cfg (returnedState who cap current) = true := by
  let after := returnedState who cap current
  obtain ⟨cells,_holders,_owners,rows,taskRoots⟩ := consumed_return_preserves_current_storage_and_every_owning_root who cap current
  obtain ⟨callbacks,contexts,observers,readonly,requests,_selected,dispatched,_frontier⟩ :=
    actual_return_keeps_all_capsule_context_observer_and_selection_fields who cap current
  have associated (task : Fin 2) (foreign : Capsule) : MultiTargetCallback.associated cfg after task foreign = MultiTargetCallback.associated cfg current task foreign := by
    simp only [MultiTargetCallback.associated,after,rows,cells,writable,readonly]
  have bounds (observer : Option Nat) : MultiTargetInvariant.observerBound after observer = MultiTargetInvariant.observerBound current observer := by
    cases observer <;> simp only [MultiTargetInvariant.observerBound,after,cells]
  have aligned (task : Fin 2) (foreign : Capsule) (request : Request) :
      MultiTargetInvariant.requestAligned cfg after task foreign request = MultiTargetInvariant.requestAligned cfg current task foreign request := by
    simp only [MultiTargetInvariant.requestAligned,after,requests]
  constructor
  · simpa only [MultiTargetInvariant.guardsAndCapsules,after,rows,callbacks,dispatched,associated,bounds,observers,aligned] using guards
  · simpa only [MultiTargetInvariant.domain,after,cells,rows,readonly,contexts,observers,taskRoots,bounds] using domain

theorem consumed_return_preserves_current_scheduler
    (who : Fin 2) (cap : Capsule) (before current : State)
    (valid : MultiTargetInvariant.scheduler before = true) (footprint : Consumed who cap before current) :
    MultiTargetInvariant.scheduler (returnedState who cap current) = true := by
  obtain ⟨callbacks,_contexts,_observers,_readonly,_requests,selected,_dispatched,_frontier⟩ :=
    actual_return_keeps_all_capsule_context_observer_and_selection_fields who cap current
  apply List.all_eq_true.mpr
  intro task member
  by_cases same : task = who
  · subst task
    simp only [callbacks,footprint.callback]
  · have old := List.all_eq_true.mp valid task member
    simpa only [callbacks,selected,footprint.selected,footprint.foreignTask task same] using old


theorem consumed_return_keeps_each_foreign_task_exact
    (who other : Fin 2) (cap : Capsule) (before current : State)
    (footprint : Consumed who cap before current) (different : other ≠ who) :
    (returnedState who cap current).tasks other = before.tasks other := by
  cases site : cap.returnTo <;> simp only [returnedState,site,setTask,different,↓reduceIte,footprint.foreignTask other different]

theorem consumed_return_preserves_each_original_waiting_request_match
    (cfg : Config) (who : Fin 2) (cap : Capsule) (request : Request) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (footprint : Consumed who cap before current)
    (matched : MultiTargetPeerOperation.matchingWaitingRequest cfg request before = true) :
    MultiTargetPeerOperation.matchingWaitingRequest cfg request (returnedState who cap current) = true := by
  cases stored : (before.tasks request.owner).callback with
  | none => simp only [MultiTargetPeerOperation.matchingWaitingRequest,stored] at matched; cases matched
  | some owner =>
    have waiting := MultiTargetReply.actual_request_matching_identifies_the_exact_stored_waiting_capsule cfg request owner before stored matched
    have different : request.owner ≠ who := by
      intro same
      rw [same,ready.stored] at stored
      have sameCap := Option.some.inj stored
      rw [← sameCap,ready.running] at waiting
      cases waiting
    have source := matched
    simp only [MultiTargetPeerOperation.matchingWaitingRequest,stored,waiting] at source
    cases active : (before.rows request.target).active with
    | none => rw [active] at source; cases source
    | some ticket =>
      simp only [active,Bool.and_eq_true] at source
      have fields := of_decide_eq_true source.1.1
      have target : request.target ≠ cap.target := by
        rw [← fields.2.2.1]
        exact foreign_running_source_capsules_have_distinct_guarded_targets cfg who request.owner cap owner before valid ready different stored
      have rows := (consumed_return_preserves_current_storage_and_every_owning_root who cap current).2.2.2.1
      simpa only [MultiTargetPeerOperation.matchingWaitingRequest,
        consumed_return_keeps_each_foreign_task_exact who request.owner cap before current footprint different,
        rows,footprint.foreignRow request.target target] using matched

theorem consumed_return_keeps_peer_request_links_and_empty_work_tests
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before current : State)
    (footprint : Consumed who cap before current) (authority : Authority cfg who cap before) :
    (∀ task request,
      (match ((returnedState who cap current).tasks task).peerWork with
        | none => false | some work => decide (work.request = request)) =
      (match (before.tasks task).peerWork with
        | none => false | some work => decide (work.request = request))) ∧
      (∀ task, ((returnedState who cap current).tasks task).peerWork.isNone = (before.tasks task).peerWork.isNone) := by
  have ownLinks (request : Request) :
      (match ((returnedState who cap current).tasks who).peerWork with
        | none => false | some work => decide (work.request = request)) =
      (match (before.tasks who).peerWork with
        | none => false | some work => decide (work.request = request)) := by
    cases site : cap.returnTo with
    | guest =>
      simp only [Authority,site] at authority
      simp only [returnedState,site,footprint.peerWork,authority]
    | peer saved =>
      simp only [Authority,site] at authority
      simp only [returnedState,site,setTask,↓reduceIte,authority.2.2.2.2,Option.isNone_some]
  have ownEmpty : ((returnedState who cap current).tasks who).peerWork.isNone = (before.tasks who).peerWork.isNone := by
    cases site : cap.returnTo with
    | guest => simp only [returnedState,site,footprint.peerWork]
    | peer saved =>
      simp only [Authority,site] at authority
      simp only [returnedState,site,setTask,↓reduceIte,authority.2.2.2.2,Option.isNone_some]
  constructor
  · intro task request
    by_cases same : task = who
    · subst task; exact ownLinks request
    · rw [consumed_return_keeps_each_foreign_task_exact who task cap before current footprint same]
  · intro task
    by_cases same : task = who
    · subst task; exact ownEmpty
    · rw [consumed_return_keeps_each_foreign_task_exact who task cap before current footprint same]

theorem consumed_return_restores_complete_current_peer_continuations
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (footprint : Consumed who cap before current) :
    MultiTargetInvariant.peerContinuations cfg (returnedState who cap current) = true := by
  let after := returnedState who cap current
  have authority := actual_running_child_supplies_its_saved_return_authority cfg who cap before valid ready
  have returned := actual_consumed_current_state_returns_without_historical_storage cfg who cap before current valid ready footprint
  have idle : ((returnedState who cap current).tasks who).callback = none := MultiTargetCallbackLaws.an_actual_return_handoff_keeps_the_current_task_without_a_callback cfg who cap current after returned
  have links := consumed_return_keeps_peer_request_links_and_empty_work_tests cfg who cap before current footprint authority
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro task member
    by_cases same : task = who
    · subst task
      cases site : cap.returnTo with
      | guest =>
        simp only [Authority,site] at authority
        simp only [after,returnedState,site,footprint.peerWork,authority]
      | peer request =>
        have handoff := MultiTargetCallbackLaws.a_child_return_consumes_actual_waiting_peer_work_and_preserves_the_owner cfg who cap request current after site returned
        have actualMatch : MultiTargetPeerOperation.matchingWaitingRequest cfg request after = true := by
          simpa only [MultiTargetPeerOperation.matchingWaitingRequest,handoff.2.2.2.2.2.1,handoff.2.2.2.2.2.2.1] using handoff.1
        have actualWork : ((returnedState who cap current).tasks who).peerWork = some { request,stage := .afterPop } := handoff.2.2.2.2.1
        simp only [actualWork,MultiTargetInvariant.peerWorkForward,Bool.and_eq_true]
        exact ⟨⟨decide_eq_true handoff.2.1.symm,actualMatch⟩,by rw [idle]; rfl⟩
    · have old := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).1 task member
      have other : after.tasks task = before.tasks task := consumed_return_keeps_each_foreign_task_exact who task cap before current footprint same
      rw [other]
      cases work : (before.tasks task).peerWork with
      | none => rfl
      | some pending =>
        simp only [work,Bool.and_eq_true] at old ⊢
        refine ⟨⟨old.1.1,consumed_return_preserves_each_original_waiting_request_match cfg who cap pending.request before current valid ready footprint old.1.2⟩,?_⟩
        cases stage : pending.stage <;> simpa only [stage,other] using old.2
  · apply List.all_eq_true.mpr
    intro task member
    by_cases same : task = who
    · subst task; simp only [idle]
    · have old := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).2 task member
      have other : after.tasks task = before.tasks task := consumed_return_keeps_each_foreign_task_exact who task cap before current footprint same
      rw [other]
      cases stored : (before.tasks task).callback with
      | none => rfl
      | some foreign =>
        simp only [stored,Bool.and_eq_true] at old ⊢
        refine ⟨?_,old.2⟩
        cases mode : foreign.mode with
        | starting | running => simp only [mode]
        | waiting request =>
          apply (links.1 request.peer request).trans
          have saved := old.1
          simp only [mode] at saved
          cases work : (before.tasks request.peer).peerWork with
          | none => rw [work] at saved; cases saved
          | some pending =>
            rw [work] at saved
            exact decide_eq_true (of_decide_eq_true saved)
        | answered request => simpa only [mode,after,links.2 request.peer] using old.1


theorem derived_consumed_storage_closes_to_complete_current_validity
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (footprint : Consumed who cap before current) (owned : MultiTargetInvariant.Ownership cfg current) :
    MultiTargetCallback.completeReturn cfg who cap current = some (returnedState who cap current) ∧
      MultiTargetInvariant.Valid cfg (returnedState who cap current) := by
  have guards := consumed_current_state_preserves_the_remaining_guard_contracts cfg who cap before current valid ready footprint owned
  have domain := consumed_current_state_preserves_the_complete_domain cfg who cap before current valid footprint owned
  have closed := actual_return_preserves_derived_guard_and_domain_contracts cfg who cap current guards domain
  have fields := actual_return_keeps_all_capsule_context_observer_and_selection_fields who cap current
  have history : (returnedState who cap current).dispatched.Pairwise (fun first second => first ≠ second) ∧
      ∀ ticket, ticket ∈ (returnedState who cap current).dispatched → ticket < (returnedState who cap current).nextTicket := by
    rw [fields.2.2.2.2.2.2.1,fields.2.2.2.2.2.2.2,footprint.dispatched,footprint.nextTicket]
    exact valid.history
  exact ⟨actual_consumed_current_state_returns_without_historical_storage cfg who cap before current valid ready footprint,
    consumed_return_preserves_derived_prefix_ownership cfg who cap current owned,closed.1,closed.2,
    consumed_return_restores_complete_current_peer_continuations cfg who cap before current valid ready footprint,
    consumed_return_preserves_current_scheduler who cap before current valid.scheduler footprint,
    consumed_return_recovers_complete_episode_publication cfg who cap before current valid ready footprint,history⟩

end PerlLocal.MultiTargetFinishClosure
