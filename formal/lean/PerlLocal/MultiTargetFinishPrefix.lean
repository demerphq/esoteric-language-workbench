import PerlLocal.MultiTargetFinishSource

/-! A consumed finish current is internal: guard removal precedes return
publication. It is not a scheduler or suspension boundary. Storage branches
must derive this footprint and ownership; neither is assumed for public finish. -/
namespace PerlLocal.MultiTargetFinishPrefix
open MultiTargetFinalization MultiTargetFinishSource MultiTargetGuestPeers
set_option autoImplicit false

structure Consumed (who : Fin 2) (cap : Capsule) (before current : State) : Prop where
  subheap : CellArenaLaws.Subheap before.cells current.cells
  length : current.cells.length = before.cells.length
  readonly : current.readonly = before.readonly
  callback : (current.tasks who).callback = none
  guard : (current.rows cap.target).active = none
  foreignTask : ∀ task, task ≠ who → current.tasks task = before.tasks task
  foreignRow : ∀ target, target ≠ cap.target → current.rows target = before.rows target
  binding : (current.tasks who).binding = (before.tasks who).binding
  context : (current.tasks who).context = (before.tasks who).context
  observer : (current.tasks who).argumentObserver = (before.tasks who).argumentObserver
  peerWork : (current.tasks who).peerWork = (before.tasks who).peerWork
  canonical : (current.rows cap.target).canonical = (before.rows cap.target).canonical ∨
    (current.rows cap.target).canonical = none
  selected : current.selected = before.selected
  nextTicket : current.nextTicket = before.nextTicket
  nextRequest : current.nextRequest = before.nextRequest
  dispatched : current.dispatched = before.dispatched
  returned : current.returned = before.returned
  events : current.events = before.events

theorem consumed_prefix_preserves_every_actual_peer_work_record
    (who : Fin 2) (cap : Capsule) (before current : State)
    (footprint : Consumed who cap before current) (task : Fin 2) :
    (current.tasks task).peerWork = (before.tasks task).peerWork := by
  by_cases same : task = who
  · subst task; exact footprint.peerWork
  · rw [footprint.foreignTask task same]

theorem consumed_prefix_keeps_every_remaining_parent_root_in_the_source
    (who : Fin 2) (cap : Capsule) (before current : State)
    (footprint : Consumed who cap before current) :
    ∀ cell, cell ∈ MultiTargetGuestDomain.parentRoots current →
      cell ∈ MultiTargetGuestDomain.parentRoots before := by
  intro cell member
  obtain ⟨task,inTasks,inRoots⟩ := List.mem_flatMap.mp member
  apply List.mem_flatMap.mpr
  refine ⟨task,inTasks,?_⟩
  by_cases same : task = who
  · subst task
    simp only [MultiTargetFinalization.Task.roots,footprint.callback,Option.toList_none,
      List.flatMap_nil,List.append_nil,footprint.binding,footprint.context] at inRoots
    simp only [MultiTargetFinalization.Task.roots,List.mem_cons,List.mem_append] at inRoots ⊢
    rcases inRoots with binding | context
    · exact Or.inl binding
    · exact Or.inr (Or.inl context)
  · rw [footprint.foreignTask task same] at inRoots
    exact inRoots

theorem consumed_prefix_keeps_every_remaining_canonical_child_in_the_source
    (who : Fin 2) (cap : Capsule) (before current : State)
    (footprint : Consumed who cap before current) :
    ∀ cell, cell ∈ MultiTargetGuestDomain.canonicalRoots current →
      cell ∈ MultiTargetGuestDomain.canonicalRoots before := by
  intro cell member
  obtain ⟨target,inTargets,inChildren⟩ := List.mem_flatMap.mp member
  apply List.mem_flatMap.mpr
  refine ⟨target,inTargets,?_⟩
  by_cases same : target = cap.target
  · subst target
    rcases footprint.canonical with kept | removed
    · rw [kept] at inChildren; exact inChildren
    · rw [removed] at inChildren; cases inChildren
  · rw [footprint.foreignRow target same] at inChildren
    exact inChildren

theorem current_foreign_invocation_roots_protect_the_actual_strong_payload
    (cfg : Config) (who other : Fin 2) (cap foreign : Capsule) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before) (footprint : Consumed who cap before current)
    (owned : MultiTargetInvariant.Ownership cfg current) (different : other ≠ who)
    (stored : (before.tasks other).callback = some foreign) :
    ∃ cell, foreign.control.invocation = some cell ∧
      CellOwners.lookup current.cells cell = some (.strong (cfg.handles foreign.target)) ∧
      writable current cell = false := by
  have contract := MultiTargetGuestGuards.valid_source_supplies_each_actual_capsule_contract cfg before other foreign valid stored
  simp only [MultiTargetGuestGuards.capsuleContract,Bool.and_eq_true] at contract
  have associated := contract.1.1.1
  unfold MultiTargetCallback.associated at associated
  cases active : (before.rows foreign.target).active with
  | none => rw [active] at associated; cases associated
  | some ticket =>
    simp only [active,Bool.and_eq_true] at associated
    have facts := of_decide_eq_true associated.1.1
    have sourceLoaded := facts.2.2.2.2.2
    have actualStored : (current.tasks other).callback = some foreign := by rw [footprint.foreignTask other different,stored]
    have holders := actual_invocation_root_supplies_at_least_one_holder cfg other foreign ticket.argument current owned actualStored facts.2.2.2.2.1
    have occupied := owned.occupied ticket.argument
    have positive : 0 < OwnershipCounters.get cfg.keys current.holders ticket.argument := by omega
    rw [decide_eq_true positive] at occupied
    cases loaded : CellOwners.lookup current.cells ticket.argument with
    | none => rw [loaded] at occupied; cases occupied
    | some value =>
      have original := footprint.subheap ticket.argument value loaded
      rw [sourceLoaded] at original
      cases original
      refine ⟨ticket.argument,facts.2.2.2.2.1,loaded,?_⟩
      simpa only [writable,footprint.readonly,Bool.not_eq_true'] using associated.1.2


/-- Authority is extracted while the actual running child still occupies its
slot. Matching includes the owner's actual guard and full saved request. -/
def Authority (cfg : Config) (who : Fin 2) (cap : Capsule) (state : State) : Prop :=
  match cap.returnTo with
  | .guest => (state.tasks who).peerWork = none
  | .peer request => request.peer = who ∧ who ≠ request.owner ∧ request.target ≠ cap.target ∧
      MultiTargetPeerOperation.matchingWaitingRequest cfg request state = true ∧
      (state.tasks who).peerWork = some { request,stage := .awaitingChild }

theorem actual_running_child_supplies_its_saved_return_authority
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before) :
    Authority cfg who cap before := by
  have reverse := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).2 who (every_task_is_in_the_two_task_inventory who)
  simp only [ready.stored,Bool.and_eq_true] at reverse
  cases site : cap.returnTo with
  | guest =>
    have empty := reverse.2
    simp only [site] at empty
    simpa only [Authority,site] using Option.isNone_iff_eq_none.mp empty
  | peer request =>
    have link := reverse.2
    simp only [site] at link
    cases saved : (before.tasks who).peerWork with
    | none => rw [saved] at link; cases link
    | some work =>
      simp only [saved] at link
      have facts := of_decide_eq_true link
      have forward := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).1 who (every_task_is_in_the_two_task_inventory who)
      simp only [saved,Bool.and_eq_true] at forward
      have matched : MultiTargetPeerOperation.matchingWaitingRequest cfg request before = true := by
        rw [← facts.1]; exact forward.1.2
      have distinct : who ≠ request.owner := by
        intro same
        have impossible := matched
        simp only [MultiTargetPeerOperation.matchingWaitingRequest,← same,ready.stored,ready.running] at impossible
        cases impossible
      have target := forward.2
      simp only [facts.2.1,ready.stored] at target
      have targets := of_decide_eq_true target
      have exactWork : work = { request,stage := .awaitingChild } := by
        cases work
        simp_all only [PeerWork.mk.injEq]
      simp only [Authority,site]
      exact ⟨facts.2.2,distinct,Ne.symm (by simpa only [facts.1] using targets.2),matched,by rw [saved,exactWork]⟩

theorem consumed_current_state_retains_the_actual_saved_return_authority
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before current : State)
    (footprint : Consumed who cap before current) (authority : Authority cfg who cap before) :
    Authority cfg who cap current := by
  cases site : cap.returnTo with
  | guest => simpa only [Authority,site,footprint.peerWork] using authority
  | peer request =>
    simp only [Authority,site] at authority ⊢
    refine ⟨authority.1,authority.2.1,authority.2.2.1,?_,?_⟩
    · simpa only [MultiTargetPeerOperation.matchingWaitingRequest,
        footprint.foreignTask request.owner (Ne.symm authority.2.1),
        footprint.foreignRow request.target authority.2.2.1] using authority.2.2.2.1
    · rw [footprint.peerWork]; exact authority.2.2.2.2

def returnedState (who : Fin 2) (cap : Capsule) (current : State) : State :=
  let completed := { current with returned := current.returned ++ [(cap.target,cap.control.ticket,who)] }
  match cap.returnTo with
  | .guest => completed
  | .peer request => setTask completed who { current.tasks who with peerWork := some { request,stage := .afterPop } }

theorem saved_return_authority_makes_actual_complete_return_total
    (cfg : Config) (who : Fin 2) (cap : Capsule) (current : State)
    (idle : (current.tasks who).callback = none) (unguarded : (current.rows cap.target).active = none)
    (authority : Authority cfg who cap current) :
    MultiTargetCallback.completeReturn cfg who cap current = some (returnedState who cap current) := by
  simp only [MultiTargetCallback.completeReturn,idle,unguarded,Option.isSome_none,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  cases site : cap.returnTo with
  | guest =>
    simp only [Authority,site] at authority
    simp only [site,authority,Option.isNone_none,↓reduceIte,returnedState]
  | peer request =>
    simp only [Authority,site] at authority
    have allowed : (MultiTargetPeerOperation.matchingWaitingRequest cfg request current &&
        decide (request.peer = who ∧ who ≠ request.owner)) = true := by
      exact (Bool.and_eq_true _ _).mpr ⟨authority.2.2.2.1,decide_eq_true ⟨authority.1,authority.2.1⟩⟩
    simp only [site,allowed,↓reduceIte,authority.2.2.2.2,Bind.bind,Option.bind_some,returnedState,idle,and_self,↓reduceIte]

theorem actual_consumed_current_state_returns_without_historical_storage
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (footprint : Consumed who cap before current) :
    MultiTargetCallback.completeReturn cfg who cap current = some (returnedState who cap current) := by
  apply saved_return_authority_makes_actual_complete_return_total cfg who cap current footprint.callback footprint.guard
  exact consumed_current_state_retains_the_actual_saved_return_authority cfg who cap before current footprint
    (actual_running_child_supplies_its_saved_return_authority cfg who cap before valid ready)


theorem consumed_guard_removal_leaves_exactly_one_ticket_debt
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before current : State)
    (ready : Ready cfg who cap before) (footprint : Consumed who cap before current) :
    (MultiTargetInvariant.episodeIdentities current ++ [cap.control.ticket]).Perm
      (MultiTargetInvariant.episodeIdentities before) := by
  obtain ⟨ticket,active,_task,identity,_invocation,_loaded,_readonly⟩ :=
    ready_finish_has_the_actual_guard_and_strong_readonly_invocation cfg who cap before ready
  cases target : cap.target with
  | first =>
    have ownBefore : (before.rows .first).active = some ticket := by simpa only [target] using active
    have ownAfter : (current.rows .first).active = none := by simpa only [target] using footprint.guard
    have other : current.rows .second = before.rows .second := footprint.foreignRow .second (by simp only [target,ne_eq,reduceCtorEq,not_false_eq_true])
    simp only [MultiTargetInvariant.episodeIdentities,List.filterMap_cons,List.filterMap_nil,
      ownBefore,ownAfter,other,Option.map_some,Option.map_none,footprint.returned,identity]
    cases second : (before.rows .second).active <;>
      simp only [second,Option.map_none,Option.map_some,List.nil_append,List.append_assoc,List.cons_append,List.append_nil]
    · exact List.perm_append_comm
    · rename_i otherTicket
      exact List.perm_append_comm (l₁ := otherTicket.identity :: before.returned.map (fun entry => entry.2.1)) (l₂ := [cap.control.ticket])
  | second =>
    have ownBefore : (before.rows .second).active = some ticket := by simpa only [target] using active
    have ownAfter : (current.rows .second).active = none := by simpa only [target] using footprint.guard
    have other : current.rows .first = before.rows .first := footprint.foreignRow .first (by simp only [target,ne_eq,reduceCtorEq,not_false_eq_true])
    simp only [MultiTargetInvariant.episodeIdentities,List.filterMap_cons,List.filterMap_nil,
      ownBefore,ownAfter,other,Option.map_some,Option.map_none,footprint.returned,identity]
    cases first : (before.rows .first).active <;>
      simp only [first,Option.map_none,Option.map_some,List.nil_append,List.append_assoc,List.cons_append,List.append_nil]
    · exact List.perm_append_comm
    · exact List.Perm.cons _ List.perm_append_comm

theorem actual_return_publishes_precisely_the_consumed_ticket
    (who : Fin 2) (cap : Capsule) (current : State) :
    MultiTargetInvariant.episodeIdentities (returnedState who cap current) =
      MultiTargetInvariant.episodeIdentities current ++ [cap.control.ticket] := by
  cases site : cap.returnTo <;>
    simp only [returnedState,site,setTask,MultiTargetInvariant.episodeIdentities,
      List.map_append,List.map_cons,List.map_nil,List.append_assoc]

theorem consumed_return_recovers_complete_episode_publication
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before current : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (footprint : Consumed who cap before current) :
    MultiTargetInvariant.publication (returnedState who cap current) = true := by
  have inventory := (consumed_guard_removal_leaves_exactly_one_ticket_debt cfg who cap before current ready footprint).symm
  rw [← actual_return_publishes_precisely_the_consumed_ticket who cap current] at inventory
  have publication := valid.publication
  simp only [MultiTargetInvariant.publication,Bool.and_eq_true] at publication ⊢
  have dispatched : (returnedState who cap current).dispatched = before.dispatched := by
    cases site : cap.returnTo <;> simp only [returnedState,site,setTask,footprint.dispatched]
  refine ⟨⟨decide_eq_true (inventory.pairwise (of_decide_eq_true publication.1.1) (fun distinct => Ne.symm distinct)),?_⟩,?_⟩
  · rw [inventory.length_eq.symm,dispatched]
    exact publication.1.2
  · rw [← inventory.all_eq,dispatched]
    exact publication.2

theorem consumed_return_preserves_current_storage_and_every_owning_root
    (who : Fin 2) (cap : Capsule) (current : State) :
    (returnedState who cap current).cells = current.cells ∧
      (returnedState who cap current).holders = current.holders ∧
      (returnedState who cap current).owners = current.owners ∧
      (returnedState who cap current).rows = current.rows ∧
      (∀ task, ((returnedState who cap current).tasks task).roots = (current.tasks task).roots) := by
  have taskRoots (task : Fin 2) : ((returnedState who cap current).tasks task).roots = (current.tasks task).roots := by
    cases site : cap.returnTo <;> by_cases same : task = who <;>
      simp only [returnedState,site,setTask,same,↓reduceIte,MultiTargetFinalization.Task.roots]
  refine ⟨?_,?_,?_,?_,taskRoots⟩
  all_goals cases site : cap.returnTo <;> simp only [returnedState,site,setTask]

theorem consumed_return_preserves_derived_prefix_ownership
    (cfg : Config) (who : Fin 2) (cap : Capsule) (current : State)
    (owned : MultiTargetInvariant.Ownership cfg current) :
    MultiTargetInvariant.Ownership cfg (returnedState who cap current) := by
  obtain ⟨cells,holders,owners,rows,taskRoots⟩ := consumed_return_preserves_current_storage_and_every_owning_root who cap current
  have roots : MultiTargetFinalization.roots (returnedState who cap current) = MultiTargetFinalization.roots current := by
    simp only [MultiTargetFinalization.roots,rows,taskRoots]
  exact ⟨by intro cell; rw [holders,roots]; exact owned.counted cell,
    by rw [cells,holders]; exact owned.occupied,
    by intro target; rw [cells,owners]; exact owned.objects target,
    by intro target; rw [cells,rows]; exact owned.live target,
    by intro target; rw [rows]; exact owned.canonical target⟩

end PerlLocal.MultiTargetFinishPrefix
