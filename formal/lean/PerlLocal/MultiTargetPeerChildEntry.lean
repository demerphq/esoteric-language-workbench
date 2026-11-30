import PerlLocal.MultiTargetPeerPopPlain

/-! The real last-holder / last-owner peer-pop path installs a distinct target
child with the actual saved peer return site. The release debt is internal. -/
namespace PerlLocal.MultiTargetPeerChildEntry
open MultiTargetFinalization MultiTargetPeerPopSource
set_option autoImplicit false

def releaseInput (cfg : Config) (request : Request) (remaining : List (Option Nat))
    (cell : Nat) (target : Target) (before : State) : State :=
  { dequeued request remaining before with
    cells := before.cells.set cell none
    holders := Views.erase before.holders (cfg.keys.key cell)
    owners := Views.erase before.owners (targetKeys.key target) }

theorem idle_live_target_entry_is_total_for_the_actual_supplied_return_site
    (cfg : Config) (target : Target) (site : ReturnSite) (before : State)
    (idle : (before.tasks before.selected).callback = none)
    (inactive : (before.rows target).active = none) (alive : (before.rows target).live = true) :
    ∃ after, beginEpisode cfg target site before = some after := by
  simp only [beginEpisode,idle,inactive,Option.isSome_none,Bool.false_or,Bool.false_eq_true,↓reduceIte,
    fresh,acquireValue,admitted_full_handles_resolve_to_their_own_target_rows,Bind.bind,Option.bind_some,alive,↓reduceIte]
  exact ⟨_,rfl⟩

theorem actual_peer_last_holder_and_last_owner_release_enters_its_supplied_child
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before : State)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (owners : OwnershipCounters.get targetKeys before.owners target = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (inactive : (before.rows target).active = none) :
    dropCell cfg (.peer request) cell (dequeued request remaining before) =
      beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) := by
  simp only [dropCell,CellArenaLaws.kernel,HolderDetach.release,dequeued,setTask,OwnershipCounters.release,count,owners,
    loaded,Bind.bind,Option.bind_some,Option.map_some,↓reduceIte,dispatch,ReferentDispatch.release,
    admitted_full_handles_resolve_to_their_own_target_rows,inactive,Option.isSome_none,Bool.false_eq_true,releaseInput]

theorem actual_peer_child_release_input_has_a_coherent_arena_at_the_original_frontier
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target))) :
    CellArenaLaws.Coherent cfg.keys (releaseInput cfg request remaining cell target before).cells
      (releaseInput cfg request remaining cell target before).holders ∧
      (releaseInput cfg request remaining cell target before).cells.length = before.cells.length := by
  have kernel := MultiTargetFinishDetach.actual_last_invocation_holder_has_the_actual_tombstoned_kernel_result cfg cell (cfg.handles target) before count loaded
  exact ⟨CellArenaLaws.successful_release_preserves_occupancy cfg.keys before.holders before.cells cell _ valid.ownership.occupied kernel,List.length_set⟩

theorem current_distinct_target_last_owner_peer_pop_is_actual_fresh_child_entry
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (storedWork : (before.tasks request.peer).peerWork = some { request,stage := .needsPop })
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (owners : OwnershipCounters.get targetKeys before.owners target = 1) (different : target ≠ request.target) :
    ∃ entered,
      MultiTargetPeerOperation.pop cfg request before = some entered ∧
      beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered ∧
      (entered.tasks request.peer).callback = some (entryCapsule target (.peer request) (releaseInput cfg request remaining cell target before)) ∧
      (entered.tasks request.peer).peerWork = some { request,stage := .awaitingChild } ∧
      entered.tasks request.owner = before.tasks request.owner ∧
      MultiTargetPeerOperation.matchingWaitingRequest cfg request entered = true ∧
      entered.nextTicket = before.nextTicket+1 ∧
      OwnershipCounters.get cfg.keys entered.holders before.cells.length = 2 ∧
      CellOwners.lookup entered.cells before.cells.length = some (.strong (cfg.handles target)) ∧
      CellArenaLaws.Coherent cfg.keys entered.cells entered.holders := by
  have authority := valid_needs_pop_work_derives_the_actual_waiting_owner_and_idle_peer_authority cfg request before valid storedWork
  have inactive := MultiTargetPeerPopWaitingTarget.a_distinct_child_target_has_no_active_guard_at_the_actual_needs_pop_source cfg request target before valid authority different
  let source := releaseInput cfg request remaining cell target before
  have sourceSelected : source.selected = request.peer := selected
  have idle : (source.tasks source.selected).callback = none := by
    simpa only [sourceSelected,source,releaseInput,dequeued,setTask,selected,↓reduceIte] using authority.idle
  have alive : (source.rows target).live = true := by
    change (before.rows target).live = true
    rw [valid.ownership.live]
    have positive : 0 < CellOwners.cellCount (cfg.handles target) before.cells := by rw [← valid.ownership.objects,owners]; decide
    exact decide_eq_true (Or.inl positive)
  obtain ⟨entered,actualEntry⟩ := idle_live_target_entry_is_total_for_the_actual_supplied_return_site cfg target (.peer request) source idle inactive alive
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) source entered actualEntry
  have capsule := (MultiTargetSingletonEntryOwnership.actual_entry_stores_its_exact_ticket_and_capsule cfg target (.peer request) source entered actualEntry).2
  have stored : (entered.tasks request.peer).callback = some (entryCapsule target (.peer request) source) := by simpa only [sourceSelected] using capsule
  have actualDrop := actual_peer_last_holder_and_last_owner_release_enters_its_supplied_child cfg request remaining cell target before count owners loaded inactive
  have operation := actual_needs_pop_decomposes_at_its_real_dequeued_scalar_release cfg request remaining cell before authority selected actualPosition
  rw [actualDrop,actualEntry] at operation
  simp only [Option.bind_some,stored,Option.isSome_some,↓reduceIte] at operation
  have peerWork : (entered.tasks request.peer).peerWork = some { request,stage := .awaitingChild } := by
    have retained := footprint.selectedPeerWork
    simpa only [sourceSelected,source,releaseInput,dequeued,setTask,selected,↓reduceIte] using retained
  have ownerTask : entered.tasks request.owner = before.tasks request.owner := by
    have retained := footprint.otherTasks request.owner (by rw [sourceSelected]; exact Ne.symm authority.different)
    simpa only [source,releaseInput,dequeued,setTask,Ne.symm authority.different,↓reduceIte] using retained
  have ownerRow : entered.rows request.target = before.rows request.target := by
    exact footprint.otherRows request.target (Ne.symm different)
  have matched : MultiTargetPeerOperation.matchingWaitingRequest cfg request entered = true := by
    simpa only [MultiTargetPeerOperation.matchingWaitingRequest,ownerTask,ownerRow] using authority.matched
  have coherent := (actual_peer_child_release_input_has_a_coherent_arena_at_the_original_frontier cfg request remaining cell target before valid count loaded).1
  have fresh := MultiTargetSingletonEntryOwnership.actual_entry_derives_two_holders_for_its_fresh_invocation cfg target (.peer request) source entered coherent actualEntry
  have frontier : source.cells.length = before.cells.length := List.length_set
  refine ⟨entered,operation,actualEntry,stored,peerWork,ownerTask,matched,footprint.frontier,?_,?_,?_⟩
  · simpa only [frontier] using fresh.1
  · simpa only [frontier] using fresh.2.1
  · exact MultiTargetSingletonEntryOwnership.actual_entry_keeps_scalar_arena_coherence cfg target (.peer request) source entered coherent actualEntry

end PerlLocal.MultiTargetPeerChildEntry
