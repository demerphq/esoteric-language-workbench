import PerlLocal.MultiTargetFreshEntryDomain

/-! Source-composed complete Valid at the actual fresh peer child publication.
Every component is derived from the original valid needsPop state and real
removal, payload and last-ownership facts. No endpoint admission. -/
namespace PerlLocal.MultiTargetPeerChildValidity
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetPeerChildEntry
open MultiTargetFreshEntryOwnership MultiTargetFreshEntryControl MultiTargetFreshEntryPublication MultiTargetFreshEntryDomain
set_option autoImplicit false

theorem original_needs_pop_source_derives_complete_actual_peer_child_entry_validity
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (scalarOne : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (ownerOne : OwnershipCounters.get targetKeys before.owners target = 1) (different : target ≠ request.target)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    MultiTargetInvariant.Valid cfg entered := by
  have inactive := MultiTargetPeerPopWaitingTarget.a_distinct_child_target_has_no_active_guard_at_the_actual_needs_pop_source cfg request target before valid authority different
  have publication := actual_fresh_peer_child_recovers_complete_publication_and_bounded_history cfg request remaining cell target before entered valid inactive actual
  exact ⟨original_needs_pop_ownership_derives_complete_actual_fresh_child_ownership cfg request remaining cell target before entered valid authority selected actualPosition loaded scalarOne ownerOne actual,
    actual_peer_child_entry_preserves_both_directions_of_guard_authorization cfg request remaining cell target before entered valid authority selected loaded different actual,
    actual_fresh_peer_child_preserves_the_complete_current_domain cfg request remaining cell target before entered valid authority selected actualPosition loaded actual,
    actual_fresh_peer_child_preserves_complete_waiting_peer_continuations cfg request remaining cell target before entered valid authority selected loaded different actual,
    actual_fresh_peer_child_owns_the_runnable_scheduler_selection cfg request remaining cell target before entered authority selected actual,
    publication.1,publication.2⟩

theorem distinct_target_last_owner_public_peer_pop_is_total_with_a_completely_valid_actual_child
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (storedWork : (before.tasks request.peer).peerWork = some { request,stage := .needsPop })
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (scalarOne : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (ownerOne : OwnershipCounters.get targetKeys before.owners target = 1) (different : target ≠ request.target) :
    ∃ entered, MultiTargetPeerOperation.pop cfg request before = some entered ∧ MultiTargetInvariant.Valid cfg entered ∧
      (entered.tasks request.peer).callback = some (entryCapsule target (.peer request) (releaseInput cfg request remaining cell target before)) ∧
      (entered.tasks request.peer).peerWork = some { request,stage := .awaitingChild } ∧
      entered.tasks request.owner = before.tasks request.owner ∧
      MultiTargetPeerOperation.matchingWaitingRequest cfg request entered = true ∧
      entered.nextTicket = before.nextTicket+1 ∧
      OwnershipCounters.get cfg.keys entered.holders before.cells.length = 2 ∧
      CellOwners.lookup entered.cells before.cells.length = some (.strong (cfg.handles target)) := by
  have authority := valid_needs_pop_work_derives_the_actual_waiting_owner_and_idle_peer_authority cfg request before valid storedWork
  obtain ⟨entered,pop,actual,capsule,work,owner,matched,frontier,holders,payload,_coherent⟩ :=
    current_distinct_target_last_owner_peer_pop_is_actual_fresh_child_entry cfg request remaining cell target before valid storedWork selected actualPosition loaded scalarOne ownerOne different
  have closed := original_needs_pop_source_derives_complete_actual_peer_child_entry_validity cfg request remaining cell target before entered valid authority selected actualPosition loaded scalarOne ownerOne different actual
  exact ⟨entered,pop,closed,capsule,work,owner,matched,frontier,holders,payload⟩

end PerlLocal.MultiTargetPeerChildValidity
