import PerlLocal.MultiTargetPeerPopOwnerKept

/-! Complete actual same-waiting-target peer-pop validity. Source ownership
selects the surviving scalar or independent strong-payload path; neither can
create a second destructor for the parked owner's target. -/
namespace PerlLocal.MultiTargetPeerPopWaitingValid
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetPeerPopWaitingTarget
set_option autoImplicit false

theorem every_actual_waiting_target_peer_pop_is_total_and_completely_valid_without_child_dispatch
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (storedWork : (before.tasks request.peer).peerWork = some { request,stage := .needsPop })
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles request.target))) :
    ∃ after, MultiTargetPeerOperation.pop cfg request before = some after ∧ MultiTargetInvariant.Valid cfg after ∧
      (after.tasks request.peer).callback = none ∧ (after.tasks request.peer).peerWork = some { request,stage := .afterPop } ∧
      after.tasks request.owner = before.tasks request.owner ∧
      MultiTargetPeerOperation.matchingWaitingRequest cfg request after = true ∧
      after.nextTicket = before.nextTicket ∧ after.dispatched = before.dispatched ∧ after.events = before.events := by
  have authority := valid_needs_pop_work_derives_the_actual_waiting_owner_and_idle_peer_authority cfg request before valid storedWork
  have cases := a_waiting_target_reference_uses_either_nonfinal_scalar_or_nonfinal_target_release cfg request remaining cell before valid authority actualPosition loaded
  have total : ∃ after, MultiTargetPeerOperation.pop cfg request before = some after ∧ MultiTargetInvariant.Valid cfg after := by
    rcases cases with shared | ⟨single,rescued⟩
    · obtain ⟨after,actual,closed,_rest⟩ := MultiTargetPeerPopNonfinal.a_peer_pop_with_a_surviving_scalar_alias_is_total_and_completely_valid cfg request remaining cell before valid storedWork selected actualPosition shared
      exact ⟨after,actual,closed⟩
    · obtain ⟨after,actual,closed,_rest⟩ := MultiTargetPeerPopOwnerKept.final_scalar_peer_pop_with_another_strong_owner_is_total_and_completely_valid cfg request remaining cell request.target before valid storedWork selected actualPosition loaded single rescued
      exact ⟨after,actual,closed⟩
  obtain ⟨expected,actual,closed⟩ := total
  obtain ⟨after,operation,shape⟩ := public_peer_pop_of_the_waiting_target_advances_work_without_new_finalizer_dispatch cfg request remaining cell before valid authority selected actualPosition loaded
  have same := Option.some.inj (operation.symm.trans actual)
  subst expected
  exact ⟨after,operation,closed,shape⟩

end PerlLocal.MultiTargetPeerPopWaitingValid
