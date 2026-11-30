import PerlLocal.MultiTargetPeerChildValidity
import PerlLocal.MultiTargetPeerPopHole

/-! Exhaustive public peer-pop validity. Original source admission and an
actual removable position derive totality for all admitted raw payload cases;
successful public pops preserve complete Valid without endpoint premises. -/
namespace PerlLocal.MultiTargetPeerPopValidity
open MultiTargetFinalization MultiTargetPeerPopSource
set_option autoImplicit false

theorem a_valid_loaded_strong_scalar_identifies_one_actual_full_handle_target
    (cfg : Config) (cell : Nat) (handle : WeakSlots.Handle) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (loaded : CellOwners.lookup before.cells cell = some (.strong handle)) :
    ∃ target, handle = cfg.handles target := by
  have domain := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at domain
  have admitted := CellArenaLaws.all_cells_implies_payload_lookup before.cells _ domain.1.1.1.1 cell (.strong handle) loaded
  change (MultiTargetFinalization.resolve cfg handle).isSome = true at admitted
  by_cases first : handle = cfg.handles .first
  · exact ⟨.first,first⟩
  · by_cases second : handle = cfg.handles .second
    · exact ⟨.second,second⟩
    · simp only [MultiTargetFinalization.resolve,first,second,↓reduceIte] at admitted
      cases admitted

theorem selected_valid_needs_pop_with_an_actual_position_has_a_successful_completely_valid_public_pop
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (removed : Option Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (storedWork : (before.tasks request.peer).peerWork = some { request,stage := .needsPop })
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,removed)) :
    ∃ after, MultiTargetPeerOperation.pop cfg request before = some after ∧ MultiTargetInvariant.Valid cfg after := by
  have authority := valid_needs_pop_work_derives_the_actual_waiting_owner_and_idle_peer_authority cfg request before valid storedWork
  cases removed with
  | none =>
    obtain ⟨actual,closed⟩ := MultiTargetPeerPopHole.popping_an_actual_peer_hole_is_total_and_completely_valid cfg request remaining before valid storedWork selected actualPosition
    exact ⟨_,actual,closed⟩
  | some cell =>
    have positive := actual_needs_pop_position_supplies_a_positive_scalar_holder_count cfg request remaining cell before valid authority actualPosition
    by_cases shared : 2 ≤ OwnershipCounters.get cfg.keys before.holders cell
    · obtain ⟨after,actual,closed,_rest⟩ := MultiTargetPeerPopNonfinal.a_peer_pop_with_a_surviving_scalar_alias_is_total_and_completely_valid cfg request remaining cell before valid storedWork selected actualPosition shared
      exact ⟨after,actual,closed⟩
    · have single : OwnershipCounters.get cfg.keys before.holders cell = 1 := by omega
      have occupied := valid.ownership.occupied cell
      rw [decide_eq_true positive] at occupied
      cases loaded : CellOwners.lookup before.cells cell with
      | none => rw [loaded] at occupied; cases occupied
      | some value =>
        have plainCase (plain : MixedLifetime.noStrongPayload (some value) = true) :
            ∃ after, MultiTargetPeerOperation.pop cfg request before = some after ∧ MultiTargetInvariant.Valid cfg after := by
          obtain ⟨after,actual,closed,_rest⟩ := MultiTargetPeerPopPlain.final_plain_or_weak_peer_pop_is_total_and_completely_valid_without_object_owner_changes cfg request remaining cell value before valid storedWork selected actualPosition loaded plain single
          exact ⟨after,actual,closed⟩
        cases value with
        | undef | text text | weak handle => exact plainCase rfl
        | strong handle =>
          obtain ⟨target,sameHandle⟩ := a_valid_loaded_strong_scalar_identifies_one_actual_full_handle_target cfg cell handle before valid loaded
          subst handle
          have actualOwners := MultiTargetFinishSource.occupied_strong_scalar_has_a_positive_actual_payload_owner_count before.cells cell (cfg.handles target) loaded
          have owners : 1 ≤ OwnershipCounters.get targetKeys before.owners target := by rw [valid.ownership.objects]; omega
          by_cases rescued : 2 ≤ OwnershipCounters.get targetKeys before.owners target
          · obtain ⟨after,actual,closed,_rest⟩ := MultiTargetPeerPopOwnerKept.final_scalar_peer_pop_with_another_strong_owner_is_total_and_completely_valid cfg request remaining cell target before valid storedWork selected actualPosition loaded single rescued
            exact ⟨after,actual,closed⟩
          · have lastOwner : OwnershipCounters.get targetKeys before.owners target = 1 := by omega
            have different : target ≠ request.target := by
              intro same
              subst target
              have remainingOwner := MultiTargetPeerPopWaitingTarget.a_final_peer_scalar_for_the_waiting_target_has_an_independent_surviving_payload_owner cfg request cell before valid authority loaded single
              omega
            obtain ⟨after,actual,closed,_rest⟩ := MultiTargetPeerChildValidity.distinct_target_last_owner_public_peer_pop_is_total_with_a_completely_valid_actual_child cfg request remaining cell target before valid storedWork selected actualPosition loaded single lastOwner different
            exact ⟨after,actual,closed⟩

theorem successful_public_peer_pop_preserves_complete_current_state_validity
    (cfg : Config) (request : Request) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before) (actual : MultiTargetPeerOperation.pop cfg request before = some after) :
    MultiTargetInvariant.Valid cfg after := by
  have executed := actual
  unfold MultiTargetPeerOperation.pop at executed
  simp only [Bind.bind,Option.bind_eq_some_iff] at executed
  obtain ⟨prepared,preparation,_rest⟩ := executed
  have authority := MultiTargetPeerOperationLaws.successful_preparation_moves_the_actual_holder_and_matches_stored_work cfg request before prepared preparation
  obtain ⟨work,stored,requestSame,stage⟩ := authority.actualPeerWork
  have exactWork : work = { request,stage := .needsPop } := by
    cases work
    simp_all only
  rw [exactWork] at stored
  obtain ⟨remaining,removed,position,_view,_queue⟩ := authority.removedPosition
  obtain ⟨expected,operation,closed⟩ := selected_valid_needs_pop_with_an_actual_position_has_a_successful_completely_valid_public_pop cfg request remaining removed before valid stored authority.selected position
  have same := Option.some.inj (actual.symm.trans operation)
  rw [same]; exact closed


theorem public_peer_pop_from_an_empty_current_view_rejects_without_publishing_state
    (cfg : Config) (request : Request) (before : State)
    (empty : (before.tasks request.peer).context.cells = []) :
    MultiTargetPeerOperation.pop cfg request before = none ∧ MultiTargetPeerOperation.commitPop cfg request before = before := by
  have rejected : MultiTargetPeerOperation.pop cfg request before = none := by
    cases actual : MultiTargetPeerOperation.pop cfg request before with
    | none => rfl
    | some after =>
      unfold MultiTargetPeerOperation.pop at actual
      simp only [Bind.bind,Option.bind_eq_some_iff] at actual
      obtain ⟨prepared,preparation,_rest⟩ := actual
      have source := MultiTargetPeerOperationLaws.successful_preparation_moves_the_actual_holder_and_matches_stored_work cfg request before prepared preparation
      obtain ⟨remaining,removed,position,_view,_queue⟩ := source.removedPosition
      rw [empty,StructuralArrayLifetime.removeLast] at position
      cases position
  exact ⟨rejected,by simp only [MultiTargetPeerOperation.commitPop,rejected,Option.getD_none]⟩

end PerlLocal.MultiTargetPeerPopValidity
