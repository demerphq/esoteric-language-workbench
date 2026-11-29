import PerlLocal.MixedLifetimeCallbackRetirement
import PerlLocal.MixedLifetimeCallbackCursorExamples

namespace PerlLocal.MixedLifetimeCallbackReturnExamples
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackCursor MixedLifetimeCallbackCursorExamples
open MixedLifetimeCallbackReturn MixedLifetimeFinalizationExamples
open MixedLifetimeCallbackCompletion MixedLifetimeCallbackContext
open MixedLifetimeCallbackRetirement
open MixedLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem all_observed_return_controls_instantiate_normal_return_totality :
    (∃ after, returnFromCallback config duringNone = some after) ∧
    (∃ after, returnFromCallback config duringValue = some after) ∧
    (∃ after, returnFromCallback config duringCell = some after) := by
  exact ⟨normal_callback_return_is_total_when_argument_locals_are_balanced config duringNone
      (every_executed_callback_boundary_has_exact_ownership .duringNone)
      (actual_boundaries_preserve_argument_and_child_roles .duringNone)
      (actual_private_views_match_their_retirement_in_both_directions .duringNone)
      (actual_boundaries_align_ticket_invocation_and_pending_private_retirement .duringNone) (by rfl) (by rfl),
    normal_callback_return_is_total_when_argument_locals_are_balanced config duringValue
      (every_executed_callback_boundary_has_exact_ownership .duringValue)
      (actual_boundaries_preserve_argument_and_child_roles .duringValue)
      (actual_private_views_match_their_retirement_in_both_directions .duringValue)
      (actual_boundaries_align_ticket_invocation_and_pending_private_retirement .duringValue) (by rfl) (by rfl),
    normal_callback_return_is_total_when_argument_locals_are_balanced config duringCell
      (every_executed_callback_boundary_has_exact_ownership .duringCell)
      (actual_boundaries_preserve_argument_and_child_roles .duringCell)
      (actual_private_views_match_their_retirement_in_both_directions .duringCell)
      (actual_boundaries_align_ticket_invocation_and_pending_private_retirement .duringCell) (by rfl) (by rfl)⟩

def mixedInitial : Runtime 1 := { memory := MixedLifetimeExamples.afterHash }
def mixedEntered : Runtime 1 := (leaveArray config mixedInitial).getD mixedInitial
def mixedFinished : Runtime 1 := (returnFromCallback config mixedEntered).getD mixedInitial

theorem finalization_joins_the_array_pop_after_parent_restoration :
    leaveArray config mixedInitial = some mixedEntered ∧
    returnFromCallback config mixedEntered = some mixedFinished ∧
    mixedFinished.memory.events = MixedLifetimeExamples.afterArray.events ∧
    mixedFinished.memory.registry = MixedLifetimeExamples.afterArray.registry ∧
    mixedFinished.memory.canonical = MixedLifetimeExamples.afterArray.canonical ∧
    mixedFinished.memory.cells = MixedLifetimeExamples.afterArray.cells ++ [none] ∧
    (mixedFinished.memory.tasks 0).view = none ∧
    readParent mixedFinished.memory 0 = some (.text "changed") := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def noRescueBeforeFinish := (MixedLifetimeCallbackCursor.run config (List.replicate 2 .tick) noRescueStart).getD fallback
def valueBeforeFinish := (MixedLifetimeCallbackCursor.run config (List.replicate 3 .tick) valueStart).getD fallback
def cellBeforeFinish := (MixedLifetimeCallbackCursor.run config (List.replicate 7 .tick) cellStart).getD fallback

theorem observed_finish_controls_instantiate_full_public_preservation :
    WellFormed config noRescueEnd ∧ WellFormed config valueEnd ∧ WellFormed config cellEnd := by
  have starts := all_three_actual_cursors_start_well_formed
  have noneBefore := every_successful_body_schedule_preserves_the_public_boundary config
    (List.replicate 2 .tick) noRescueStart noRescueBeforeFinish starts.1 (by rfl) (by rfl)
  have valueBefore := every_successful_body_schedule_preserves_the_public_boundary config
    (List.replicate 3 .tick) valueStart valueBeforeFinish starts.2.1 (by rfl) (by rfl)
  have cellBefore := every_successful_body_schedule_preserves_the_public_boundary config
    (List.replicate 7 .tick) cellStart cellBeforeFinish starts.2.2 (by rfl) (by rfl)
  exact ⟨actual_finish_tick_preserves_the_public_boundary config noRescueBeforeFinish noRescueEnd noneBefore
      (by rfl) (by rfl),
    actual_finish_tick_preserves_the_public_boundary config valueBeforeFinish valueEnd valueBefore
      (by rfl) (by rfl),
    actual_finish_tick_preserves_the_public_boundary config cellBeforeFinish cellEnd cellBefore
      (by rfl) (by rfl)⟩

def automaticLocalCode : List Instruction := [.observe,.local "outer",.local "inner",.clear,.finish]
def automaticLocalStart : Cursor 1 := { noRescueStart with code := automaticLocalCode }
def automaticLocalBeforeFinish := (MixedLifetimeCallbackCursor.run config (List.replicate 4 .tick) automaticLocalStart).getD fallback
def automaticLocalEnd := (tick config automaticLocalBeforeFinish).getD fallback

theorem finish_actually_unwinds_nested_locals_after_arguments_were_cleared :
    start entered automaticLocalCode = some automaticLocalStart ∧
    automaticLocalBeforeFinish.runtime.arguments = [] ∧
    automaticLocalBeforeFinish.runtime.argumentFrames = [7,6] ∧
    tick config automaticLocalBeforeFinish = some automaticLocalEnd ∧
    automaticLocalEnd.done = true ∧ automaticLocalEnd.runtime.argumentFrames = [] ∧
    automaticLocalEnd.runtime.memory.events = afterNone.memory.events ∧
    automaticLocalEnd.runtime.memory.cells = afterNone.memory.cells ++ [none,none] ∧
    automaticLocalEnd.runtime.memory.registry = afterNone.memory.registry := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem automatic_local_finish_inherits_generic_schedule_and_native_preservation :
    WellFormed config automaticLocalEnd ∧ Valid config automaticLocalEnd.runtime.memory := by
  have known := all_three_actual_cursors_start_well_formed.1
  have beginning : WellFormed config automaticLocalStart :=
    ⟨known.ownership,known.domain,known.native,known.alignment,known.history,known.publication,
      by decide,known.phase,known.registered⟩
  have complete := every_successful_callback_schedule_preserves_the_public_boundary config
    (List.replicate 5 .tick) automaticLocalStart automaticLocalEnd beginning (by rfl)
  exact ⟨complete,completed_public_callback_has_native_ownership_invariants config automaticLocalEnd complete (by rfl)⟩

def noRescueReady : Runtime 1 := (dropCell config 6 { duringNone with invocation := none }).getD initial
def noRescueTicket : Ticket 1 := { identity := 0, task := 0, argument := 6, continuation := duringNone.waiting }

theorem observed_no_rescue_control_reaches_the_generic_retirement_suffix :
    NoRescueSuffix config noRescueReady afterNone noRescueTicket := by
  rcases balanced_callback_can_remove_its_internal_holders config duringNone
    (every_executed_callback_boundary_has_exact_ownership .duringNone)
    (actual_boundaries_preserve_argument_and_child_roles .duringNone)
    (actual_private_views_match_their_retirement_in_both_directions .duringNone)
    (actual_boundaries_align_ticket_invocation_and_pending_private_retirement .duringNone)
    (by rfl) (by rfl) with ⟨ticket,cleared,released,active,clearedAll,invocation,dropped,ready⟩
  have sameTicket : ticket = noRescueTicket := Option.some.inj (active.symm.trans (by rfl))
  subst ticket
  have sameCleared : cleared = duringNone := Option.some.inj (clearedAll.symm.trans (by rfl))
  subst cleared
  have sameReleased : released = noRescueReady := Option.some.inj (dropped.symm.trans (by rfl))
  subst released
  exact actual_zero_owner_completion_preserves_post_callback_guest_effects config noRescueReady afterNone noRescueTicket
    ready (by rfl) (by rfl)

end PerlLocal.MixedLifetimeCallbackReturnExamples
