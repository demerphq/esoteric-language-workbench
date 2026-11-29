import PerlLocal.MixedLifetimeCallbackCompletion
import PerlLocal.MixedLifetimeCallbackCursorExamples

namespace PerlLocal.MixedLifetimeCallbackReturnExamples
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackCursor MixedLifetimeCallbackCursorExamples
open MixedLifetimeCallbackReturn MixedLifetimeFinalizationExamples
open MixedLifetimeCallbackCompletion MixedLifetimeCallbackContext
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
      (by rfl) (by rfl) (by rfl),
    actual_finish_tick_preserves_the_public_boundary config valueBeforeFinish valueEnd valueBefore
      (by rfl) (by rfl) (by rfl),
    actual_finish_tick_preserves_the_public_boundary config cellBeforeFinish cellEnd cellBefore
      (by rfl) (by rfl) (by rfl)⟩

end PerlLocal.MixedLifetimeCallbackReturnExamples
