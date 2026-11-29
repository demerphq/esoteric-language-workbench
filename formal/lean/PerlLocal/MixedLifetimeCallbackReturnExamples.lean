import PerlLocal.MixedLifetimeCallbackReturn
import PerlLocal.MixedLifetimeCallbackCursorExamples

namespace PerlLocal.MixedLifetimeCallbackReturnExamples
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackCursor MixedLifetimeCallbackCursorExamples
open MixedLifetimeCallbackReturn MixedLifetimeFinalizationExamples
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

end PerlLocal.MixedLifetimeCallbackReturnExamples
