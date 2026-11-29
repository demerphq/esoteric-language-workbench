import PerlLocal.MixedLifetimeArrayExit
import PerlLocal.MixedLifetimeWeakExamples

/-! Finite interleavings of actual joined commands. Success is a premise;
unsupported syntax, malformed selectors and native parallelism are separate. -/
namespace PerlLocal.MixedLifetimeSchedules
open MixedLifetime MixedLifetimePreservation MixedLifetimeScopes MixedLifetimeWrites
open MixedLifetimeArrayEntry MixedLifetimeArrayExit

inductive Action (size : Nat) where
  | observe
  | select (who : Fin size)
  | capture
  | write (slot : Nat) (value : WeakSlots.Value)
  | hash (value : WeakSlots.Value)
  | array (selector : ArrayLocal.Selector) (text : String)
  | leave

def step {size : Nat} (cfg : Config) (action : Action size) (state : State size) : Option (State size) :=
  match action with
  | .observe => observeParent state
  | .select who => some (MixedLifetime.select who state)
  | .capture => captureParent cfg state
  | .write slot value => writeCaptured cfg slot value state
  | .hash value => enterHash cfg value state
  | .array selector text => enterArray cfg selector text state
  | .leave => MixedLifetime.leave cfg state

def run {size : Nat} (cfg : Config) : List (Action size) → State size → Option (State size)
  | [], state => some state
  | action :: rest, state => (step cfg action state).bind (run cfg rest)

theorem every_successful_command_preserves_full_ownership {size : Nat} (cfg : Config)
    (action : Action size) (state after : State size) (valid : Valid cfg state)
    (completed : step cfg action state = some after) : Valid cfg after := by
  cases action with
  | observe => exact observing_parent_preserves_validity cfg state after valid completed
  | select who => cases completed; exact selecting_preserves_validity cfg state who valid
  | capture => exact capturing_parent_preserves_full_ownership cfg state after valid completed
  | write slot value => exact captured_write_preserves_full_ownership cfg state after slot value valid completed
  | hash value => exact hash_entry_preserves_full_ownership cfg state after value valid completed
  | array selector text => exact array_entry_preserves_full_ownership cfg state after selector text valid completed
  | leave =>
      change MixedLifetime.leave cfg state = some after at completed
      cases pending : (state.tasks state.selected).pending with
      | nil => simp only [MixedLifetime.leave, pending] at completed; cases completed
      | cons frame rest =>
          cases frame with
          | hash previous => exact hash_pop_preserves_full_ownership cfg state after previous rest valid pending completed
          | array target selector previous =>
              have correct := valid.frameTargets state.selected (.array target selector previous)
                (by rw [pending]; exact List.mem_cons_self)
              change target = cfg.target at correct
              subst target
              exact array_pop_preserves_full_ownership cfg state after previous selector rest valid pending completed

theorem finite_successful_schedules_preserve_full_ownership {size : Nat} (cfg : Config)
    (actions : List (Action size)) (state after : State size) (valid : Valid cfg state)
    (completed : run cfg actions state = some after) : Valid cfg after := by
  induction actions generalizing state with
  | nil => cases completed; exact valid
  | cons action rest ih =>
      simp only [run, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, executed, completed⟩
      exact ih next (every_successful_command_preserves_full_ownership cfg action state next valid executed) completed

theorem successful_prefix_has_a_valid_shared_heap {size : Nat} (cfg : Config)
    (firstPart suffix : List (Action size)) (state after : State size) (valid : Valid cfg state)
    (completed : run cfg (firstPart ++ suffix) state = some after) :
    ∃ middle, run cfg firstPart state = some middle ∧ Valid cfg middle ∧ run cfg suffix middle = some after := by
  induction firstPart generalizing state with
  | nil => exact ⟨state, rfl, valid, completed⟩
  | cons action rest ih =>
      simp only [List.cons_append, run, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, executed, completed⟩
      rcases ih next (every_successful_command_preserves_full_ownership cfg action state next valid executed) completed with
        ⟨middle, first, middleValid, last⟩
      exact ⟨middle, by simp only [run, executed, Option.bind_some, first], middleValid, last⟩

def program149 : List (Action 1) := [.observe, .capture, .array (.fromStart 2) "outer",
  .hash (.text "inner"), .write 0 (.text "changed"), .leave, .leave]

theorem actual_mixed_program_is_an_instance_of_the_schedule_law :
    run MixedLifetimeExamples.config program149 MixedLifetimeExamples.initial = some MixedLifetimeExamples.afterArray ∧
    Valid MixedLifetimeExamples.config MixedLifetimeExamples.afterArray := by
  refine ⟨rfl, ?_⟩
  exact finite_successful_schedules_preserve_full_ownership _ program149 _ _ MixedLifetimeExamples.initial_ownership_is_valid (by rfl)

def program150 : List (Action 1) := [.observe, .array (.fromStart 2) "temp", .write 0 .undef, .leave]

theorem actual_weak_parent_program_is_an_instance_of_the_schedule_law :
    run MixedLifetimeExamples.config program150 MixedLifetimeWeakExamples.initial = some MixedLifetimeWeakExamples.finalState ∧
    Valid MixedLifetimeExamples.config MixedLifetimeWeakExamples.finalState := by
  refine ⟨rfl, ?_⟩
  exact finite_successful_schedules_preserve_full_ownership _ program150 _ _ MixedLifetimeWeakExamples.weak_parent_initialization_is_valid (by rfl)

end PerlLocal.MixedLifetimeSchedules
