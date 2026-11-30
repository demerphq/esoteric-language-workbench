import PerlLocal.MultiTargetCurrentFinish

/-! Complete current callback steps, including arbitrary admitted interruption
between steps. Parked capsules are not runnable, and no arbitrary-schedule
termination claim follows. -/
namespace PerlLocal.MultiTargetCurrentCallback
open MultiTargetFinalization MultiTargetGuestGuards
set_option autoImplicit false

theorem every_valid_running_capsule_has_a_successful_completely_valid_actual_tick
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running) :
    ∃ after, MultiTargetCallback.tick cfg who before = some after ∧ MultiTargetInvariant.Valid cfg after := by
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have bound := (of_decide_eq_true contract.1.2).2.1
  have positions : cap.control.next = 0 ∨ cap.control.next = 1 ∨ cap.control.next = 2 := by omega
  rcases positions with zero | one | two
  · exact MultiTargetCurrentBody.every_valid_running_zero_position_capsule_has_a_successful_valid_actual_observation cfg who cap before valid stored running zero
  · exact MultiTargetCurrentClear.every_valid_running_one_position_capsule_has_a_successful_valid_actual_clear cfg who cap before valid stored running one
  · obtain ⟨after,actual,closed,_rest⟩ := MultiTargetCurrentFinish.every_valid_running_two_position_capsule_has_a_successful_valid_actual_finish_tick cfg who cap before valid stored running two
    exact ⟨after,actual,closed⟩

theorem successful_actual_tick_preserves_complete_current_state_validity
    (cfg : Config) (who : Fin 2) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before) (actual : MultiTargetCallback.tick cfg who before = some after) :
    MultiTargetInvariant.Valid cfg after := by
  cases stored : (before.tasks who).callback with
  | none => simp only [MultiTargetCallback.tick,stored,Bind.bind,Option.bind_none] at actual; cases actual
  | some cap =>
    cases mode : cap.mode with
    | starting | waiting request | answered request =>
      simp only [MultiTargetCallback.tick,stored,Bind.bind,Option.bind_some,mode] at actual
      cases actual
    | running =>
      obtain ⟨expected,executed,closed⟩ := every_valid_running_capsule_has_a_successful_completely_valid_actual_tick cfg who cap before valid stored mode
      have same := Option.some.inj (actual.symm.trans executed)
      rw [same]; exact closed

theorem parked_capsules_cannot_execute_a_callback_tick
    (cfg : Config) (who : Fin 2) (cap : Capsule) (request : Request) (before : State)
    (stored : (before.tasks who).callback = some cap)
    (parked : cap.mode = .waiting request ∨ cap.mode = .answered request) :
    MultiTargetCallback.tick cfg who before = none := by
  rcases parked with mode | mode <;>
    simp only [MultiTargetCallback.tick,stored,Bind.bind,Option.bind_some,mode]

end PerlLocal.MultiTargetCurrentCallback
