import PerlLocal.MultiTargetFinishRetire

/-! Public current-state PC2 finish: all scalar-alias, rescued-target and
zero-owner retirement cases. No historical entry heap/frontier or endpoint
validity is an admission condition. -/
namespace PerlLocal.MultiTargetCurrentFinish
open MultiTargetFinalization MultiTargetFinishSource
set_option autoImplicit false

theorem every_ready_current_finish_has_a_successful_completely_valid_actual_return
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before) :
    ∃ after, MultiTargetCallback.finish cfg who before = some after ∧ MultiTargetInvariant.Valid cfg after := by
  obtain ⟨cell,invocation,cases⟩ := ready_current_finish_has_three_exhaustive_ownership_cases cfg who cap before valid ready
  rcases cases with shared | ⟨single,rescued⟩ | ⟨single,lastOwner⟩
  · obtain ⟨after,actual,closed,_rest⟩ := MultiTargetFinishAlias.current_finish_is_total_and_valid_when_an_alias_keeps_invocation_alive cfg who cap cell before valid ready invocation shared
    exact ⟨after,actual,closed⟩
  · obtain ⟨after,actual,closed,_rest⟩ := MultiTargetFinishRescued.current_finish_is_total_and_valid_when_another_strong_payload_keeps_target_alive cfg who cap cell before valid ready invocation single rescued
    exact ⟨after,actual,closed⟩
  · obtain ⟨after,actual,closed,_rest⟩ := MultiTargetFinishRetire.current_finish_is_total_and_valid_when_scalar_and_target_ownership_end cfg who cap cell before valid ready invocation single lastOwner
    exact ⟨after,actual,closed⟩

theorem every_valid_running_two_position_capsule_has_a_successful_valid_actual_finish_tick
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 2) :
    ∃ after, MultiTargetCallback.tick cfg who before = some after ∧ MultiTargetInvariant.Valid cfg after ∧
      (after.tasks who).callback = none ∧ MultiTargetCallback.finish cfg who after = none ∧
      MultiTargetCallback.tick cfg who after = none ∧ MultiTargetCallback.start cfg who after = none := by
  have ready := valid_running_two_position_capsule_is_ready_for_actual_finish cfg who cap before valid stored running position
  obtain ⟨after,actual,closed⟩ := every_ready_current_finish_has_a_successful_completely_valid_actual_return cfg who cap before valid ready
  have tick := ready_current_two_position_tick_is_exactly_the_actual_finish_operation cfg who cap before ready
  exact ⟨after,tick.trans actual,closed,MultiTargetCallbackLaws.successful_finish_consumes_the_actual_current_callback_slot cfg who before after actual⟩

theorem successful_public_finish_identifies_the_actual_current_ready_capsule
    (cfg : Config) (who : Fin 2) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before) (actual : MultiTargetCallback.finish cfg who before = some after) :
    ∃ cap, Ready cfg who cap before := by
  unfold MultiTargetCallback.finish at actual
  simp only [Bind.bind,Option.bind_eq_some_iff] at actual
  obtain ⟨cap,stored,actual⟩ := actual
  split at actual
  · rename_i allowed
    have checks := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp allowed).1).1
    have shape := of_decide_eq_true checks.2
    cases mode : cap.mode with
    | starting | waiting request | answered request => simp only [mode] at actual; cases actual
    | running => exact ⟨cap,valid_running_two_position_capsule_is_ready_for_actual_finish cfg who cap before valid stored mode shape.2.1⟩
  · cases actual

theorem successful_public_finish_preserves_complete_current_state_validity
    (cfg : Config) (who : Fin 2) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before) (actual : MultiTargetCallback.finish cfg who before = some after) :
    MultiTargetInvariant.Valid cfg after := by
  obtain ⟨cap,ready⟩ := successful_public_finish_identifies_the_actual_current_ready_capsule cfg who before after valid actual
  obtain ⟨expected,executed,closed⟩ := every_ready_current_finish_has_a_successful_completely_valid_actual_return cfg who cap before valid ready
  have same := Option.some.inj (actual.symm.trans executed)
  rw [same]; exact closed

theorem successful_two_position_tick_preserves_complete_current_state_validity
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 2) (actual : MultiTargetCallback.tick cfg who before = some after) :
    MultiTargetInvariant.Valid cfg after := by
  have ready := valid_running_two_position_capsule_is_ready_for_actual_finish cfg who cap before valid stored running position
  have tick := ready_current_two_position_tick_is_exactly_the_actual_finish_operation cfg who cap before ready
  rw [tick] at actual
  exact successful_public_finish_preserves_complete_current_state_validity cfg who before after valid actual

end PerlLocal.MultiTargetCurrentFinish
