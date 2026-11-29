import PerlLocal.StructuralArrayLifetimeLaws

/-! The existing callback phase contract retains the actual structural queue
roots. This chapter handles successful observe/clear body ticks, not return or
initial establishment of every layout/domain assumption. -/
namespace PerlLocal.StructuralArrayCallbackPhase
open StructuralArrayLifetime MixedLifetimeCallbackCursor
open MixedLifetimeCallbackContext MixedLifetimeFinalizationLaws

abbrev Boundary (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor : Cursor 1) : Prop := FramedWellFormed cfg.child context.roots cursor

theorem pause_and_resume_preserve_the_same_framed_callback_boundary
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context) (cursor : Cursor 1)
    (valid : Boundary cfg context cursor) :
    Boundary cfg context (pause cursor) ∧ Boundary cfg context (MixedLifetimeCallbackCursor.resume cursor) :=
  ⟨scheduler_pause_preserves_framed_callback_boundary cfg.child context.roots cursor valid,
    scheduler_resume_preserves_framed_callback_boundary cfg.child context.roots cursor valid⟩

theorem actual_observe_or_clear_tick_preserves_the_framed_boundary
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor after : Cursor 1) (valid : Boundary cfg context cursor) (body : after.done = false)
    (admitted : ∀ instruction, ArrayLocal.getAt cursor.code cursor.next = some instruction →
      instruction.isFinish = false → instruction = .observe ∨ instruction = .clear)
    (completed : tick cfg.child cursor = some after) : Boundary cfg context after := by
  have active := successful_tick_has_an_active_input cfg.child cursor after completed
  apply actual_framed_callback_body_tick_preserves_the_public_boundary cfg.child context.roots
    cursor after valid body _ completed
  intro instruction runtime loaded nonreturn executed
  rcases admitted instruction loaded nonreturn with observing | clearing
  · subst instruction
    have owned := MixedLifetimeCallbackPreservation.framed_observing_the_actual_argument_adds_no_ownership
      cfg.child context.roots cursor.runtime runtime valid.ownership executed
    have post := actual_argument_observation_preserves_context_and_domain
      cfg.child cursor.runtime runtime valid.domain executed
    exact ⟨owned,post⟩
  · subst instruction
    have post := FramedFinalizationBody.raw_actual_framed_argument_clear_preserves_ownership_domain_and_context
      cfg.child context.roots cursor.runtime runtime valid.ownership valid.domain active executed
    exact ⟨post.1,post.2.2.1,post.2.2.2,post.2.1⟩

theorem default_callback_body_preserves_the_framed_boundary
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor after : Cursor 1) (valid : Boundary cfg context cursor) (body : after.done = false)
    (code : cursor.code = [.observe,.clear,.finish])
    (completed : tick cfg.child cursor = some after) : Boundary cfg context after := by
  apply actual_observe_or_clear_tick_preserves_the_framed_boundary cfg context cursor after valid body _ completed
  intro instruction loaded nonreturn
  rw [code] at loaded
  generalize position : cursor.next = index at loaded
  rcases index with _ | (_ | (_ | next))
  · cases loaded
    exact Or.inl rfl
  · cases loaded
    exact Or.inr rfl
  · cases loaded
    cases nonreturn
  · cases loaded

end PerlLocal.StructuralArrayCallbackPhase
