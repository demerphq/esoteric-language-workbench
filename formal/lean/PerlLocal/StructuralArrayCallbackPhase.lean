import PerlLocal.StructuralArrayLifetimeLaws

/-! The existing callback phase contract retains the actual structural queue
roots. This chapter handles successful default body/finish schedules without
private retirement; initial layout/domain establishment is still separate. -/
namespace PerlLocal.StructuralArrayCallbackPhase
open StructuralArrayLifetime MixedLifetimeCallbackCursor
open MixedLifetimeCallbackContext MixedLifetimeFinalizationLaws

abbrev Boundary (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor : Cursor size) (retained : List Nat := []) : Prop :=
  FramedWellFormed cfg.child (retained ++ context.roots) cursor

theorem pause_and_resume_preserve_the_same_framed_callback_boundary {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context) (cursor : Cursor size)
    (valid : Boundary cfg context cursor retained) :
    Boundary cfg context (pause cursor) retained ∧
      Boundary cfg context (MixedLifetimeCallbackCursor.resume cursor) retained :=
  ⟨scheduler_pause_preserves_framed_callback_boundary cfg.child (retained ++ context.roots) cursor valid,
    scheduler_resume_preserves_framed_callback_boundary cfg.child (retained ++ context.roots) cursor valid⟩

theorem actual_observe_or_clear_tick_preserves_boundary_and_context {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor after : Cursor size) (valid : Boundary cfg context cursor retained) (body : after.done = false)
    (admitted : ∀ instruction, ArrayLocal.getAt cursor.code cursor.next = some instruction →
      instruction.isFinish = false → instruction = .observe ∨ instruction = .clear)
    (completed : tick cfg.child cursor = some after) :
    Boundary cfg context after retained ∧ MixedLifetimeCallbackContext.Context cursor.runtime after.runtime := by
  have active := successful_tick_has_an_active_input cfg.child cursor after completed
  apply actual_framed_callback_body_tick_preserves_boundary_and_context cfg.child (retained ++ context.roots)
    cursor after valid body _ completed
  intro instruction runtime loaded nonreturn executed
  rcases admitted instruction loaded nonreturn with observing | clearing
  · subst instruction
    have owned := MixedLifetimeCallbackPreservation.framed_observing_the_actual_argument_adds_no_ownership
      cfg.child (retained ++ context.roots) cursor.runtime runtime valid.ownership executed
    have post := actual_argument_observation_preserves_context_and_domain
      cfg.child cursor.runtime runtime valid.domain executed
    exact ⟨owned,post⟩
  · subst instruction
    have post := FramedFinalizationBody.raw_actual_framed_argument_clear_preserves_ownership_domain_and_context
      cfg.child (retained ++ context.roots) cursor.runtime runtime valid.ownership valid.domain active executed
    exact ⟨post.1,post.2.2.1,post.2.2.2,post.2.1⟩

theorem actual_observe_or_clear_tick_preserves_the_framed_boundary {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor after : Cursor size) (valid : Boundary cfg context cursor retained) (body : after.done = false)
    (admitted : ∀ instruction, ArrayLocal.getAt cursor.code cursor.next = some instruction →
      instruction.isFinish = false → instruction = .observe ∨ instruction = .clear)
    (completed : tick cfg.child cursor = some after) : Boundary cfg context after retained :=
  (actual_observe_or_clear_tick_preserves_boundary_and_context cfg context cursor after valid body admitted completed).1

theorem default_code_selects_only_admitted_body_instructions
    (code : List Instruction) (index : Nat) (instruction : Instruction)
    (defaultCode : code = [.observe,.clear,.finish])
    (loaded : ArrayLocal.getAt code index = some instruction) (nonreturn : instruction.isFinish = false) :
    instruction = .observe ∨ instruction = .clear := by
  rw [defaultCode] at loaded
  rcases index with _ | (_ | (_ | next))
  · cases loaded; exact Or.inl rfl
  · cases loaded; exact Or.inr rfl
  · cases loaded; cases nonreturn
  · cases loaded

theorem default_callback_body_preserves_the_framed_boundary {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor after : Cursor size) (valid : Boundary cfg context cursor retained) (body : after.done = false)
    (code : cursor.code = [.observe,.clear,.finish])
    (completed : tick cfg.child cursor = some after) : Boundary cfg context after retained := by
  apply actual_observe_or_clear_tick_preserves_the_framed_boundary cfg context cursor after valid body _ completed
  intro instruction loaded nonreturn
  exact default_code_selects_only_admitted_body_instructions _ _ instruction code loaded nonreturn

theorem actual_default_tick_preserves_boundary_code_and_no_private_retirement {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor after : Cursor size) (valid : Boundary cfg context cursor retained)
    (code : cursor.code = [.observe,.clear,.finish]) (waiting : cursor.runtime.waiting = none)
    (completed : tick cfg.child cursor = some after) :
    Boundary cfg context after retained ∧ after.code = [.observe,.clear,.finish] ∧ after.runtime.waiting = none := by
  have sameCode := (completed_tick_advances_exactly_once cfg.child cursor after completed).2.1
  cases finished : after.done with
  | false =>
      have admitted : ∀ instruction, ArrayLocal.getAt cursor.code cursor.next = some instruction →
          instruction.isFinish = false → instruction = .observe ∨ instruction = .clear := by
        intro instruction loaded nonreturn
        exact default_code_selects_only_admitted_body_instructions _ _ instruction code loaded nonreturn
      have post := actual_observe_or_clear_tick_preserves_boundary_and_context
        cfg context cursor after valid finished admitted completed
      exact ⟨post.1,sameCode.trans code,post.2.waiting.trans waiting⟩
  | true =>
      have post := FramedFinalizationHandoff.actual_no_private_finish_tick_preserves_the_framed_boundary
        cfg.child (retained ++ context.roots) cursor after valid finished waiting completed
      have ended : after.runtime.active = none := by
        simpa only [finished,↓reduceIte] using post.phase
      have alignment := post.alignment
      simp only [Aligned,ended] at alignment
      exact ⟨post,sameCode.trans code,alignment.2.2.2⟩

theorem every_successful_default_callback_schedule_preserves_the_framed_boundary {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (commands : List MixedLifetimeCallbackCursor.Command) (cursor after : Cursor size)
    (valid : Boundary cfg context cursor retained) (code : cursor.code = [.observe,.clear,.finish])
    (waiting : cursor.runtime.waiting = none)
    (completed : MixedLifetimeCallbackCursor.run cfg.child commands cursor = some after) :
    Boundary cfg context after retained ∧ after.code = [.observe,.clear,.finish] ∧ after.runtime.waiting = none := by
  induction commands generalizing cursor with
  | nil => cases completed; exact ⟨valid,code,waiting⟩
  | cons command rest ih =>
      simp only [MixedLifetimeCallbackCursor.run,Option.bind_eq_some_iff] at completed
      obtain ⟨next,first,completed⟩ := completed
      have post : Boundary cfg context next retained ∧ next.code = [.observe,.clear,.finish] ∧ next.runtime.waiting = none := by
        cases command with
        | tick => exact actual_default_tick_preserves_boundary_code_and_no_private_retirement cfg context cursor next valid code waiting first
        | pause =>
            cases first
            exact ⟨scheduler_pause_preserves_framed_callback_boundary cfg.child (retained ++ context.roots) cursor valid,code,waiting⟩
        | resume =>
            cases first
            exact ⟨scheduler_resume_preserves_framed_callback_boundary cfg.child (retained ++ context.roots) cursor valid,code,waiting⟩
      exact ih next post.1 post.2.1 post.2.2 completed

end PerlLocal.StructuralArrayCallbackPhase
