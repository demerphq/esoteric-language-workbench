import PerlLocal.StructuralArrayDequeuePhase
import PerlLocal.FramedFinalizationFootprint

/-! Successful default cleanup execution preserves the single structural
invariant. Termination and guest publication into Ready are separate laws. -/
namespace PerlLocal.StructuralArrayExecutionPreservation
open StructuralArrayLifetime StructuralArrayLifetimeLaws StructuralArrayExecutionInvariant
open MixedLifetimeCallbackCursor MixedLifetimeCallbackContext MixedLifetimeFinalizationLaws
open FramedFinalizationFootprint

theorem unchanged_outer_context_preserves_layout_under_reduced_children_and_monotone_arena
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (before after : MixedLifetimeFinalization.Runtime size)
    (layout : AdmittedLayout cfg { context,runtime := before })
    (children : ∀ cell, cell ∈ MixedLifetime.childCells after.memory → cell ∈ MixedLifetime.childCells before.memory)
    (length : before.memory.cells.length ≤ after.memory.cells.length) :
    AdmittedLayout cfg { context,runtime := after } := by
  refine ⟨layout.distinct,layout.retained,layout.frames,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro outer member
    have old := List.all_eq_true.mp layout.separated outer member
    apply List.all_eq_true.mpr
    intro child member
    exact List.all_eq_true.mp old child (children child member)
  · cases observed : context.scalarObserver with
    | none => rfl
    | some cell =>
        have bounded := layout.observerBounded
        rw [observed] at bounded
        have old : cell < before.memory.cells.length := of_decide_eq_true bounded
        change decide (cell < after.memory.cells.length) = true
        exact decide_eq_true (Nat.lt_of_lt_of_le old length)

theorem actual_default_callback_tick_preserves_storage_roles_and_selected_task {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor after : Cursor size) (valid : Running cfg context cursor retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : tick cfg.child cursor = some after) :
    after.runtime.memory.cells.length = cursor.runtime.memory.cells.length ∧
      (∀ cell, cell ∈ MixedLifetime.childCells after.runtime.memory → cell ∈ MixedLifetime.childCells cursor.runtime.memory) ∧
      after.runtime.memory.selected = cursor.runtime.memory.selected := by
  have code := valid.code.trans defaultCode
  unfold tick at completed
  split at completed
  · cases completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨ticket,active,completed⟩ := completed
    split at completed
    · simp only [Option.bind_eq_some_iff] at completed
      obtain ⟨instruction,loaded,runtime,executed,same⟩ := completed
      cases same
      have activeFlag : cursor.runtime.active.isSome = true := by rw [active]; rfl
      cases finished : instruction.isFinish with
      | false =>
          rcases StructuralArrayCallbackPhase.default_code_selects_only_admitted_body_instructions
            _ _ instruction code loaded finished with observing | clearing
          · subst instruction
            simp only [execute,MixedLifetimeFinalization.observeArgument,Bind.bind,Option.bind_eq_some_iff] at executed
            obtain ⟨cell,_argument,value,_loaded,sameRuntime⟩ := executed
            cases sameRuntime
            exact ⟨rfl,(fun _ member => member),rfl⟩
          · subst instruction
            have cleared := active_argument_clear_preserves_context_and_arena_length cfg.child _ cursor.runtime runtime activeFlag executed
            refine ⟨cleared.2,?_,cleared.1.selected⟩
            intro cell member
            rw [unchanged_context_keeps_the_exact_child_inventory cursor.runtime runtime cleared.1] at member
            exact member
      | true =>
          cases instruction <;> first | cases finished | skip
          have alignment := valid.boundary.alignment
          simp only [Aligned,active] at alignment
          have continuation : ticket.continuation = none := alignment.2.2.2.2.1.trans valid.noPrivate
          exact no_private_unwinding_return_preserves_storage_roles_and_selected_task
            cfg.child cursor.runtime runtime ticket active continuation executed
    · cases completed

theorem actual_default_callback_tick_preserves_arena_length_and_reduces_child_roles {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor after : Cursor size) (valid : Running cfg context cursor retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : tick cfg.child cursor = some after) :
    after.runtime.memory.cells.length = cursor.runtime.memory.cells.length ∧
      ∀ cell, cell ∈ MixedLifetime.childCells after.runtime.memory → cell ∈ MixedLifetime.childCells cursor.runtime.memory := by
  have post := actual_default_callback_tick_preserves_storage_roles_and_selected_task
    cfg context cursor after valid defaultCode completed
  exact ⟨post.1,post.2.1⟩

theorem actual_default_callback_tick_preserves_full_running {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (context : StructuralArrayLifetime.Context) (cursor after : Cursor size) (valid : Running cfg context cursor retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : tick cfg.child cursor = some after) : Running cfg context after retained := by
  have post := StructuralArrayCallbackPhase.actual_default_tick_preserves_boundary_code_and_no_private_retirement
    cfg context cursor after valid.boundary (valid.code.trans defaultCode) valid.noPrivate completed
  have footprint := actual_default_callback_tick_preserves_arena_length_and_reduces_child_roles
    cfg context cursor after valid defaultCode completed
  exact ⟨post.1,post.2.1.trans defaultCode.symm,post.2.2,
    unchanged_outer_context_preserves_layout_under_reduced_children_and_monotone_arena cfg context
      cursor.runtime after.runtime valid.layout footprint.2 (Nat.le_of_eq footprint.1.symm)⟩

theorem actual_default_callback_step_preserves_the_full_execution_invariant {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor : Cursor size) (after : Execution size) (valid : Running cfg context cursor retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : StructuralArrayLifetime.step cfg (.callback context cursor) = some after) : Valid cfg after retained := by
  cases done : cursor.done with
  | true => exact (actual_completed_child_returns_to_ready_with_its_entire_tail cfg context cursor after valid done completed).1
  | false =>
      simp only [StructuralArrayLifetime.step,done,Bool.false_eq_true,↓reduceIte,Option.map_eq_some_iff] at completed
      obtain ⟨next,ticked,same⟩ := completed
      cases same
      exact actual_default_callback_tick_preserves_full_running cfg context cursor next valid defaultCode ticked

theorem actual_default_cleanup_step_preserves_the_full_execution_invariant {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (before after : Execution size) (valid : Valid cfg before retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : StructuralArrayLifetime.step cfg before = some after) : Valid cfg after retained := by
  cases before with
  | ready state => exact StructuralArrayDequeuePhase.actual_ready_cleanup_step_preserves_the_full_execution_invariant cfg state after valid completed
  | callback context cursor => exact actual_default_callback_step_preserves_the_full_execution_invariant cfg context cursor after valid defaultCode completed

theorem every_successful_default_cleanup_prefix_preserves_the_full_execution_invariant {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (fuel : Nat) (before after : Execution size) (valid : Valid cfg before retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : drive cfg fuel before = some after) : Valid cfg after retained := by
  induction fuel generalizing before with
  | zero => cases completed; exact valid
  | succ fuel ih =>
      simp only [drive] at completed
      split at completed
      · cases completed; exact valid
      · simp only [Option.bind_eq_some_iff] at completed
        obtain ⟨next,stepped,completed⟩ := completed
        exact ih next (actual_default_cleanup_step_preserves_the_full_execution_invariant cfg before next valid defaultCode stepped) completed

theorem every_successful_default_callback_schedule_preserves_full_running {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (commands : List MixedLifetimeCallbackCursor.Command) (cursor after : Cursor size)
    (valid : Running cfg context cursor retained) (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : MixedLifetimeCallbackCursor.run cfg.child commands cursor = some after) : Running cfg context after retained := by
  induction commands generalizing cursor with
  | nil => cases completed; exact valid
  | cons command rest ih =>
      simp only [MixedLifetimeCallbackCursor.run,Option.bind_eq_some_iff] at completed
      obtain ⟨next,first,completed⟩ := completed
      have post : Running cfg context next retained := by
        cases command with
        | tick => exact actual_default_callback_tick_preserves_full_running cfg context cursor next valid defaultCode first
        | pause =>
            cases first
            exact ⟨scheduler_pause_preserves_framed_callback_boundary cfg.child (retained ++ context.roots) cursor valid.boundary,
              valid.code,valid.noPrivate,valid.layout⟩
        | resume =>
            cases first
            exact ⟨scheduler_resume_preserves_framed_callback_boundary cfg.child (retained ++ context.roots) cursor valid.boundary,
              valid.code,valid.noPrivate,valid.layout⟩
      exact ih next post completed

end PerlLocal.StructuralArrayExecutionPreservation
