import PerlLocal.StructuralArrayCallbackPhase

/-! One invariant over the actual ready/callback sum. Ready cleanup may still
own a release tail; only quiescence permits ordinary guest resumption. -/
namespace PerlLocal.StructuralArrayExecutionInvariant
open StructuralArrayLifetime StructuralArrayLifetimeLaws
open MixedLifetimeCallbackCursor MixedLifetimeFinalizationLaws

structure Ready (cfg : StructuralArrayLifetime.Config) (state : State size) (retained : List Nat := []) : Prop where
  ownership : FramedOwnership cfg.child (retained ++ state.context.roots) state.runtime
  domain : MixedLifetimeCallbackDomain.Domain cfg.child state.runtime
  native : NativeAlignment cfg.child state.runtime
  alignment : Aligned cfg.child state.runtime
  inactive : state.runtime.active = none
  registered : state.runtime.awaitingStart = false
  history : MixedLifetimeFinalizationLaws.FreshHistory state.runtime
  publication : PublishedHistory state.runtime
  layout : AdmittedLayout cfg state

structure Running (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor : Cursor size) (retained : List Nat := []) : Prop where
  boundary : StructuralArrayCallbackPhase.Boundary cfg context cursor retained
  code : cursor.code = cfg.callback
  noPrivate : cursor.runtime.waiting = none
  layout : AdmittedLayout cfg { context,runtime := cursor.runtime }

def Valid (cfg : StructuralArrayLifetime.Config) (execution : Execution size)
    (retained : List Nat := []) : Prop := match execution with
  | .ready state => Ready cfg state retained
  | .callback context cursor => Running cfg context cursor retained

theorem actual_completed_child_returns_to_ready_with_its_entire_tail {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (cursor : Cursor size) (after : Execution size) (valid : Running cfg context cursor retained)
    (done : cursor.done = true)
    (completed : StructuralArrayLifetime.step cfg (.callback context cursor) = some after) :
    Valid cfg after retained ∧ contextOf after = context := by
  simp only [StructuralArrayLifetime.step,done,↓reduceIte] at completed
  cases completed
  have inactive : cursor.runtime.active = none := by
    simpa only [done,↓reduceIte] using valid.boundary.phase
  exact ⟨⟨valid.boundary.ownership,valid.boundary.domain,valid.boundary.native,
    valid.boundary.alignment,inactive,valid.boundary.registered,valid.boundary.history,
    valid.boundary.publication,valid.layout⟩,rfl⟩

theorem inactive_ready_cleanup_is_guest_quiescent_exactly_when_its_queue_is_empty {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (state : State size) (valid : Ready cfg state retained) :
    (Execution.ready state).quiescent = some state ↔ state.context.releases = [] := by
  by_cases empty : state.context.releases = [] <;>
    simp [Execution.quiescent,valid.inactive,empty]

/-- Layout is a separate input until its preservation through every operation
has been proved. The callback/ownership proof does not silently imply it. -/
theorem successful_default_callback_schedule_preserves_running_with_admitted_layout {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (commands : List MixedLifetimeCallbackCursor.Command) (cursor after : Cursor size)
    (valid : Running cfg context cursor retained) (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (layout : AdmittedLayout cfg { context,runtime := after.runtime })
    (completed : MixedLifetimeCallbackCursor.run cfg.child commands cursor = some after) :
    Running cfg context after retained := by
  have post := StructuralArrayCallbackPhase.every_successful_default_callback_schedule_preserves_the_framed_boundary
    cfg context commands cursor after valid.boundary (valid.code.trans defaultCode) valid.noPrivate completed
  exact ⟨post.1,post.2.1.trans defaultCode.symm,post.2.2,layout⟩

end PerlLocal.StructuralArrayExecutionInvariant
