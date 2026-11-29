import PerlLocal.FramedFinalizationReturn

/-! The actual argument-clear loop preserves the suspended-parent boundary,
including ticket/retirement alignment, not merely a concrete end certificate. -/
namespace PerlLocal.FramedFinalizationBody
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackDomain MixedLifetimeCallbackContext MixedLifetimeCallbackCursor
open MixedLifetimeCallbackReturn ScalarFinalizationFrames

theorem actual_framed_argument_clear_preserves_ownership_domain_and_context (cfg : Config)
    (parents : List (Parent size)) (before after : Runtime size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (completed : clearArguments cfg before.arguments.length before = some after) :
    FramedOwnership cfg (ancestorRoots parents) after ∧ Domain cfg after ∧ Context before after ∧ ReadonlySupport before after := by
  have owned := MixedLifetimeCallbackPreservation.framed_clearing_argument_holders_preserves_exact_ownership cfg
    (ancestorRoots parents) before.arguments.length before after ownership active completed
  have post := framed_actual_argument_clearing_preserves_context_and_domain cfg (ancestorRoots parents)
    before.arguments.length before after ownership domain active completed
  exact ⟨owned,post.2.2,post.1,post.2.1⟩

theorem actual_framed_argument_clear_preserves_the_running_phase (cfg : Config)
    (parents : List (Parent size)) (before after : Runtime size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before)
    (domain : Domain cfg before) (aligned : Aligned cfg before) (native : NativeAlignment cfg before)
    (active : before.active.isSome = true)
    (completed : clearArguments cfg before.arguments.length before = some after) :
    FramedOwnership cfg (ancestorRoots parents) after ∧ Domain cfg after ∧ Aligned cfg after ∧
      NativeAlignment cfg after ∧ Context before after ∧ ReadonlySupport before after ∧ after.arguments = [] := by
  have owned := MixedLifetimeCallbackPreservation.framed_clearing_argument_holders_preserves_exact_ownership cfg
    (ancestorRoots parents) before.arguments.length before after ownership active completed
  have post := framed_actual_argument_clearing_preserves_context_and_domain cfg (ancestorRoots parents)
    before.arguments.length before after ownership domain active completed
  rcases active_argument_clear_changes_only_arguments_and_memory cfg before.arguments.length before after active completed with
    ⟨memory,metadata⟩
  refine ⟨owned,post.2.2,framed_retained_body_context_preserves_ticket_alignment cfg (ancestorRoots parents)
    before after post.1 owned post.2.1 active aligned,
    unchanged_context_preserves_native_view_alignment cfg before after post.1 native,post.1,post.2.1,?_⟩
  rw [metadata]

theorem framed_argument_clear_is_total_and_preserves_the_running_phase (cfg : Config)
    (parents : List (Parent size)) (before : Runtime size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before)
    (domain : Domain cfg before) (aligned : Aligned cfg before) (native : NativeAlignment cfg before)
    (active : before.active.isSome = true) :
    ∃ after, clearArguments cfg before.arguments.length before = some after ∧
      FramedOwnership cfg (ancestorRoots parents) after ∧ Domain cfg after ∧ Aligned cfg after ∧
      NativeAlignment cfg after ∧ Context before after ∧ ReadonlySupport before after ∧ after.arguments = [] := by
  rcases framed_clearing_all_admitted_arguments_is_total cfg (ancestorRoots parents) before.arguments.length
    before ownership domain active rfl with ⟨after,completed⟩
  exact ⟨after,completed,actual_framed_argument_clear_preserves_the_running_phase cfg parents before after
    ownership domain aligned native active completed⟩

end PerlLocal.FramedFinalizationBody
