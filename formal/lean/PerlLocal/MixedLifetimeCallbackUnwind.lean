import PerlLocal.MixedLifetimeCallbackReturn

/-! Finite argument-local unwind uses actual restoration and holder release.
It restores a missing argument slot and preserves every callback capability. -/
namespace PerlLocal.MixedLifetimeCallbackUnwind
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackCursor MixedLifetimeCallbackDomain MixedLifetimeCallbackContext
open MixedLifetimeCallbackReturn MixedLifetimeCallbackPreservation

theorem framed_active_argument_local_exit_is_total_and_removes_one_frame (cfg : Config) (ancestors : List Nat)
    (before : Runtime size) (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (pending : before.argumentFrames ≠ []) :
    ∃ after, leaveArgument cfg before = some after ∧
      after.argumentFrames.length + 1 = before.argumentFrames.length := by
  cases saved : before.argumentFrames with
  | nil => exact False.elim (pending saved)
  | cons previous rest =>
      cases arguments : before.arguments with
      | nil =>
          exact ⟨{ before with arguments := [previous], argumentFrames := rest },
            by simp only [leaveArgument,arguments,saved], by rfl⟩
      | cons outgoing remaining =>
          let staged : Runtime size := { before with arguments := previous :: remaining, argumentFrames := rest }
          have root : outgoing ∈ MixedLifetimeFinalization.roots before := List.mem_append.mpr (Or.inr
            (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by rw [arguments]; exact List.mem_cons_self))))))
          rcases framed_retained_extended_root_has_an_actual_payload cfg ancestors before ownership outgoing root with ⟨value,loaded⟩
          have positive : 0 < OwnershipCounters.get cfg.keys before.memory.holders outgoing :=
            of_decide_eq_true ((ownership.occupied outgoing).symm.trans (by rw [loaded]; rfl))
          rcases active_admitted_cell_release_is_total cfg staged outgoing ownership.occupied positive
            ownership.objects domain.admitted active with ⟨after,released⟩
          rcases active_cell_release_changes_only_memory cfg staged after outgoing active released with ⟨memory,metadata⟩
          refine ⟨after,?_,?_⟩
          · simp only [leaveArgument,arguments,saved]; exact released
          · rw [metadata]; rfl

theorem active_argument_local_exit_is_total_and_removes_one_frame (cfg : Config)
    (before : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (pending : before.argumentFrames ≠ []) :
    ∃ after, leaveArgument cfg before = some after ∧ after.argumentFrames.length + 1 = before.argumentFrames.length :=
  framed_active_argument_local_exit_is_total_and_removes_one_frame cfg [] before ownership domain active pending

theorem framed_finite_actual_argument_unwind_is_total_and_preserves_the_callback (cfg : Config) (ancestors : List Nat)
    (fuel : Nat) (before : Runtime size) (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (length : before.argumentFrames.length = fuel) :
    ∃ after, unwindArgumentLocals cfg fuel before = some after ∧ FramedOwnership cfg ancestors after ∧ Domain cfg after ∧
      Context before after ∧ ReadonlySupport before after ∧ after.argumentFrames = [] := by
  induction fuel generalizing before with
  | zero =>
      have empty : before.argumentFrames = [] := List.length_eq_zero_iff.mp length
      exact ⟨before,by simp only [unwindArgumentLocals,empty,↓reduceIte],ownership,domain,
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩,fun _ _ => Or.inl rfl,empty⟩
  | succ fuel ih =>
      have pending : before.argumentFrames ≠ [] := by
        intro empty
        rw [empty] at length
        cases length
      rcases framed_active_argument_local_exit_is_total_and_removes_one_frame cfg ancestors before ownership domain active pending with
        ⟨next,exited,shorter⟩
      have owned := framed_leaving_an_argument_local_preserves_active_ownership cfg ancestors before next ownership active exited
      have post := framed_actual_argument_local_exit_preserves_context_and_domain cfg ancestors before next ownership domain active exited
      have nextActive : next.active.isSome = true := by rw [post.1.active]; exact active
      have nextLength : next.argumentFrames.length = fuel := by omega
      rcases ih next owned post.2.2 nextActive nextLength with ⟨after,completed,owned,domain,context,support,empty⟩
      refine ⟨after,?_,owned,domain,context_transitive before next after post.1 context,
        readonly_support_transitive before next after post.1.readonly post.2.1 support,empty⟩
      cases saved : before.argumentFrames with
      | nil => exact False.elim (pending saved)
      | cons previous rest => simp only [unwindArgumentLocals,saved,exited,Option.bind_some]; exact completed

theorem finite_actual_argument_unwind_is_total_and_preserves_the_callback (cfg : Config)
    (fuel : Nat) (before : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (length : before.argumentFrames.length = fuel) :
    ∃ after, unwindArgumentLocals cfg fuel before = some after ∧ Ownership cfg after ∧ Domain cfg after ∧
      Context before after ∧ ReadonlySupport before after ∧ after.argumentFrames = [] :=
  framed_finite_actual_argument_unwind_is_total_and_preserves_the_callback cfg [] fuel before ownership domain active length

end PerlLocal.MixedLifetimeCallbackUnwind
