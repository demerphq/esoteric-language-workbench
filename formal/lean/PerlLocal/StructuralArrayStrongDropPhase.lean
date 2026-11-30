import PerlLocal.StructuralArrayStrongDropLaws

/-! Establish the existing ready/callback phase from actual independent-value
removal. Ownership of the removed value is settled by the native dispatcher. -/
namespace PerlLocal.StructuralArrayStrongDropPhase
open StructuralArrayLifetime StructuralArrayStrongCopies StructuralArrayStrongDropLaws
open StructuralArrayLifetimeLaws StructuralArrayExecutionInvariant StructuralArrayCleanupTotality
open MixedLifetimeFinalizationLaws MixedLifetimeCallbackCursor MixedLifetimeCallbackContext

theorem actual_independent_copy_release_establishes_the_full_execution_boundary
    {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (before : StructuralArrayLifetime.State size) (after : Execution size)
    (valid : Ready cfg before retained) (completed : StructuralArrayStrongCopies.drop cfg before = some after) :
    Valid cfg after retained ∧ EnteredAtZero after ∧
      (match after with | .ready state => state.context | .callback context _ => context) = before.context := by
  unfold StructuralArrayStrongCopies.drop at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨runtime,released,entered⟩ := completed
    have inactive : before.runtime.active.isSome = false := by rw [valid.inactive]; rfl
    have empty := valid.alignment
    simp only [Aligned,valid.inactive] at empty
    have owned := actual_independent_value_drop_preserves_framed_ownership cfg.child
      (retained ++ before.context.roots) before.runtime runtime valid.ownership inactive
      empty.1 empty.2.1 empty.2.2.1 released
    cases copies : (before.runtime.memory.tasks before.runtime.memory.selected).copies with
    | nil => simp only [MixedLifetimeFinalization.dropRescuedValue,copies] at released; cases released
    | cons value rest =>
        simp only [MixedLifetimeFinalization.dropRescuedValue,copies] at released
        let next : MixedLifetime.Task := { before.runtime.memory.tasks before.runtime.memory.selected with copies := rest }
        let staged : MixedLifetimeFinalization.Runtime size := { before.runtime with
          memory := MixedLifetime.setTask before.runtime.memory next }
        have metadata := register_update_retains_context_and_supported_domain cfg.child before.runtime next
          before.runtime.memory.objects rfl rfl valid.domain
        have context : MixedLifetimeCallbackContext.Context before.runtime staged := metadata.1
        have domain : MixedLifetimeCallbackDomain.Domain cfg.child staged := metadata.2.2
        have native := unchanged_context_preserves_native_view_alignment cfg.child before.runtime staged context valid.native
        have children := unchanged_context_keeps_the_exact_child_inventory before.runtime staged context
        cases active : runtime.active.isSome with
        | false =>
            simp only [enterRuntime,active,Bool.false_eq_true,↓reduceIte] at entered
            cases entered
            obtain ⟨counter,same,_⟩ := dispatch_without_callback_keeps_referent_liveness
              cfg.child staged runtime value inactive active released
            subst runtime
            refine ⟨⟨owned,?_,?_,?_,valid.inactive,valid.registered,valid.history,valid.publication,?_⟩,True.intro,rfl⟩
            · exact ⟨domain.admitted,domain.children,domain.separated,domain.readonlyBounded⟩
            · exact ⟨native.depths,native.targets,native.views⟩
            · have aligned := valid.alignment
              simp only [Aligned,staged,valid.inactive] at aligned ⊢
              exact aligned
            · exact StructuralArrayExecutionPreservation.unchanged_outer_context_preserves_layout_under_reduced_children_and_monotone_arena
                cfg before.context before.runtime _ valid.layout (fun cell member => children ▸ member) (Nat.le_refl _)
        | true =>
            simp only [enterRuntime,active,↓reduceIte,Bind.bind,Option.bind_eq_some_iff] at entered
            obtain ⟨cursor,registered,same⟩ := entered
            cases same
            cases value with
            | undef | text _ | weak _ =>
                cases released
                change before.runtime.active.isSome = true at active
                rw [inactive] at active
                cases active
            | strong target =>
                obtain ⟨_correct,_one,counter,_decremented,began⟩ :=
                  callback_entry_requires_an_actual_last_owner_decrement cfg.child staged runtime target inactive active released
                let consumed : MixedLifetimeFinalization.Runtime size := { staged with
                  memory := { staged.memory with objects := counter } }
                have consumedDomain : MixedLifetimeCallbackDomain.Domain cfg.child consumed :=
                  ⟨domain.admitted,domain.children,domain.separated,domain.readonlyBounded⟩
                have consumedNative : NativeAlignment cfg.child consumed := ⟨native.depths,native.targets,native.views⟩
                obtain ⟨postDomain,postNative,aligned,history,publication,noPrivate⟩ :=
                  StructuralArrayDequeuePhase.actual_episode_establishes_no_private_callback_capabilities cfg.child
                    consumed runtime consumedDomain consumedNative valid.history valid.publication empty.2.2.2 began
                have boundary := actual_start_establishes_the_framed_callback_boundary cfg.child
                  (retained ++ before.context.roots) runtime cfg.callback cursor owned aligned history publication postDomain postNative registered
                obtain ⟨registrationShape,code⟩ := actual_registration_keeps_the_runtime_and_supplied_code runtime cfg.callback cursor registered
                have episodeShape := MixedLifetimeFinalizationOwnership.actual_episode_has_the_concrete_ownership_publication
                  cfg.child consumed runtime began
                have childSubset : ∀ cell, cell ∈ MixedLifetime.childCells cursor.runtime.memory →
                    cell ∈ MixedLifetime.childCells before.runtime.memory := by
                  intro cell member
                  rw [registrationShape,episodeShape] at member
                  exact children ▸ member
                have length : before.runtime.memory.cells.length ≤ cursor.runtime.memory.cells.length := by
                  rw [registrationShape,episodeShape]
                  change before.runtime.memory.cells.length ≤
                    (before.runtime.memory.cells ++ [some (WeakSlots.Value.strong cfg.child.target)]).length
                  simp only [List.length_append,List.length_singleton]
                  omega
                have layout := StructuralArrayExecutionPreservation.unchanged_outer_context_preserves_layout_under_reduced_children_and_monotone_arena
                  cfg before.context before.runtime cursor.runtime valid.layout childSubset length
                obtain ⟨fresh,started,zero,unpaused,unfinished,argument⟩ :=
                  actual_episode_registers_a_fresh_unpaused_cursor_at_zero cfg.child consumed runtime cfg.callback began
                have sameCursor : fresh = cursor := Option.some.inj (started.symm.trans registered)
                subst fresh
                refine ⟨⟨boundary,code,?_,layout⟩,⟨zero,unpaused,unfinished,argument⟩,rfl⟩
                rw [registrationShape]
                exact noPrivate
  · cases completed

theorem successful_independent_copy_release_has_total_default_cleanup
    {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (before : StructuralArrayLifetime.State size) (execution : Execution size)
    (valid : Ready cfg before retained) (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : StructuralArrayStrongCopies.drop cfg before = some execution) :
    ∃ after, finishDrop cfg before = some after ∧ Ready cfg after retained ∧
      after.context.releases = [] ∧ after.context = before.context := by
  have emptyQueue : before.context.releases = [] := by
    have publication := completed
    unfold StructuralArrayStrongCopies.drop at publication
    split at publication
    · rename_i available
      exact StructuralArrayGuestPublication.available_guest_state_has_no_pending_cleanup before available
    · cases publication
  obtain ⟨post,fresh,contextEq⟩ := actual_independent_copy_release_establishes_the_full_execution_boundary
    cfg before execution valid completed
  have codeLength : cfg.callback.length + 3 = 6 := by rw [defaultCode]; rfl
  cases execution with
  | ready after =>
      change after.context = before.context at contextEq
      have empty : after.context.releases = [] := by rw [contextEq]; exact emptyQueue
      have quiet : (Execution.ready after).quiescent = some after :=
        (inactive_ready_cleanup_is_guest_quiescent_exactly_when_its_queue_is_empty cfg after post).mpr empty
      refine ⟨after,?_,post,empty,contextEq⟩
      simp only [finishDrop,completed,Bind.bind,Option.bind_some]
      rw [driver_is_idle_after_quiescence cfg _ _ (by rw [quiet]; rfl)]
      exact quiet
  | callback context cursor =>
      change context = before.context at contextEq
      obtain ⟨after,returned,ready,sameContext⟩ := fresh_default_callback_returns_to_ready_in_four_steps
        cfg context cursor post defaultCode fresh
      have same : after.context = before.context := sameContext.trans contextEq
      have empty : after.context.releases = [] := by rw [same]; exact emptyQueue
      have quiet : (Execution.ready after).quiescent = some after :=
        (inactive_ready_cleanup_is_guest_quiescent_exactly_when_its_queue_is_empty cfg after ready).mpr empty
      refine ⟨after,?_,ready,empty,same⟩
      simp only [finishDrop,completed,Bind.bind,Option.bind_some]
      rw [codeLength,show 6 = 4 + 2 from rfl,driver_fuel_composes,returned,Option.bind_some]
      rw [driver_is_idle_after_quiescence cfg _ _ (by rw [quiet]; rfl)]
      exact quiet

end PerlLocal.StructuralArrayStrongDropPhase
