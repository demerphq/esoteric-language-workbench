import PerlLocal.StructuralArrayStrongCopies

namespace PerlLocal.StructuralArrayStrongCopyLaws
open StructuralArrayLifetime StructuralArrayStrongCopies StructuralArrayExecutionInvariant
open MixedLifetimeFinalizationLaws MixedLifetimePreservation
open MixedLifetimeCallbackPreservation MixedLifetimeCallbackContext

theorem native_independent_strong_copy_preserves_framed_ownership
    (cfg : MixedLifetime.Config) (retained : List Nat)
    (before : MixedLifetimeFinalization.Runtime size) (acquired : MixedLifetime.State size)
    (owned : FramedOwnership cfg retained before)
    (acquisition : MixedLifetime.acquireValue cfg (.strong cfg.target) before.memory = some acquired) :
    let task := acquired.tasks acquired.selected
    let memory := MixedLifetime.setTask acquired { task with copies := .strong cfg.target :: task.copies }
    FramedOwnership cfg retained { before with memory } := by
  have alive : before.memory.registry cfg.target = true := by
    simp only [MixedLifetime.acquireValue] at acquisition
    split at acquisition
    · rename_i allowed
      exact allowed.2
    · cases acquisition
  have acquiredEq := acquisition_changes_only_the_target_counter cfg before.memory acquired (.strong cfg.target) acquisition
  have counter := acquired_counter_matches_incoming_strong_occurrence cfg before.memory acquired (.strong cfg.target) acquisition
  rw [acquiredEq] at counter ⊢
  let next : MixedLifetime.Task := { before.memory.tasks before.memory.selected with
    copies := .strong cfg.target :: (before.memory.tasks before.memory.selected).copies }
  let memory := MixedLifetime.setTask before.memory next
  let result : MixedLifetimeFinalization.Runtime size := { before with memory := { memory with
    objects := acquiredObjects (.strong cfg.target) before.memory.objects } }
  change FramedOwnership cfg retained result
  have roots := task_update_with_the_same_roots_keeps_global_inventory before.memory next rfl
  have rootSame : MixedLifetimeFinalization.roots result = MixedLifetimeFinalization.roots before := by
    change MixedLifetime.roots memory ++ MixedLifetimeFinalization.continuationRoots before = _
    rw [roots]; rfl
  have delta : MixedLifetime.owners cfg result.memory = MixedLifetime.owners cfg before.memory + 1 := by
    have balance := task_update_object_balance cfg before.memory next
    have frames : next.frameOwners = (before.memory.tasks before.memory.selected).frameOwners := rfl
    have copies : WeakSlots.count cfg.target next.copies = 1 + WeakSlots.count cfg.target (before.memory.tasks before.memory.selected).copies := by
      simp only [next,WeakSlots.count,WeakSlots.owns,↓reduceIte]
    rw [frames,copies] at balance
    change MixedLifetime.owners cfg result.memory + _ = _ at balance
    omega
  refine ⟨?_,owned.occupied,?_,?_,owned.canonical⟩
  · intro cell
    change OwnershipCounters.get cfg.keys before.memory.holders cell = _
    rw [rootSame]; exact owned.counted cell
  · change OwnershipCounters.get TargetLifetime.encoding (acquiredObjects (.strong cfg.target) before.memory.objects) () = _
    rw [counter,owned.objects,delta]
    simp only [WeakSlots.owns,↓reduceIte]
  · change before.memory.registry cfg.target = decide (0 < MixedLifetime.owners cfg result.memory ∨ before.active.isSome = true)
    rw [alive]
    apply Eq.symm
    apply decide_eq_true
    apply Or.inl
    rw [delta]
    omega

theorem actual_selected_strong_copy_publishes_full_ready
    {retained : List Nat} (cfg : Config) (index : Nat) (before after : State size)
    (valid : Ready cfg before retained) (completed : copyAt cfg index before = some after) :
    Ready cfg after retained ∧ after.context = before.context := by
  unfold copyAt at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨selected,_position,completed⟩ := completed
    cases selected with
    | none => cases completed
    | some cell =>
        simp only [Option.bind_eq_some_iff] at completed
        obtain ⟨value,_loaded,completed⟩ := completed
        cases value with
        | undef | text _ | weak _ => cases completed
        | strong target =>
            simp only [Option.bind_eq_some_iff] at completed
            obtain ⟨acquired,acquisition,same⟩ := completed
            have correct : target = cfg.child.target := by
              simp only [MixedLifetime.acquireValue] at acquisition
              split at acquisition
              · rename_i allowed; exact allowed.1
              · cases acquisition
            subst target
            cases same
            have owned := native_independent_strong_copy_preserves_framed_ownership cfg.child
              (retained ++ before.context.roots) before.runtime acquired valid.ownership acquisition
            have shape := acquisition_changes_only_the_target_counter cfg.child before.runtime.memory acquired (.strong cfg.child.target) acquisition
            rw [shape] at owned ⊢
            have context := register_update_retains_context_and_supported_domain cfg.child before.runtime
              { before.runtime.memory.tasks before.runtime.memory.selected with copies := .strong cfg.child.target ::
                (before.runtime.memory.tasks before.runtime.memory.selected).copies }
              (acquiredObjects (.strong cfg.child.target) before.runtime.memory.objects) rfl rfl valid.domain
            refine ⟨⟨owned,context.2.2,?_,?_,valid.inactive,valid.registered,valid.history,valid.publication,?_⟩,rfl⟩
            · exact unchanged_context_preserves_native_view_alignment cfg.child before.runtime _ context.1 valid.native
            · have aligned := valid.alignment
              simp only [MixedLifetimeCallbackCursor.Aligned,valid.inactive] at aligned ⊢
              exact aligned
            · exact StructuralArrayExecutionPreservation.unchanged_outer_context_preserves_layout_under_reduced_children_and_monotone_arena
                cfg before.context before.runtime _ valid.layout
                (fun child member => (unchanged_context_keeps_the_exact_child_inventory before.runtime _ context.1) ▸ member)
                (Nat.le_refl _)
  · cases completed

end PerlLocal.StructuralArrayStrongCopyLaws
