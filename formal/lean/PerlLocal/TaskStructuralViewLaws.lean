import PerlLocal.TaskStructuralViews

namespace PerlLocal.TaskStructuralViewLaws
open TaskStructuralViews StructuralArrayLifetime MixedLifetimeFinalizationLaws

theorem selected_commit_preserves_every_unselected_context (before : Pool) (after : State 2)
    (who : Fin 2) (unselected : who ≠ before.runtime.memory.selected) :
    (commit before after).contexts who = before.contexts who := by
  simp only [commit,ite_eq_right unselected]

theorem selected_commit_uses_the_returned_shared_runtime (before : Pool) (after : State 2) :
    (commit before after).runtime = after.runtime ∧
      (commit before after).contexts before.runtime.memory.selected = after.context := by
  exact ⟨rfl,by simp only [commit,↓reduceIte]⟩

theorem actual_publication_frames_every_unselected_context (cfg : Config)
    (command : TaskStructuralViews.Command) (before after : Pool) (who : Fin 2)
    (unselected : who ≠ before.runtime.memory.selected) (completed : publish cfg command before = some after) :
    after.contexts who = before.contexts who := by
  simp only [publish,Option.map_eq_some_iff] at completed
  obtain ⟨focused,_executed,same⟩ := completed
  cases same
  exact selected_commit_preserves_every_unselected_context before focused who unselected

theorem actual_execution_and_drain_frames_every_unselected_context (cfg : Config)
    (command : TaskStructuralViews.Command) (before after : Pool) (who : Fin 2)
    (unselected : who ≠ before.runtime.memory.selected)
    (completed : TaskStructuralViews.executeAndDrain cfg command before = some after) :
    after.contexts who = before.contexts who := by
  simp only [TaskStructuralViews.executeAndDrain,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨published,_executed,finished,_drained,same⟩ := completed
  cases same
  exact selected_commit_preserves_every_unselected_context before finished who unselected

theorem actual_execution_commits_its_current_returned_runtime (cfg : Config)
    (command : TaskStructuralViews.Command) (before after : Pool)
    (completed : TaskStructuralViews.executeAndDrain cfg command before = some after) :
    ∃ published finished, executeFocused cfg command (focus before) = some published ∧
      StructuralArrayLifetime.finish cfg published = some finished ∧ after.runtime = finished.runtime ∧
      after.contexts before.runtime.memory.selected = finished.context := by
  simp only [TaskStructuralViews.executeAndDrain,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨published,executed,finished,drained,same⟩ := completed
  cases same
  exact ⟨published,finished,executed,drained,selected_commit_uses_the_returned_shared_runtime before finished⟩

theorem pure_switch_preserves_all_stored_structure_and_heap (who : Fin 2) (before after : Pool)
    (completed : TaskStructuralViews.select who before = some after) :
    after.contexts = before.contexts ∧ after.runtime.memory.cells = before.runtime.memory.cells ∧
      after.runtime.memory.holders = before.runtime.memory.holders ∧ after.runtime.memory.objects = before.runtime.memory.objects ∧
      after.runtime.memory.registry = before.runtime.memory.registry ∧ after.runtime.memory.tasks = before.runtime.memory.tasks ∧
      after.runtime.memory.canonical = before.runtime.memory.canonical ∧ after.runtime.memory.events = before.runtime.memory.events ∧
      after.runtime.active = before.runtime.active ∧ after.runtime.invocation = before.runtime.invocation ∧
      after.runtime.arguments = before.runtime.arguments ∧ after.runtime.argumentFrames = before.runtime.argumentFrames ∧
      after.runtime.waiting = before.runtime.waiting ∧ after.runtime.nextTicket = before.runtime.nextTicket ∧
      after.runtime.awaitingStart = before.runtime.awaitingStart ∧ after.runtime.readonly = before.runtime.readonly ∧
      after.runtime.weakArgument = before.runtime.weakArgument ∧ after.runtime.dispatched = before.runtime.dispatched ∧
      after.runtime.memory.observer = before.runtime.memory.observer ∧ after.runtime.memory.selected = who := by
  unfold TaskStructuralViews.select at completed
  split at completed
  · cases completed
  · cases completed
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pure_switch_preserves_global_projected_ownership (cfg : Config) (who : Fin 2) (before after : Pool)
    (owned : Owned cfg before) (completed : TaskStructuralViews.select who before = some after) : Owned cfg after := by
  unfold TaskStructuralViews.select at completed
  split at completed
  · cases completed
  · cases completed
    exact ⟨owned.counted,owned.occupied,owned.objects,owned.live,owned.canonical⟩

theorem selected_root_delta_lifts_to_both_actual_contexts (before : Pool) (after : State 2)
    (removed added : Nat → Nat)
    (delta : ∀ cell, OwnershipCounters.occurrences cell after.context.roots + removed cell =
      OwnershipCounters.occurrences cell (before.contexts before.runtime.memory.selected).roots + added cell) :
    ∀ cell, OwnershipCounters.occurrences cell (structuralRoots (commit before after)) + removed cell =
      OwnershipCounters.occurrences cell (structuralRoots before) + added cell := by
  intro cell
  have localDelta := delta cell
  have different10 : (1 : Fin 2) ≠ 0 := by decide
  have different01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases zero : before.runtime.memory.selected = (0 : Fin 2)
  · simp only [structuralRoots,commit,zero,ite_eq_right different10,↓reduceIte,CounterRelease.occurrences_append] at localDelta ⊢
    omega
  · have nonzero : before.runtime.memory.selected.val ≠ 0 := by
      intro same
      exact zero (Fin.ext same)
    have one : before.runtime.memory.selected = (1 : Fin 2) := Fin.ext (by have bound := before.runtime.memory.selected.isLt; omega)
    simp only [structuralRoots,commit,one,ite_eq_right different01,↓reduceIte,CounterRelease.occurrences_append] at localDelta ⊢
    omega

theorem focused_text_allocation_preserves_global_ownership (cfg : Config) (before : Pool) (after : State 2)
    (text : String) (owned : Owned cfg before)
    (runtime : after.runtime = { before.runtime with memory := { before.runtime.memory with
      cells := before.runtime.memory.cells ++ [some (.text text)]
      holders := OwnershipCounters.acquire cfg.child.keys before.runtime.memory.holders before.runtime.memory.cells.length } })
    (delta : ∀ cell, OwnershipCounters.occurrences cell after.context.roots =
      OwnershipCounters.occurrences cell (before.contexts before.runtime.memory.selected).roots +
        if cell = before.runtime.memory.cells.length then 1 else 0) : Owned cfg (commit before after) := by
  have lifted := selected_root_delta_lifts_to_both_actual_contexts before after (fun _ => 0)
    (fun cell => if cell = before.runtime.memory.cells.length then 1 else 0) (fun cell => by simpa only [Nat.add_zero] using delta cell)
  have nativeRoots : MixedLifetimeFinalization.roots after.runtime = MixedLifetimeFinalization.roots before.runtime := by rw [runtime]; rfl
  change FramedOwnership cfg.child (structuralRoots (commit before after)) after.runtime
  apply MixedLifetimeCallbackPreservation.framed_text_cell_publication_preserves_exact_ownership cfg.child
    (structuralRoots before) (structuralRoots (commit before after)) before.runtime after.runtime text owned
    (by rw [runtime]) (by rw [runtime])
  intro cell
  have balance := lifted cell
  simp only [CounterRelease.occurrences_append,nativeRoots]
  omega

theorem actual_selected_push_preserves_global_ownership (cfg : Config) (before after : Pool)
    (text : String) (owned : Owned cfg before) (completed : publish cfg (.push text) before = some after) : Owned cfg after := by
  simp only [publish,Option.map_eq_some_iff] at completed
  obtain ⟨focused,executed,same⟩ := completed
  cases same
  change StructuralArrayLifetime.push cfg text (focus before) = some focused at executed
  unfold StructuralArrayLifetime.push at executed
  split at executed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at executed
    obtain ⟨memory,freshened,same⟩ := executed
    cases same
    rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication cfg.child (focus before).runtime.memory memory (.text text) freshened]
    apply focused_text_allocation_preserves_global_ownership cfg before _ text owned rfl
    intro cell
    simp only [focus,Context.roots,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,id,
      CounterRelease.occurrences_append,OwnershipCounters.occurrences]
    omega
  · cases executed

theorem actual_selected_localization_preserves_global_ownership (cfg : Config) (before after : Pool)
    (selector : ArrayLocal.Selector) (text : String) (owned : Owned cfg before)
    (completed : publish cfg (.localize selector text) before = some after) : Owned cfg after := by
  simp only [publish,Option.map_eq_some_iff] at completed
  obtain ⟨focused,executed,same⟩ := completed
  cases same
  change StructuralArrayLifetime.enter cfg selector text (focus before) = some focused at executed
  unfold StructuralArrayLifetime.enter at executed
  split at executed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at executed
    obtain ⟨index,resolved,selected,loaded,executed⟩ := executed
    cases selected with
    | none => cases executed
    | some previous =>
        simp only [Option.bind_eq_some_iff] at executed
        obtain ⟨value,_occupied,memory,freshened,same⟩ := executed
        cases same
        rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication cfg.child (focus before).runtime.memory memory (.text text) freshened]
        apply focused_text_allocation_preserves_global_ownership cfg before _ text owned rfl
        intro cell
        have bound := ArrayLocal.resolved_index_is_in_range selector (focus before).context.cells.length index resolved
        have padding : index + 1 - (focus before).context.cells.length = 0 := by omega
        have replacement := StructuralArrayLifetimeLaws.sparse_restoration_counts_the_actual_displaced_scalar
          (focus before).context.cells index before.runtime.memory.cells.length cell
        simp only [padding,List.replicate_zero,List.append_nil,loaded,Option.getD_some,Option.toList_some,
          OwnershipCounters.occurrences,Nat.add_zero] at replacement
        simp only [focus,Context.roots,List.map_cons,MixedLifetime.Frame.cell,CounterRelease.occurrences_append,
          OwnershipCounters.occurrences] at replacement ⊢
        omega
  · cases executed

theorem unchanged_selected_context_keeps_both_root_inventories (before : Pool) (after : State 2)
    (context : after.context = (focus before).context) : structuralRoots (commit before after) = structuralRoots before := by
  have contexts : (commit before after).contexts = before.contexts := by
    funext who
    by_cases selected : who = before.runtime.memory.selected
    · subst who
      simp only [commit,↓reduceIte,context,focus]
    · exact selected_commit_preserves_every_unselected_context before after who selected
  rw [structuralRoots,contexts]
  rfl

theorem actual_selected_plain_write_preserves_global_ownership (cfg : Config) (before after : Pool)
    (index : Nat) (text : String) (owned : Owned cfg before)
    (completed : publish cfg (.write index text) before = some after) : Owned cfg after := by
  simp only [publish,Option.map_eq_some_iff] at completed
  obtain ⟨focused,executed,same⟩ := completed
  cases same
  change writePlain index text (focus before) = some focused at executed
  unfold writePlain at executed
  split at executed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at executed
    obtain ⟨selected,_position,executed⟩ := executed
    cases selected with
    | none => cases executed
    | some cell =>
        simp only [Option.bind_eq_some_iff] at executed
        obtain ⟨old,loaded,executed⟩ := executed
        split at executed
        · rename_i allowed
          cases executed
          let updated : State 2 := { focus before with runtime := { before.runtime with memory := { before.runtime.memory with
            cells := before.runtime.memory.cells.set cell (some (.text text)) } } }
          change FramedOwnership cfg.child (structuralRoots (commit before updated)) updated.runtime
          rw [unchanged_selected_context_keeps_both_root_inventories before updated rfl]
          exact MixedLifetimeCallbackPreservation.framed_replacing_an_actual_plain_payload_with_text_preserves_ownership
            cfg.child (structuralRoots before) before.runtime cell old text owned loaded allowed.1
        · cases executed
  · cases executed

end PerlLocal.TaskStructuralViewLaws
