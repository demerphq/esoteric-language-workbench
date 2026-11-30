import PerlLocal.TaskStructuralViewLaws
import PerlLocal.StructuralArrayTaskFraming

/-! Recompose a protected focused drain over the actual other structural
context. There is one shared runtime, no cached peer ownership summary. -/
namespace PerlLocal.TaskStructuralCleanup
open TaskStructuralViews TaskStructuralViewLaws StructuralArrayLifetime
open StructuralArrayLifetimeLaws StructuralArrayExecutionInvariant
open StructuralArrayTaskFraming MixedLifetimeFinalizationLaws

def peer (who : Fin 2) : Fin 2 := if who = 0 then 1 else 0

def peerRoots (pool : Pool) : List Nat :=
  (pool.contexts (peer pool.runtime.memory.selected)).roots

theorem the_other_context_is_unselected (who : Fin 2) : peer who ≠ who := by
  by_cases zero : who = 0
  · subst who; decide
  · simp only [peer,zero,↓reduceIte]
    exact Ne.symm zero

theorem ambient_and_selected_roots_have_the_exact_global_multiplicity (pool : Pool) (cell : Nat) :
    OwnershipCounters.occurrences cell (peerRoots pool ++ (focus pool).context.roots) =
      OwnershipCounters.occurrences cell (structuralRoots pool) := by
  by_cases zero : pool.runtime.memory.selected = (0 : Fin 2)
  · simp only [peerRoots,peer,focus,structuralRoots,zero,↓reduceIte,CounterRelease.occurrences_append]
    omega
  · have notZero : pool.runtime.memory.selected.val ≠ 0 := by
      intro same
      exact zero (Fin.ext same)
    have one : pool.runtime.memory.selected = (1 : Fin 2) :=
      Fin.ext (by have bound := pool.runtime.memory.selected.isLt; omega)
    have different : (1 : Fin 2) ≠ 0 := by decide
    simp only [peerRoots,peer,focus,structuralRoots,one,ite_eq_right different,CounterRelease.occurrences_append]

theorem global_ownership_is_focused_ownership_with_actual_peer_occurrences
    (cfg : Config) (pool : Pool) :
    Owned cfg pool ↔ FramedOwnership cfg.child (peerRoots pool ++ (focus pool).context.roots) pool.runtime := by
  constructor <;> intro owned
  · refine ⟨?_,owned.occupied,owned.objects,owned.live,owned.canonical⟩
    intro cell
    rw [CounterRelease.occurrences_append,ambient_and_selected_roots_have_the_exact_global_multiplicity,
      ← CounterRelease.occurrences_append]
    exact owned.counted cell
  · refine ⟨?_,owned.occupied,owned.objects,owned.live,owned.canonical⟩
    intro cell
    rw [CounterRelease.occurrences_append,← ambient_and_selected_roots_have_the_exact_global_multiplicity,
      ← CounterRelease.occurrences_append]
    exact owned.counted cell

structure ReadyPool (cfg : Config) (pool : Pool) : Prop where
  focused : Ready cfg (focus pool) (peerRoots pool)
  layouts : ∀ who, AdmittedLayout cfg { context := pool.contexts who,runtime := pool.runtime }
  peerQuiet : ∀ who, who ≠ pool.runtime.memory.selected → (pool.contexts who).releases = []

def drain (cfg : Config) (pool : Pool) : Option Pool :=
  (finish cfg (focus pool)).map (commit pool)

theorem committing_a_task_preserving_result_keeps_actual_peer_roots
    (before : Pool) (after : State 2)
    (selected : after.runtime.memory.selected = before.runtime.memory.selected) :
    peerRoots (commit before after) = peerRoots before := by
  simp only [peerRoots,commit,selected]
  rw [ite_eq_right (the_other_context_is_unselected _)]

theorem focusing_a_task_preserving_commit_recovers_the_entire_returned_state
    (before : Pool) (after : State 2)
    (selected : after.runtime.memory.selected = before.runtime.memory.selected) :
    focus (commit before after) = after := by
  simp only [focus,commit,selected,↓reduceIte]

theorem actual_focused_publication_recomposes_full_pool_readiness
    (cfg : Config) (before : Pool) (after : State 2) (valid : ReadyPool cfg before)
    (ready : Ready cfg after (peerRoots before))
    (footprint : Footprint before.runtime after.runtime) :
    ReadyPool cfg (commit before after) ∧ Owned cfg (commit before after) := by
  have focused := focusing_a_task_preserving_commit_recovers_the_entire_returned_state before after footprint.selected
  have ambient := committing_a_task_preserving_result_keeps_actual_peer_roots before after footprint.selected
  have readyAfter : Ready cfg (focus (commit before after)) (peerRoots (commit before after)) := by
    rw [focused,ambient]
    exact ready
  refine ⟨⟨readyAfter,?_,?_⟩,?_⟩
  · intro who
    by_cases selected : who = before.runtime.memory.selected
    · subst who
      have context := (selected_commit_uses_the_returned_shared_runtime before after).2
      rw [context]
      exact ready.layout
    · rw [selected_commit_preserves_every_unselected_context before after who selected]
      exact StructuralArrayExecutionPreservation.unchanged_outer_context_preserves_layout_under_reduced_children_and_monotone_arena
        cfg (before.contexts who) before.runtime after.runtime (valid.layouts who) footprint.children footprint.length
  · intro who unselected
    change who ≠ after.runtime.memory.selected at unselected
    rw [footprint.selected] at unselected
    rw [selected_commit_preserves_every_unselected_context before after who unselected]
    exact valid.peerQuiet who unselected
  · exact (global_ownership_is_focused_ownership_with_actual_peer_occurrences cfg _).mpr readyAfter.ownership

theorem actual_protected_drain_recomposes_full_pool_readiness
    (cfg : Config) (before : Pool) (after : State 2) (valid : ReadyPool cfg before)
    (ready : Ready cfg after (peerRoots before)) (empty : after.context.releases = [])
    (footprint : Footprint before.runtime after.runtime) :
    ReadyPool cfg (commit before after) ∧
      ((focus (commit before after)).context.releases = []) ∧ Owned cfg (commit before after) := by
  have post := actual_focused_publication_recomposes_full_pool_readiness cfg before after valid ready footprint
  refine ⟨post.1,?_,post.2⟩
  rw [focusing_a_task_preserving_commit_recovers_the_entire_returned_state before after footprint.selected]
  exact empty

theorem admitted_pool_cleanup_is_total_without_enumerating_peer_roots_at_release
    (cfg : Config) (before : Pool) (valid : ReadyPool cfg before)
    (defaultCode : cfg.callback = [.observe,.clear,.finish]) :
    ∃ after, drain cfg before = some after ∧ ReadyPool cfg after ∧
      (focus after).context.releases = [] ∧ Owned cfg after ∧
      after.runtime.memory.selected = before.runtime.memory.selected ∧
      (∀ who, who ≠ before.runtime.memory.selected → after.contexts who = before.contexts who) := by
  obtain ⟨finished,completed,ready,empty,footprint⟩ :=
    admitted_ready_drain_is_total_with_fixed_peer_roots_and_releasing_task
      cfg (focus before) valid.focused defaultCode
  obtain ⟨post,quiet,owned⟩ := actual_protected_drain_recomposes_full_pool_readiness
    cfg before finished valid ready empty footprint
  refine ⟨commit before finished,?_,post,quiet,owned,footprint.selected,?_⟩
  · simp only [drain,completed,Option.map_some]
  · intro who unselected
    exact selected_commit_preserves_every_unselected_context before finished who unselected

theorem admitted_quiescent_switch_is_total_and_preserves_full_pool_readiness
    (cfg : Config) (who : Fin 2) (before : Pool) (valid : ReadyPool cfg before)
    (quiet : (focus before).context.releases = []) :
    ∃ after, TaskStructuralViews.select who before = some after ∧ ReadyPool cfg after ∧
      (focus after).context.releases = [] ∧ Owned cfg after ∧
      after.runtime.memory.selected = who ∧ after.contexts = before.contexts := by
  have allQuiet : ∀ task, (before.contexts task).releases = [] := by
    intro task
    by_cases selected : task = before.runtime.memory.selected
    · subst task; exact quiet
    · exact valid.peerQuiet task selected
  let after : Pool := { before with runtime := { before.runtime with
    memory := MixedLifetime.select who before.runtime.memory } }
  have inactive : before.runtime.active = none := valid.focused.inactive
  have switched : TaskStructuralViews.select who before = some after := by
    simp only [TaskStructuralViews.select,inactive,Option.isSome_none,
      Bool.false_eq_true,show (before.contexts before.runtime.memory.selected).releases = [] from quiet,
      ne_self_iff_false,or_self,↓reduceIte]
    simp only [after,inactive]
  have ownedBefore : Owned cfg before :=
    (global_ownership_is_focused_ownership_with_actual_peer_occurrences cfg before).mpr valid.focused.ownership
  have owned := pure_switch_preserves_global_projected_ownership cfg who before after ownedBefore switched
  have focusedOwned := (global_ownership_is_focused_ownership_with_actual_peer_occurrences cfg after).mp owned
  have layouts : ∀ task, AdmittedLayout cfg { context := after.contexts task,runtime := after.runtime } := by
    intro task
    have old := valid.layouts task
    exact ⟨old.distinct,old.retained,old.frames,old.separated,old.observerBounded⟩
  have ready : ReadyPool cfg after := by
    refine ⟨?_,layouts,fun task _ => allQuiet task⟩
    refine ⟨focusedOwned,?_,?_,?_,valid.focused.inactive,
      valid.focused.registered,valid.focused.history,valid.focused.publication,layouts _⟩
    · have old := valid.focused.domain
      exact ⟨old.admitted,old.children,old.separated,old.readonlyBounded⟩
    · have old := valid.focused.native
      exact ⟨old.depths,old.targets,old.views⟩
    · have aligned := valid.focused.alignment
      change MixedLifetimeCallbackCursor.Aligned cfg.child after.runtime
      simp only [MixedLifetimeCallbackCursor.Aligned,focus,inactive,after] at aligned ⊢
      exact aligned
  exact ⟨after,switched,ready,allQuiet who,owned,rfl,rfl⟩

end PerlLocal.TaskStructuralCleanup
