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

theorem actual_protected_drain_recomposes_full_pool_readiness
    (cfg : Config) (before : Pool) (after : State 2) (valid : ReadyPool cfg before)
    (ready : Ready cfg after (peerRoots before)) (empty : after.context.releases = [])
    (footprint : Footprint before.runtime after.runtime) :
    ReadyPool cfg (commit before after) ∧
      ((focus (commit before after)).context.releases = []) ∧
      Owned cfg (commit before after) := by
  have focused := focusing_a_task_preserving_commit_recovers_the_entire_returned_state before after footprint.selected
  have ambient := committing_a_task_preserving_result_keeps_actual_peer_roots before after footprint.selected
  have readyAfter : Ready cfg (focus (commit before after)) (peerRoots (commit before after)) := by
    rw [focused,ambient]
    exact ready
  refine ⟨⟨readyAfter,?_,?_⟩,?_,?_⟩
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
  · rw [focused]; exact empty
  · exact (global_ownership_is_focused_ownership_with_actual_peer_occurrences cfg _).mpr readyAfter.ownership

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

end PerlLocal.TaskStructuralCleanup
