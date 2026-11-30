import PerlLocal.TaskStructuralCleanup
import PerlLocal.StructuralArrayLifetimeExamples

/-! Separate peer scalar aliases from independent strong payloads. Only the
initial heap is certified; the general protected drain proves its endpoint. -/
namespace PerlLocal.TaskStructuralCleanupExamples
open TaskStructuralViews TaskStructuralCleanup StructuralArrayLifetime
open StructuralArrayExecutionInvariant MixedLifetimeFinalizationLaws
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def input (independent : Bool) : Pool :=
  let source := TaskStructuralViews.bootstrap config
    [some (.weak config.child.target),some (.strong config.child.target),
      if independent then some (.strong config.child.target) else none,some (.text "c")]
    [3] []
  let contexts : Fin 2 → StructuralArrayLifetime.Context := fun who =>
    if who = 0 then { object := config.outer,cells := [],releases := [1],scalarObserver := some 1 }
    else { object := config.outer,cells := [some (if independent then 2 else 1)] }
  let seeded : Pool := { source with contexts }
  { seeded with runtime := { seeded.runtime with memory := { seeded.runtime.memory with
    holders := OwnershipCounters.fromKeys config.child.keys
      (structuralRoots seeded ++ MixedLifetimeFinalization.roots seeded.runtime) } } }

def result (independent : Bool) : Pool := (drain config (input independent)).getD (input independent)

theorem both_initial_peer_controls_have_exact_global_ownership (independent : Bool) :
    Owned config (input independent) := by
  have counts : ∀ cell, OwnershipCounters.get config.child.keys (input independent).runtime.memory.holders cell =
      OwnershipCounters.occurrences cell
        (structuralRoots (input independent) ++ MixedLifetimeFinalization.roots (input independent).runtime) := by
    intro cell
    exact OwnershipCounters.initialized_table_is_exact config.child.keys _ cell
  refine ⟨counts,?_,?_,?_,?_⟩
  · intro cell
    rw [counts]
    cases independent <;> (rcases cell with _ | (_ | (_ | (_ | cell))) <;> rfl)
  · cases independent <;> rfl
  · cases independent <;> rfl
  · cases independent <;> rfl

theorem both_initial_peer_controls_are_admitted_ready_pools (independent : Bool) :
    ReadyPool config (input independent) := by
  have layouts : ∀ who, StructuralArrayLifetimeLaws.AdmittedLayout config
      { context := (input independent).contexts who,runtime := (input independent).runtime } := by
    intro who
    by_cases zero : who = (0 : Fin 2)
    · subst who
      cases independent <;> exact ⟨by decide,by decide,by decide,by decide,by decide⟩
    · have nonzero : who.val ≠ 0 := by intro same; exact zero (Fin.ext same)
      have one : who = (1 : Fin 2) := Fin.ext (by have bound := who.isLt; omega)
      subst who
      cases independent <;> exact ⟨by decide,by decide,by decide,by decide,by decide⟩
  refine ⟨?_,layouts,?_⟩
  · refine ⟨(global_ownership_is_focused_ownership_with_actual_peer_occurrences config _).mp
      (both_initial_peer_controls_have_exact_global_ownership independent),?_,?_,?_,rfl,rfl,?_,?_,layouts _⟩
    · cases independent <;> exact ⟨by decide,by decide,by decide,by decide⟩
    · refine ⟨?_,?_,?_⟩
      · intro who; cases independent <;> rfl
      · intro who frame impossible
        change frame ∈ [] at impossible
        cases impossible
      · intro who; cases independent <;> rfl
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · intro identity impossible
      cases impossible
    · exact ⟨List.Pairwise.nil,True.intro⟩
  · intro who unselected
    change who ≠ (0 : Fin 2) at unselected
    simp only [input,ite_eq_right unselected]

theorem both_actual_peer_control_drains_derive_full_pool_readiness (independent : Bool) :
    drain config (input independent) = some (result independent) ∧
      ReadyPool config (result independent) ∧ Owned config (result independent) ∧
      (focus (result independent)).context.releases = [] ∧
      (result independent).runtime.memory.selected = (0 : Fin 2) := by
  obtain ⟨actual,completed,ready,empty,owned,selected,_peers⟩ :=
    admitted_pool_cleanup_is_total_without_enumerating_peer_roots_at_release
      config (input independent) (both_initial_peer_controls_are_admitted_ready_pools independent) rfl
  have same : result independent = actual := by unfold result; rw [completed]; rfl
  rw [same]
  exact ⟨completed,ready,owned,empty,selected⟩

theorem peer_alias_of_the_same_scalar_prevents_detachment :
    CellOwners.lookup (result false).runtime.memory.cells 1 = some (.strong config.child.target) ∧
      OwnershipCounters.get config.child.keys (result false).runtime.memory.holders 1 = 1 ∧
      OwnershipCounters.get TargetLifetime.encoding (result false).runtime.memory.objects () = 1 ∧
      (result false).runtime.active = none ∧ (result false).runtime.memory.events = [] ∧
      (result false).contexts 1 = (input false).contexts 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem peer_independent_payload_permits_detachment_but_prevents_finalization :
    CellOwners.lookup (result true).runtime.memory.cells 1 = none ∧
      CellOwners.lookup (result true).runtime.memory.cells 2 = some (.strong config.child.target) ∧
      OwnershipCounters.get config.child.keys (result true).runtime.memory.holders 1 = 0 ∧
      OwnershipCounters.get TargetLifetime.encoding (result true).runtime.memory.objects () = 1 ∧
      scalarWeakAlive (result true) 0 = false ∧ objectWeakAlive (result true) = true ∧
      (result true).runtime.active = none ∧ (result true).runtime.memory.events = [] ∧
      (result true).contexts 1 = (input true).contexts 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end PerlLocal.TaskStructuralCleanupExamples
