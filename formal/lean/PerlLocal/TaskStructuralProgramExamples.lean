import PerlLocal.TaskStructuralProgram
import PerlLocal.TaskStructuralViewExamples

/-! The whole SV1 interleaving derives full readiness from one admitted initial
heap; closed operation equations establish publication support, not endpoints. -/
namespace PerlLocal.TaskStructuralProgramExamples
open TaskStructuralViews TaskStructuralCleanup TaskStructuralProgram StructuralArrayLifetime
open TaskStructuralViewExamples
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def actions : List Action := [
  .guest (.observe 2),.guest (.localize (.fromStart 1) "t"),.select 1,
  .guest .shift,.guest (.write 0 "B+"),.select 0,.guest .shift,.guest .leave,
  .select 1,.guest .pop]

theorem initial_two_task_language_heap_is_admitted_ready : ReadyPool config initial := by
  have layouts : ∀ who, StructuralArrayLifetimeLaws.AdmittedLayout config
      { context := initial.contexts who,runtime := initial.runtime } := by
    intro who
    have context : initial.contexts who = initial.contexts 0 := rfl
    rw [context]
    exact ⟨by decide,by decide,by decide,by decide,by decide⟩
  refine ⟨?_,layouts,fun _ _ => rfl⟩
  refine ⟨(global_ownership_is_focused_ownership_with_actual_peer_occurrences config initial).mp
    (every_interleaved_boundary_has_exact_global_ownership .initial),?_,?_,?_,rfl,rfl,?_,?_,layouts _⟩
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · refine ⟨?_,?_,?_⟩
    · intro who; rfl
    · intro who frame impossible; cases impossible
    · intro who; rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · intro identity impossible; cases impossible
  · exact ⟨List.Pairwise.nil,True.intro⟩

theorem full_interleaving_has_actual_guest_publication_support : Admitted config actions initial := by
  refine ⟨⟨watched,rfl⟩,?_⟩
  change Admitted config [.guest (.localize (.fromStart 1) "t"),.select 1,
    .guest .shift,.guest (.write 0 "B+"),.select 0,.guest .shift,.guest .leave,.select 1,.guest .pop] watched
  refine ⟨⟨localized,rfl⟩,?_⟩
  change Admitted config [.guest .shift,.guest (.write 0 "B+"),.select 0,
    .guest .shift,.guest .leave,.select 1,.guest .pop] selectedPeer
  refine ⟨⟨(publish config .shift selectedPeer).getD initial,rfl⟩,?_⟩
  change Admitted config [.guest (.write 0 "B+"),.select 0,.guest .shift,.guest .leave,.select 1,.guest .pop] peerShifted
  refine ⟨⟨peerWrote,rfl⟩,?_⟩
  change Admitted config [.guest .shift,.guest .leave,.select 1,.guest .pop] resumed
  refine ⟨⟨(publish config .shift resumed).getD initial,rfl⟩,?_⟩
  change Admitted config [.guest .leave,.select 1,.guest .pop] ownShifted
  refine ⟨⟨(publish config .leave ownShifted).getD initial,rfl⟩,?_⟩
  change Admitted config [.guest .pop] peerResumed
  exact ⟨⟨popStage,rfl⟩,True.intro⟩

theorem full_shared_runtime_interleaving_derives_its_final_ready_pool :
    run config actions initial = some completed ∧ ReadyPool config completed ∧
      (focus completed).context.releases = [] ∧ Owned config completed := by
  obtain ⟨actual,executed,ready,empty,owned⟩ :=
    admitted_finite_interleaving_is_total_and_preserves_full_pool_readiness config actions initial
      initial_two_task_language_heap_is_admitted_ready rfl rfl full_interleaving_has_actual_guest_publication_support
  have expected : run config actions initial = some completed := rfl
  have same : actual = completed := Option.some.inj (executed.symm.trans expected)
  subst actual
  exact ⟨expected,ready,empty,owned⟩

end PerlLocal.TaskStructuralProgramExamples
