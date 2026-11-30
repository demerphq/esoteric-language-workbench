import PerlLocal.StructuralArrayGuestPublication
import PerlLocal.StructuralArrayLifetimeExamples

/-! An admitted guest program publishes and drains actual source operations.
Only the initial language heap is certified; all later Ready states derive
through generic guest publication and total cleanup. -/
namespace PerlLocal.StructuralArrayGuestExamples
open StructuralArrayLifetime StructuralArrayExecutionInvariant MixedLifetimeCallbackCursor
open StructuralArrayGuestPublication
open StructuralArrayLifetimeExamples (config initial entered shiftedStage shifted restoredStage restored poppedStage popped)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def commands : List StructuralArrayGuestPublication.Command :=
  [.localize (.fromStart 1) "temp",.shift,.leave,.pop]

theorem initial_language_heap_is_admitted_ready : Ready config initial := by
  have roles := StructuralArrayLifetimeExamples.every_executed_structural_boundary_has_admitted_child_and_outer_roles .initial
  refine ⟨StructuralArrayLifetimeExamples.every_actual_structural_boundary_has_exact_shared_heap_ownership .initial,
    roles.1,?_,?_,rfl,rfl,?_,?_,roles.2⟩
  · refine ⟨?_,?_,?_⟩
    · intro who
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who
      rfl
    · intro who frame impossible
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who
      cases impossible
    · intro who
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who
      rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · intro identity impossible
    cases impossible
  · exact ⟨List.Pairwise.nil,True.intro⟩

theorem source_local_shift_leave_pop_program_is_admitted : AdmittedProgram config commands initial := by
  refine ⟨entered,rfl,?_⟩
  change AdmittedProgram config [.shift,.leave,.pop] entered
  refine ⟨shiftedStage,rfl,?_⟩
  change AdmittedProgram config [.leave,.pop] shifted
  refine ⟨restoredStage,rfl,?_⟩
  change AdmittedProgram config [.pop] restored
  exact ⟨poppedStage,rfl,True.intro⟩

theorem actual_guest_program_reaches_the_oracle_compared_state_with_full_ready :
    runGuestProgram config commands initial = some popped ∧ Ready config popped ∧
      popped.context.releases = [] := by
  obtain ⟨actual,executed,ready,empty⟩ := admitted_finite_guest_program_is_total_and_returns_ready
    config commands initial initial_language_heap_is_admitted_ready rfl rfl source_local_shift_leave_pop_program_is_admitted
  have expected : runGuestProgram config commands initial = some popped := rfl
  have same : actual = popped := Option.some.inj (executed.symm.trans expected)
  subst actual
  exact ⟨expected,ready,empty⟩

end PerlLocal.StructuralArrayGuestExamples
