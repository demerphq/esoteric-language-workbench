import PerlLocal.StructuralArrayStrongDropPhase
import PerlLocal.StructuralArrayTaskFraming

/-! Independent release after a completed array mutation observes ordinary
current length. Samples belong to this interval; native event history remains
in the single returned runtime. -/
namespace PerlLocal.StructuralArrayCompletedCopyRelease
open StructuralArrayLifetime StructuralArrayExecutionInvariant StructuralArrayStrongDropPhase

def source (before : StructuralArrayLengthStaging.State) : StructuralArrayLifetime.State := {
  context := StructuralArrayLifetimeLaws.contextOf before.execution
  runtime := StructuralArrayTaskFraming.runtimeOf before.execution }

def entryLengths : Execution → List Nat
  | .ready _ => []
  | .callback context _ => [context.cells.length]

structure Result where
  state : StructuralArrayLifetime.State
  entries : List Nat

def release (cfg : Config) (before : StructuralArrayLengthStaging.State) : Option Result := do
  if before.plan.completed && before.execution.quiescent.isSome then
    let execution ← StructuralArrayStrongCopies.drop cfg (source before)
    let driven ← drive cfg (cfg.callback.length + 3) execution
    let state ← driven.quiescent
    some { state,entries := entryLengths execution }
  else none

theorem quiescent_source_recovers_full_ready
    {retained : List Nat} (cfg : Config) (before : StructuralArrayLengthStaging.State)
    (valid : Valid cfg before.execution retained) (quiet : before.execution.quiescent.isSome = true) :
    Ready cfg (source before) retained := by
  cases execution : before.execution with
  | callback _ _ => simp only [execution,Execution.quiescent] at quiet; cases quiet
  | ready raw =>
      have ready : Ready cfg raw retained := by simpa only [execution,Valid] using valid
      have same : source before = raw := by simp only [source,StructuralArrayTaskFraming.runtimeOf,execution,StructuralArrayLifetimeLaws.contextOf]
      rw [same]; exact ready

theorem supported_completed_release_has_total_valid_cleanup
    {retained : List Nat} (cfg : Config) (before : StructuralArrayLengthStaging.State)
    (execution : Execution) (valid : Valid cfg before.execution retained)
    (completed : before.plan.completed = true) (quiet : before.execution.quiescent.isSome = true)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (publication : StructuralArrayStrongCopies.drop cfg (source before) = some execution) :
    ∃ after, release cfg before = some after ∧ Ready cfg after.state retained ∧
      after.state.context.releases = [] ∧ after.state.context = (source before).context ∧
      after.entries = entryLengths execution := by
  have ready := quiescent_source_recovers_full_ready cfg before valid quiet
  obtain ⟨state,finished,post,empty,context⟩ :=
    successful_independent_copy_release_has_total_default_cleanup cfg (source before) execution ready defaultCode publication
  simp only [StructuralArrayStrongCopies.finishDrop,publication,Bind.bind,Option.bind_some,Option.bind_eq_some_iff] at finished
  obtain ⟨driven,trace,atEnd⟩ := finished
  refine ⟨{ state,entries := entryLengths execution },?_,post,empty,context,rfl⟩
  simp only [release,completed,quiet,Bool.true_and,↓reduceIte,Bind.bind,publication,trace,atEnd,Option.bind_some]

theorem successful_completed_release_derives_full_ready
    {retained : List Nat} (cfg : Config) (before : StructuralArrayLengthStaging.State) (after : Result)
    (valid : Valid cfg before.execution retained) (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (finished : release cfg before = some after) :
    Ready cfg after.state retained ∧ after.state.context.releases = [] ∧
      after.state.context = (source before).context := by
  have actual := finished
  unfold release at actual
  split at actual
  · rename_i available
    have guards := (Bool.and_eq_true _ _).mp available
    simp only [Bind.bind,Option.bind_eq_some_iff] at actual
    obtain ⟨execution,publication,_driven,_trace,_state,_atEnd,_same⟩ := actual
    obtain ⟨expected,completed,ready,empty,context,_⟩ := supported_completed_release_has_total_valid_cleanup
      cfg before execution valid guards.1 guards.2 defaultCode publication
    have same : expected = after := Option.some.inj (completed.symm.trans finished)
    subst expected
    exact ⟨ready,empty,context⟩
  · cases actual

end PerlLocal.StructuralArrayCompletedCopyRelease
