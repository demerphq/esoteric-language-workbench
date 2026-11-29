import PerlLocal.CounterAcquire
import PerlLocal.CounterReleaseExamples

namespace PerlLocal.CounterAcquireExamples
open CounterRelease (State Counted bootstrap)
open CounterAcquire
open CellPoolExamples (a b object)
open WeakSlots (Value)
set_option maxRecDepth 16384

def layout := CounterReleaseExamples.layout

/-- Bootstrap before the new alias or value copy, not after. Entry and initial
cross-task sharing still use the reference preparation model. -/
def initial : Option (State 2) := CellPoolExamples.shared.map (bootstrap layout)

/-- Resolve an existing capture register at execution time. Capture indices
can shift after an acquisition, so source identity is never substituted. -/
def captureFrom (source : Fin 2) (index : Nat) (target : Fin 2) (state : State 2) : Option (State 2) := do
  let location ← CellPoolExamples.capturedLocation source index state.pool
  step layout target (.capture location) (CounterRelease.select target state)

def copyFrom (source : Fin 2) (index : Nat) (target : Fin 2) (state : State 2) : Option (State 2) := do
  let location ← CellPoolExamples.capturedLocation source index state.pool
  step layout target (.copyValue location) (CounterRelease.select target state)

def duplicated : Option (State 2) := initial.bind (captureFrom b 0 a)

theorem alias_acquisition_counts_holders_without_copying_the_value :
    duplicated.map (fun state => OwnershipCounters.get layout.holders state.holders 3) = some 3 ∧
    duplicated.map (fun state => OwnershipCounters.get layout.objects state.objects object) = some 1 ∧
    (duplicated.bind (CounterRelease.step layout a .dropCapture)).map (fun state =>
      OwnershipCounters.get layout.holders state.holders 3) = some 2 := by decide

/-- Selected shared fixture has a strong temporary cell retained by A's binding
and B's capture, plus B's weak observer. Preserve one independent strong value,
then leave A's local scope with the reference executor before one bootstrap. -/
def retainedValue : Option (State 2) := (CellPoolExamples.suspended a).map (bootstrap layout)

/-- Drop B's temporary-cell alias using the counter path. The independent A
value is now the last strong owner. B capture 0 is the weak observer. -/
def lastValue : Option (State 2) := retainedValue.bind fun state =>
  step layout b (.release .dropCapture) (CounterRelease.select b state)

def copyWeakBeforeRelease : Option (State 2) := do
  let state ← lastValue
  let state ← copyFrom b 0 b state
  step layout a (.release .dropValue) (CounterRelease.select a state)

def copyWeakAfterRelease : Option (State 2) := do
  let state ← lastValue
  let state ← step layout a (.release .dropValue) (CounterRelease.select a state)
  copyFrom b 0 b state

theorem copying_a_live_weak_keeps_the_object_alive :
    copyWeakBeforeRelease.map (fun state => (state.pool.tasks b).external) = some [.strong object] ∧
    copyWeakBeforeRelease.map (fun state => OwnershipCounters.get layout.objects state.objects object) = some 1 ∧
    copyWeakBeforeRelease.map (fun state => CellPoolExamples.effects state.pool) = some [] := by decide

theorem copying_an_expired_weak_pushes_undef_without_revival :
    copyWeakAfterRelease.map (fun state => (state.pool.tasks b).external) = some [.undef] ∧
    copyWeakAfterRelease.map (fun state => OwnershipCounters.get layout.objects state.objects object) = some 0 ∧
    copyWeakAfterRelease.map (fun state => state.pool.registry object) = some false ∧
    copyWeakAfterRelease.map (fun state => CellPoolExamples.effects state.pool) = some ["destroy/visible=base-a"] := by decide

theorem dropping_the_acquired_copy_destroys_only_if_it_was_strong :
    (copyWeakBeforeRelease.bind (CounterRelease.step layout b .dropValue)).map
      (fun state => CellPoolExamples.effects state.pool) = some ["destroy/visible=base-b"] ∧
    (copyWeakAfterRelease.bind (CounterRelease.step layout b .dropValue)).map
      (fun state => CellPoolExamples.effects state.pool) = some ["destroy/visible=base-a"] := by decide

/-- Closed controls distinguish an occupied undef cell from a missing cell. -/
def undefInitial : State 2 := bootstrap layout CellPoolExamples.initial

theorem occupied_undef_can_be_captured_and_copied :
    (step layout a (.capture 2) undefInitial).isSome = true ∧
    (step layout a (.copyValue 2) undefInitial).map (fun state => (state.pool.tasks a).external) = some [.undef] := by decide

theorem missing_cell_rejects_both_acquisitions :
    step layout a (.capture 3) undefInitial = none ∧
    step layout a (.copyValue 3) undefInitial = none := by decide

theorem tombstoned_cell_rejects_both_acquisitions :
    lastValue.isSome = true ∧
    lastValue.bind (step layout a (.capture 3)) = none ∧
    lastValue.bind (step layout a (.copyValue 3)) = none := by decide

/-- The same valid bootstrapped state executes arbitrary acquire/release
schedules with no rebuilding of either counter table. -/
theorem mixed_runs_keep_exact_counts_and_cell_topology (actions : List (Fin 2 × Action)) :
    ∀ result, run layout actions undefInitial = some result → Counted layout result ∧ CellPool.Coherent result.pool := by
  exact (finite_acquire_release_run_refines_reference_and_keeps_exact_counters layout actions undefInitial
    (CounterRelease.bootstrap_counts_all_owners_once layout CellPoolExamples.initial)
    CellPoolExamples.initial_is_coherent).2

/-- The weak-copy fixtures also start from genuinely coherent counted state,
not just a table populated over an unchecked prepared pool. -/
theorem last_value_preparation_has_exact_counts_and_coherent_cells :
    ∀ state, lastValue = some state → Counted layout state ∧ CellPool.Coherent state.pool := by
  intro state completed
  cases prepared : CellPoolExamples.suspended a with
  | none =>
      simp only [lastValue, retainedValue, prepared, Option.map_none, Option.bind_none] at completed
      cases completed
  | some pool =>
      simp only [lastValue, retainedValue, prepared, Option.map_some, Option.bind_some] at completed
      let initial := CounterRelease.select b (bootstrap layout pool)
      have counted : Counted layout initial := CounterRelease.bootstrap_counts_all_owners_once layout pool
      have well : CellPool.Coherent initial.pool := CellPoolExamples.suspended_execution_is_coherent a pool prepared
      have oneStep := supported_step_refines_reference layout initial b (.release .dropCapture) counted well
      have projected : CellPool.executeAt b .dropCapture initial.pool = some state.pool := by
        have same := oneStep.1
        rw [completed, Option.map_some] at same
        exact same.symm
      exact ⟨oneStep.2 state completed,
        CellPool.actual_task_step_preserves_global_cell_ownership b .dropCapture initial.pool state.pool well projected⟩

end PerlLocal.CounterAcquireExamples
