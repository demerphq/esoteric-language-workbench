import PerlLocal.CounterRelease

/-! Incremental scalar-holder and copied-value acquisition, composed with
counter-driven release. All owner folds below are proof specifications only.
Weak copying consults the current shared registry in this atomic model. -/
namespace PerlLocal.CounterAcquire
open CounterRelease
open CellOwners (Loc lookup)
open WeakSlots (Handle Value)

/-- Add one value occurrence, independently of how many aliases hold its cell. -/
def acquireValue (layout : Layout) (value : Value) (objects : OwnershipCounters.Table) : OwnershipCounters.Table :=
  match value with
  | .strong handle => OwnershipCounters.acquire layout.objects objects handle
  | _ => objects

theorem acquired_value_updates_exactly_its_strong_ownership (layout : Layout) (value : Value)
    (objects : OwnershipCounters.Table) (handle : Handle) :
    OwnershipCounters.get layout.objects (acquireValue layout value objects) handle =
      OwnershipCounters.get layout.objects objects handle + WeakSlots.owns handle value := by
  cases value with
  | undef => exact (Nat.add_zero _).symm
  | text text => exact (Nat.add_zero _).symm
  | weak target => exact (Nat.add_zero _).symm
  | strong target =>
      exact (OwnershipCounters.acquiring_updates_exactly_one_count _ _ _ _).trans
        (congrArg (fun count => OwnershipCounters.get layout.objects objects handle + count)
          (strong_ownership_is_a_single_occurrence handle target).symm)

inductive Action where
  | capture (location : Loc)
  | copyValue (location : Loc)
  | release (action : CounterRelease.Action)

def Action.reference : Action → CellOwners.Action
  | .capture location => .capture location
  | .copyValue location => .copyValue location
  | .release action => action.reference

/-- Only occupied admitted cells can be captured/copied. No task enumeration,
reference snapshot or global strong-count calculation occurs here. -/
def step {size : Nat} (layout : Layout) (task : Fin size) : Action → State size → Option (State size)
  | .capture location, state => match lookup state.pool.cells location with
    | none => none
    | some _ => some { state with
        pool := popCapture state.pool task (location :: (state.pool.tasks task).captured),
        holders := OwnershipCounters.acquire layout.holders state.holders location }
  | .copyValue location, state => match lookup state.pool.cells location with
    | none => none
    | some old =>
      let value := WeakSlots.copyValue state.pool.registry old
      some { state with
        pool := popValue state.pool task (value :: (state.pool.tasks task).external),
        objects := acquireValue layout value state.objects }
  | .release action, state => CounterRelease.step layout task action state

theorem capture_adds_exactly_one_real_holder {size : Nat} (pool : CellPool.Pool size)
    (task : Fin size) (location query : Loc) :
    holderCount (popCapture pool task (location :: (pool.tasks task).captured)) query =
      holderCount pool query + if query = location then 1 else 0 := by
  rw [holder_count_is_snapshot_multiplicity _ task, holder_count_is_snapshot_multiplicity pool task,
    snapshot_after_capture_pop]
  simp only [CellOwners.holders, CellPool.snapshot, occurrences_append, OwnershipCounters.occurrences]
  omega

theorem copied_value_adds_exactly_one_real_occurrence {size : Nat} (pool : CellPool.Pool size)
    (task : Fin size) (value : Value) (handle : Handle) :
    CellPool.strongCount (popValue pool task (value :: (pool.tasks task).external)) handle =
      CellPool.strongCount pool handle + WeakSlots.owns handle value := by
  rw [← CellPool.every_snapshot_counts_each_object_owner_once pool task handle,
    ← CellPool.every_snapshot_counts_each_object_owner_once (popValue pool task _) task handle,
    snapshot_after_value_pop]
  simp only [CellOwners.strongCount, CellPool.snapshot, WeakSlots.count]
  omega

theorem capture_uses_exact_counters_and_refines_reference {size : Nat} (layout : Layout)
    (state : State size) (task : Fin size) (location : Loc) (counted : Counted layout state) :
    (step layout task (.capture location) state).map State.pool = CellPool.executeAt task (.capture location) state.pool ∧
    (∀ result, step layout task (.capture location) state = some result → Counted layout result) := by
  cases occupied : lookup state.pool.cells location with
  | none =>
      constructor
      · simp only [step, Option.map_none, CellPool.executeAt,
          CellOwners.execute, CellOwners.captureCell, CellPool.snapshot, occupied, Option.map_none]
      · intro result failed
        simp only [step, occupied] at failed
        cases failed
  | some old =>
      constructor
      · simp only [step, Option.map_some, CellPool.executeAt,
          CellOwners.execute, CellOwners.captureCell, CellPool.snapshot, occupied, Option.map_some]
        rfl
      · intro result completed
        simp only [step, occupied, Option.some.injEq] at completed
        subst result
        constructor
        · intro query
          rw [OwnershipCounters.acquiring_updates_exactly_one_count, capture_adds_exactly_one_real_holder,
            counted.1 query]
        · intro handle
          rw [capture_pop_does_not_copy_or_release_values]
          exact counted.2 handle

theorem value_copy_uses_exact_counters_and_refines_reference {size : Nat} (layout : Layout)
    (state : State size) (task : Fin size) (location : Loc) (counted : Counted layout state) :
    (step layout task (.copyValue location) state).map State.pool = CellPool.executeAt task (.copyValue location) state.pool ∧
    (∀ result, step layout task (.copyValue location) state = some result → Counted layout result) := by
  cases occupied : lookup state.pool.cells location with
  | none =>
      constructor
      · simp only [step, Option.map_none, CellPool.executeAt,
          CellOwners.execute, CellOwners.copyCellValue, CellPool.snapshot, occupied, Option.map_none]
      · intro result failed
        simp only [step, occupied] at failed
        cases failed
  | some old =>
      constructor
      · simp only [step, Option.map_some, CellPool.executeAt,
          CellOwners.execute, CellOwners.copyCellValue, CellPool.snapshot, occupied, Option.map_some]
        rfl
      · intro result completed
        simp only [step, occupied, Option.some.injEq] at completed
        subst result
        constructor
        · intro query
          rw [value_pop_keeps_cell_holder_counts]
          exact counted.1 query
        · intro handle
          rw [acquired_value_updates_exactly_its_strong_ownership, copied_value_adds_exactly_one_real_occurrence,
            counted.2 handle]

theorem supported_step_refines_reference {size : Nat} (layout : Layout) (state : State size)
    (task : Fin size) (action : Action) (counted : Counted layout state) (well : CellPool.Coherent state.pool) :
    (step layout task action state).map State.pool = CellPool.executeAt task action.reference state.pool ∧
    (∀ result, step layout task action state = some result → Counted layout result) := by
  cases action with
  | capture location => exact capture_uses_exact_counters_and_refines_reference layout state task location counted
  | copyValue location => exact value_copy_uses_exact_counters_and_refines_reference layout state task location counted
  | release action => exact CounterRelease.supported_step_refines_reference layout state task action counted well

def run {size : Nat} : Layout → List (Fin size × Action) → State size → Option (State size)
  | _, [], state => some state
  | layout, (task, action) :: rest, state => (step layout task action (select task state)).bind (run layout rest)

def referenceActions {size : Nat} (actions : List (Fin size × Action)) : List (Fin size × CellOwners.Action) :=
  actions.map fun (task, action) => (task, action.reference)

theorem finite_acquire_release_run_refines_reference_and_keeps_exact_counters {size : Nat} (layout : Layout)
    (actions : List (Fin size × Action)) (state : State size) (counted : Counted layout state)
    (well : CellPool.Coherent state.pool) :
    (run layout actions state).map State.pool = CellPool.interleave (referenceActions actions) state.pool ∧
    (∀ result, run layout actions state = some result → Counted layout result ∧ CellPool.Coherent result.pool) := by
  induction actions generalizing state with
  | nil =>
      constructor
      · rfl
      · intro result completed; cases completed; exact ⟨counted, well⟩
  | cons action rest ih =>
      obtain ⟨task, action⟩ := action
      let selected := select task state
      have oneStep := supported_step_refines_reference layout selected task action counted well
      cases completed : step layout task action selected with
      | none =>
          have failed : CellPool.executeAt task action.reference selected.pool = none := by
            simpa only [completed, Option.map_none] using oneStep.1.symm
          constructor
          · change ((step layout task action selected).bind (run layout rest)).map State.pool =
              (CellPool.executeAt task action.reference selected.pool).bind (CellPool.interleave (referenceActions rest))
            rw [completed, failed]
            rfl
          · intro result impossible
            change (step layout task action selected).bind (run layout rest) = some result at impossible
            rw [completed] at impossible
            cases impossible
      | some next =>
          have projected : CellPool.executeAt task action.reference selected.pool = some next.pool := by
            simpa only [completed, Option.map_some] using oneStep.1.symm
          have nextCounted := oneStep.2 next completed
          have nextWell := CellPool.actual_task_step_preserves_global_cell_ownership task action.reference selected.pool next.pool well projected
          have restRun := ih next nextCounted nextWell
          constructor
          · change ((step layout task action selected).bind (run layout rest)).map State.pool =
              (CellPool.executeAt task action.reference selected.pool).bind (CellPool.interleave (referenceActions rest))
            rw [completed, projected]
            exact restRun.1
          · intro result finished
            change (step layout task action selected).bind (run layout rest) = some result at finished
            rw [completed] at finished
            exact restRun.2 result finished

end PerlLocal.CounterAcquire
