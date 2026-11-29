import PerlLocal.CounterAcquire

/-! Counter-driven implementation of the bounded scalar command language.
New contents are acquired before old contents are released. Scope exit restores
its saved cell before the temporary holder's release and destruction observation.
Shared-task scans occur only in specifications and proofs, not this executor. -/
namespace PerlLocal.CounterScopes
open CounterRelease
open CounterAcquire (acquireValue)
open CellOwners (Loc lookup)
open WeakSlots (Value Handle)

def replace {size : Nat} (pool : CellPool.Pool size) (location : Loc) (value : Value) : CellPool.Pool size :=
  { pool with cells := pool.cells.set location (some value) }

def enter {size : Nat} (pool : CellPool.Pool size) (task : Fin size) (value : Value) : CellPool.Pool size :=
  CellPool.commit task { localContext pool task with
    cells := pool.cells ++ [some value], slot := pool.cells.length,
    saved := (pool.tasks task).slot :: (pool.tasks task).saved } pool

def restore {size : Nat} (pool : CellPool.Pool size) (task : Fin size) (old : Loc) (rest : List Loc) : CellPool.Pool size :=
  CellPool.commit task { localContext pool task with slot := old, saved := rest } pool

/-- Raw replacement/entry values have already been evaluated and admitted.
Ordinary copying, especially weak copying, uses the separate copyValue action. -/
def step {size : Nat} (layout : Layout) (task : Fin size) : CellOwners.Action → State size → Option (State size)
  | .write location value, state => match lookup state.pool.cells location with
    | none => none
    | some old => releaseValue layout task old { state with
        pool := replace state.pool location value, objects := acquireValue layout value state.objects }
  | .enter value, state => some { state with
      pool := enter state.pool task value,
      holders := OwnershipCounters.acquire layout.holders state.holders state.pool.cells.length,
      objects := acquireValue layout value state.objects }
  | .leave, state => match (state.pool.tasks task).saved with
    | [] => none
    | old :: rest => releaseCell layout task (state.pool.tasks task).slot
        { state with pool := restore state.pool task old rest }
  | .capture location, state => CounterAcquire.step layout task (.capture location) state
  | .copyValue location, state => CounterAcquire.step layout task (.copyValue location) state
  | .dropCapture, state => CounterRelease.step layout task .dropCapture state
  | .dropExternal, state => CounterRelease.step layout task .dropValue state
  | .output value, state => some { state with pool := { state.pool with events := state.pool.events ++ [.output value] } }

theorem replacement_keeps_holder_counts {size : Nat} (pool : CellPool.Pool size) (location query : Loc) (value : Value) :
    holderCount (replace pool location value) query = holderCount pool query := rfl

theorem replacement_changes_exactly_one_content_owner {size : Nat} (pool : CellPool.Pool size)
    (location : Loc) (old value : Value) (handle : Handle) (occupied : lookup pool.cells location = some old) :
    CellPool.strongCount pool handle + WeakSlots.owns handle value =
      CellPool.strongCount (replace pool location value) handle + WeakSlots.owns handle old := by
  have changed := CellOwners.replacing_cell_changes_only_its_value_ownership pool.cells location old (some value) handle occupied
  simp only [CellOwners.entryOwns, CellPool.strongCount, replace] at changed ⊢
  omega

theorem replacement_refines_kernel {size : Nat} (pool : CellPool.Pool size) (task : Fin size)
    (location : Loc) (old value : Value) (occupied : lookup pool.cells location = some old) :
    CellPool.executeAt task (.write location value) pool = some (scanReleaseValue task old (replace pool location value)) := by
  rw [← scan_value_release_is_kernel_projection]
  rw [commit_over_shared_fields]
  simp only [CellPool.executeAt, CellOwners.execute, CellOwners.writeCell, CellPool.snapshot, occupied, Option.map_some]
  rfl

theorem writes_maintain_exact_counters_and_refine_reference {size : Nat} (layout : Layout)
    (state : State size) (task : Fin size) (location : Loc) (value : Value) (counted : Counted layout state) :
    (step layout task (.write location value) state).map State.pool = CellPool.executeAt task (.write location value) state.pool ∧
    (∀ result, step layout task (.write location value) state = some result → Counted layout result) := by
  cases occupied : lookup state.pool.cells location with
  | none =>
      constructor
      · simp only [step, CellPool.executeAt, CellOwners.execute, CellOwners.writeCell, CellPool.snapshot, occupied, Option.map_none]
      · intro result failed; simp only [step, occupied] at failed; cases failed
  | some old =>
      let installed := { state with pool := replace state.pool location value, objects := acquireValue layout value state.objects }
      have pending : PendingValue layout installed old := by
        constructor
        · intro query; exact counted.1 query
        · intro handle
          change OwnershipCounters.get layout.objects (acquireValue layout value state.objects) handle = _
          rw [CounterAcquire.acquired_value_updates_exactly_its_strong_ownership, counted.2 handle]
          exact replacement_changes_exactly_one_content_owner state.pool location old value handle occupied
      obtain ⟨result, released, accurate, projected⟩ := counter_value_release_refines_scan layout task old installed pending
      have actual : step layout task (.write location value) state = some result := by
        simp only [step, occupied]; exact released
      constructor
      · rw [actual, Option.map_some, projected, replacement_refines_kernel state.pool task location old value occupied]
      · intro next completed; rw [actual] at completed; cases completed; exact accurate

theorem snapshot_after_entry {size : Nat} (pool : CellPool.Pool size) (task : Fin size) (value : Value) :
    CellPool.snapshot (enter pool task value) task = CellOwners.enterLocal value (CellPool.snapshot pool task) :=
  CellPool.snapshot_committed_task pool task (CellOwners.enterLocal value (CellPool.snapshot pool task)) rfl rfl

theorem entry_adds_one_fresh_holder {size : Nat} (pool : CellPool.Pool size) (task : Fin size)
    (value : Value) (query : Loc) :
    holderCount (enter pool task value) query = holderCount pool query + if query = pool.cells.length then 1 else 0 := by
  rw [holder_count_is_snapshot_multiplicity _ task, holder_count_is_snapshot_multiplicity pool task,
    snapshot_after_entry]
  simp only [CellOwners.holders, CellOwners.enterLocal, CellPool.snapshot, occurrences_append, OwnershipCounters.occurrences]
  omega

theorem entry_adds_only_new_content_ownership {size : Nat} (pool : CellPool.Pool size) (task : Fin size)
    (value : Value) (handle : Handle) :
    CellPool.strongCount (enter pool task value) handle = CellPool.strongCount pool handle + WeakSlots.owns handle value := by
  rw [← CellPool.every_snapshot_counts_each_object_owner_once pool task handle,
    ← CellPool.every_snapshot_counts_each_object_owner_once (enter pool task value) task handle, snapshot_after_entry]
  exact CellOwners.localization_adds_only_new_cell_content_owner _ _ _

theorem entry_maintains_exact_counters_and_refines_reference {size : Nat} (layout : Layout)
    (state : State size) (task : Fin size) (value : Value) (counted : Counted layout state) :
    (step layout task (.enter value) state).map State.pool = CellPool.executeAt task (.enter value) state.pool ∧
    (∀ result, step layout task (.enter value) state = some result → Counted layout result) := by
  constructor
  · rfl
  · intro result completed
    cases completed
    constructor
    · intro query
      rw [OwnershipCounters.acquiring_updates_exactly_one_count, entry_adds_one_fresh_holder, counted.1 query]
    · intro handle
      rw [CounterAcquire.acquired_value_updates_exactly_its_strong_ownership, entry_adds_only_new_content_ownership,
        counted.2 handle]

theorem snapshot_after_restoration {size : Nat} (pool : CellPool.Pool size) (task : Fin size)
    (old : Loc) (rest : List Loc) :
    CellPool.snapshot (restore pool task old rest) task = { CellPool.snapshot pool task with slot := old, saved := rest } :=
  CellPool.snapshot_committed_task pool task { CellPool.snapshot pool task with slot := old, saved := rest } rfl rfl

theorem restoration_detaches_exactly_the_temporary_holder {size : Nat} (pool : CellPool.Pool size)
    (task : Fin size) (old : Loc) (rest : List Loc) (saved : (pool.tasks task).saved = old :: rest) (query : Loc) :
    holderCount pool query = holderCount (restore pool task old rest) query + if query = (pool.tasks task).slot then 1 else 0 := by
  rw [holder_count_is_snapshot_multiplicity pool task, holder_count_is_snapshot_multiplicity _ task,
    snapshot_after_restoration]
  simp only [CellOwners.holders, CellPool.snapshot, saved, occurrences_append, OwnershipCounters.occurrences]
  omega

theorem restoration_keeps_content_owners {size : Nat} (pool : CellPool.Pool size) (task : Fin size)
    (old : Loc) (rest : List Loc) (handle : Handle) :
    CellPool.strongCount (restore pool task old rest) handle = CellPool.strongCount pool handle := by
  rw [← CellPool.every_snapshot_counts_each_object_owner_once pool task handle,
    ← CellPool.every_snapshot_counts_each_object_owner_once (restore pool task old rest) task handle,
    snapshot_after_restoration]
  rfl

theorem restoration_refines_kernel {size : Nat} (pool : CellPool.Pool size) (task : Fin size)
    (old : Loc) (rest : List Loc) (value : Value) (saved : (pool.tasks task).saved = old :: rest)
    (occupied : lookup pool.cells (pool.tasks task).slot = some value) :
    CellPool.executeAt task .leave pool = scanReleaseCell task (pool.tasks task).slot (restore pool task old rest) := by
  rw [scan_cell_release_is_kernel_projection (restore pool task old rest) task (pool.tasks task).slot value occupied,
    snapshot_after_restoration]
  unfold restore
  rw [commit_again_to_same_task]
  simp only [CellPool.executeAt, CellOwners.execute, CellOwners.leaveLocal, CellPool.snapshot, saved, Option.map_some]

theorem exit_maintains_exact_counters_and_refines_reference {size : Nat} (layout : Layout)
    (state : State size) (task : Fin size) (counted : Counted layout state) (well : CellPool.Coherent state.pool) :
    (step layout task .leave state).map State.pool = CellPool.executeAt task .leave state.pool ∧
    (∀ result, step layout task .leave state = some result → Counted layout result) := by
  cases saved : (state.pool.tasks task).saved with
  | nil =>
      constructor
      · simp only [step, CellPool.executeAt, CellOwners.execute, CellOwners.leaveLocal, CellPool.snapshot, saved, Option.map_none]
      · intro result failed; simp only [step, saved] at failed; cases failed
  | cons old rest =>
      let restored := { state with pool := restore state.pool task old rest }
      have pending : PendingCell layout restored (state.pool.tasks task).slot := by
        constructor
        · intro query
          rw [← restoration_detaches_exactly_the_temporary_holder state.pool task old rest saved query]
          exact counted.1 query
        · intro handle
          rw [restoration_keeps_content_owners]
          exact counted.2 handle
      obtain ⟨value, occupied⟩ := (well (state.pool.tasks task).slot).mpr ⟨task, List.mem_cons_self⟩
      obtain ⟨result, released, accurate, projected⟩ := counter_cell_release_refines_scan layout task
        (state.pool.tasks task).slot restored value occupied pending
      have actual : step layout task .leave state = some result := by
        simp only [step, saved]; exact released
      constructor
      · change some result.pool = scanReleaseCell task (state.pool.tasks task).slot (restore state.pool task old rest) at projected
        rw [← restoration_refines_kernel state.pool task old rest value saved occupied] at projected
        rw [actual, Option.map_some]
        exact projected
      · intro next completed; rw [actual] at completed; cases completed; exact accurate

theorem every_scalar_step_refines_reference {size : Nat} (layout : Layout) (state : State size)
    (task : Fin size) (action : CellOwners.Action) (counted : Counted layout state) (well : CellPool.Coherent state.pool) :
    (step layout task action state).map State.pool = CellPool.executeAt task action state.pool ∧
    (∀ result, step layout task action state = some result → Counted layout result) := by
  cases action with
  | write location value => exact writes_maintain_exact_counters_and_refine_reference layout state task location value counted
  | enter value => exact entry_maintains_exact_counters_and_refines_reference layout state task value counted
  | leave => exact exit_maintains_exact_counters_and_refines_reference layout state task counted well
  | capture location => exact CounterAcquire.capture_uses_exact_counters_and_refines_reference layout state task location counted
  | copyValue location => exact CounterAcquire.value_copy_uses_exact_counters_and_refines_reference layout state task location counted
  | dropCapture => exact CounterRelease.capture_drop_uses_exact_counters_and_refines_reference layout state task counted well
  | dropExternal => exact CounterRelease.value_drop_uses_exact_counters_and_refines_reference layout state task counted
  | output value =>
      constructor
      · simp only [step, Option.map_some, CellPool.executeAt, CellOwners.execute, CellOwners.emit]
        rw [commit_shared_fields]
        rfl
      · intro result completed; cases completed; exact counted

theorem entry_cannot_collide_with_an_existing_holder {size : Nat} (layout : Layout) (state : State size)
    (task : Fin size) (counted : Counted layout state) (well : CellPool.Coherent state.pool) :
    OwnershipCounters.get layout.holders state.holders state.pool.cells.length = 0 := by
  rw [counted.1, holder_count_zero_iff_snapshot_has_no_holder state.pool task]
  intro held
  have occupied := (CellPool.snapshot_coherence_iff_global_coherence state.pool task).mpr well
  obtain ⟨value, found⟩ := (occupied state.pool.cells.length).mpr held
  have inside := CellOwners.occupied_location_is_within_table state.pool.cells state.pool.cells.length value found
  exact (Nat.lt_irrefl _) inside

theorem a_positive_remaining_counter_prevents_retirement {size : Nat} (layout : Layout)
    (state result : State size) (task : Fin size) (action : CellOwners.Action) (handle : Handle)
    (counted : Counted layout state) (well : CellPool.Coherent state.pool)
    (executed : step layout task action state = some result)
    (remaining : 0 < OwnershipCounters.get layout.objects result.objects handle) :
    result.pool.registry handle = state.pool.registry handle := by
  have refined := every_scalar_step_refines_reference layout state task action counted well
  have projected : CellPool.executeAt task action state.pool = some result.pool := by
    have same := refined.1
    rw [executed, Option.map_some] at same
    exact same.symm
  have exactResult := refined.2 result executed
  rw [exactResult.2] at remaining
  exact CellPool.task_step_cannot_retire_a_globally_owned_referent state.pool result.pool task action handle projected remaining

def run {size : Nat} : Layout → List (Fin size × CellOwners.Action) → State size → Option (State size)
  | _, [], state => some state
  | layout, (task, action) :: rest, state => (step layout task action (select task state)).bind (run layout rest)

theorem finite_scalar_run_refines_reference_and_keeps_exact_counters {size : Nat} (layout : Layout)
    (actions : List (Fin size × CellOwners.Action)) (state : State size) (counted : Counted layout state)
    (well : CellPool.Coherent state.pool) :
    (run layout actions state).map State.pool = CellPool.interleave actions state.pool ∧
    (∀ result, run layout actions state = some result → Counted layout result ∧ CellPool.Coherent result.pool) := by
  induction actions generalizing state with
  | nil =>
      constructor
      · rfl
      · intro result completed; cases completed; exact ⟨counted, well⟩
  | cons action rest ih =>
      obtain ⟨task, action⟩ := action
      let selected := select task state
      have oneStep := every_scalar_step_refines_reference layout selected task action counted well
      cases completed : step layout task action selected with
      | none =>
          have failed : CellPool.executeAt task action selected.pool = none := by
            simpa only [completed, Option.map_none] using oneStep.1.symm
          constructor
          · change ((step layout task action selected).bind (run layout rest)).map State.pool =
              (CellPool.executeAt task action selected.pool).bind (CellPool.interleave rest)
            rw [completed, failed]
            rfl
          · intro result impossible
            change (step layout task action selected).bind (run layout rest) = some result at impossible
            rw [completed] at impossible
            cases impossible
      | some next =>
          have projected : CellPool.executeAt task action selected.pool = some next.pool := by
            simpa only [completed, Option.map_some] using oneStep.1.symm
          have nextCounted := oneStep.2 next completed
          have nextWell := CellPool.actual_task_step_preserves_global_cell_ownership task action selected.pool next.pool well projected
          have restRun := ih next nextCounted nextWell
          constructor
          · change ((step layout task action selected).bind (run layout rest)).map State.pool =
              (CellPool.executeAt task action selected.pool).bind (CellPool.interleave rest)
            rw [completed, projected]
            exact restRun.1
          · intro result finished
            change (step layout task action selected).bind (run layout rest) = some result at finished
            rw [completed] at finished
            exact restRun.2 result finished

end PerlLocal.CounterScopes
