import PerlLocal.ElementOwners

/-! Aggregate holders are projected into the scalar specification's saved
ledger only for proof. Fast release does not inspect that metadata, so it
commutes with projection without requiring runtime ledger flattening. -/
namespace PerlLocal.OwnerProjection
open CounterRelease
open CellOwners (Loc)

def pool {size : Nat} (roots : Fin size → List Loc) (before : CellPool.Pool size) : CellPool.Pool size :=
  { before with tasks := fun task => { before.tasks task with saved := roots task } }

def state {size : Nat} (roots : Fin size → List Loc) (before : CounterRelease.State size) : CounterRelease.State size :=
  { before with pool := pool roots before.pool }

theorem projecting_commit {size : Nat} (roots : Fin size → List Loc) (before : CellPool.Pool size)
    (task : Fin size) (current : CellOwners.State) :
    pool roots (CellPool.commit task current before) =
      CellPool.commit task { current with saved := roots task } (pool roots before) := by
  unfold pool CellPool.commit
  congr 1
  funext peer
  by_cases same : peer = task
  · subst peer; simp only [↓reduceIte, CellPool.payload]
  · simp only [ite_eq_right same]

theorem projecting_pop_capture {size : Nat} (roots : Fin size → List Loc) (before : CellPool.Pool size)
    (task : Fin size) (rest : List Loc) :
    pool roots (popCapture before task rest) = popCapture (pool roots before) task rest := by
  unfold popCapture
  rw [projecting_commit]
  rfl

theorem projecting_pop_value {size : Nat} (roots : Fin size → List Loc) (before : CellPool.Pool size)
    (task : Fin size) (rest : List WeakSlots.Value) :
    pool roots (popValue before task rest) = popValue (pool roots before) task rest := by
  unfold popValue
  rw [projecting_commit]
  rfl

theorem release_value_commutes_with_projection {size : Nat} (layout : Layout) (roots : Fin size → List Loc)
    (before : CounterRelease.State size) (task : Fin size) (old : WeakSlots.Value) :
    releaseValue layout task old (state roots before) = (releaseValue layout task old before).map (state roots) := by
  cases old with
  | undef => rfl
  | text value => rfl
  | weak handle => rfl
  | strong handle =>
      cases released : OwnershipCounters.release layout.objects before.objects handle with
      | none => simp only [releaseValue, state, released]; rfl
      | some pair =>
          obtain ⟨objects, last⟩ := pair
          cases last <;> simp only [releaseValue, state, released] <;> rfl

theorem release_cell_commutes_with_projection {size : Nat} (layout : Layout) (roots : Fin size → List Loc)
    (before : CounterRelease.State size) (task : Fin size) (location : Loc) :
    releaseCell layout task location (state roots before) = (releaseCell layout task location before).map (state roots) := by
  cases released : OwnershipCounters.release layout.holders before.holders location with
  | none => simp only [releaseCell, state, released]; rfl
  | some pair =>
      obtain ⟨holders, last⟩ := pair
      cases last with
      | false => simp only [releaseCell, state, released]; rfl
      | true =>
          cases occupied : CellOwners.lookup before.pool.cells location with
          | none => simp only [releaseCell, state, pool, released, occupied]; rfl
          | some old =>
              simp only [releaseCell, state, pool, released, occupied]
              let dropped : CounterRelease.State size := { before with
                holders, pool := { before.pool with cells := before.pool.cells.set location none } }
              change releaseValue layout task old (state roots dropped) = (releaseValue layout task old dropped).map (state roots)
              exact release_value_commutes_with_projection layout roots dropped task old

theorem scalar_step_commutes_with_projection {size : Nat} (layout : Layout) (roots : Fin size → List Loc)
    (before : CounterRelease.State size) (task : Fin size) (action : ElementOwners.Scalar) :
    CounterScopes.step layout task action.action (state roots before) =
      (CounterScopes.step layout task action.action before).map (state roots) := by
  cases action with
  | capture location =>
      cases occupied : CellOwners.lookup before.pool.cells location with
      | none => simp only [ElementOwners.Scalar.action, CounterScopes.step, CounterAcquire.step, state, pool, occupied]; rfl
      | some old =>
          simp only [ElementOwners.Scalar.action, CounterScopes.step, CounterAcquire.step, state, pool, occupied]
          change some ({
              pool := popCapture (pool roots before.pool) task (location :: (before.pool.tasks task).captured),
              holders := OwnershipCounters.acquire layout.holders before.holders location, objects := before.objects } : CounterRelease.State size) =
            some (state roots { before with
              pool := popCapture before.pool task (location :: (before.pool.tasks task).captured),
              holders := OwnershipCounters.acquire layout.holders before.holders location })
          unfold state
          rw [projecting_pop_capture]
  | copyValue location =>
      cases occupied : CellOwners.lookup before.pool.cells location with
      | none => simp only [ElementOwners.Scalar.action, CounterScopes.step, CounterAcquire.step, state, pool, occupied]; rfl
      | some old =>
          simp only [ElementOwners.Scalar.action, CounterScopes.step, CounterAcquire.step, state, pool, occupied]
          let value := WeakSlots.copyValue before.pool.registry old
          change some ({
              pool := popValue (pool roots before.pool) task (value :: (before.pool.tasks task).external),
              holders := before.holders, objects := CounterAcquire.acquireValue layout value before.objects } : CounterRelease.State size) =
            some (state roots { before with
              pool := popValue before.pool task (value :: (before.pool.tasks task).external),
              objects := CounterAcquire.acquireValue layout value before.objects })
          unfold state
          rw [projecting_pop_value]
  | write location value =>
      cases occupied : CellOwners.lookup before.pool.cells location with
      | none => simp only [ElementOwners.Scalar.action, CounterScopes.step, state, pool, occupied]; rfl
      | some old =>
          simp only [ElementOwners.Scalar.action, CounterScopes.step, state, pool, occupied]
          exact release_value_commutes_with_projection layout roots { before with
            pool := CounterScopes.replace before.pool location value, objects := CounterAcquire.acquireValue layout value before.objects } task old
  | dropCapture =>
      cases captured : (before.pool.tasks task).captured with
      | nil => simp only [ElementOwners.Scalar.action, CounterScopes.step, CounterRelease.step, state, pool, captured]; rfl
      | cons location rest =>
          simp only [ElementOwners.Scalar.action, CounterScopes.step, CounterRelease.step, state, pool, captured]
          change releaseCell layout task location { before with pool := popCapture (pool roots before.pool) task rest } = _
          rw [← projecting_pop_capture]
          exact release_cell_commutes_with_projection layout roots { before with pool := popCapture before.pool task rest } task location
  | dropValue =>
      cases external : (before.pool.tasks task).external with
      | nil => simp only [ElementOwners.Scalar.action, CounterScopes.step, CounterRelease.step, state, pool, external]; rfl
      | cons old rest =>
          simp only [ElementOwners.Scalar.action, CounterScopes.step, CounterRelease.step, state, pool, external]
          change releaseValue layout task old { before with pool := popValue (pool roots before.pool) task rest } = _
          rw [← projecting_pop_value]
          exact release_value_commutes_with_projection layout roots { before with pool := popValue before.pool task rest } task old

theorem value_release_keeps_task_payloads {size : Nat} (layout : Layout) (before after : CounterRelease.State size)
    (task : Fin size) (value : WeakSlots.Value) (executed : releaseValue layout task value before = some after) :
    after.pool.tasks = before.pool.tasks := by
  cases value with
  | undef => cases executed; rfl
  | text text => cases executed; rfl
  | weak handle => cases executed; rfl
  | strong handle =>
      cases released : OwnershipCounters.release layout.objects before.objects handle with
      | none => simp only [releaseValue, released] at executed; cases executed
      | some pair =>
          obtain ⟨objects, last⟩ := pair
          cases last <;> simp only [releaseValue, released] at executed <;> cases executed <;> rfl

theorem cell_release_keeps_task_payloads {size : Nat} (layout : Layout) (before after : CounterRelease.State size)
    (task : Fin size) (cell : Loc) (executed : releaseCell layout task cell before = some after) :
    after.pool.tasks = before.pool.tasks := by
  cases released : OwnershipCounters.release layout.holders before.holders cell with
  | none => simp only [releaseCell, released] at executed; cases executed
  | some pair =>
      obtain ⟨holders, last⟩ := pair
      cases last with
      | false => simp only [releaseCell, released] at executed; cases executed; rfl
      | true =>
          cases found : CellOwners.lookup before.pool.cells cell with
          | none => simp only [releaseCell, released, found] at executed; cases executed
          | some value =>
              simp only [releaseCell, released, found] at executed
              let dropped : CounterRelease.State size := { before with
                holders, pool := { before.pool with cells := before.pool.cells.set cell none } }
              change releaseValue layout task value dropped = some after at executed
              exact value_release_keeps_task_payloads layout dropped after task value executed

theorem scan_cell_release_preserves_remaining_liveness {size : Nat} (before after : CellPool.Pool size)
    (task : Fin size) (cell : Loc) (value : WeakSlots.Value) (handle : WeakSlots.Handle)
    (occupied : CellOwners.lookup before.cells cell = some value)
    (projected : some after = scanReleaseCell task cell before) (remaining : 0 < CellPool.strongCount after handle) :
    after.registry handle = before.registry handle := by
  have equal := Option.some.inj (projected.trans (scan_cell_release_is_kernel_projection before task cell value occupied))
  rw [equal] at remaining ⊢
  have readOnly := CellOwners.releasing_cell_keeps_peer_summaries cell (CellPool.snapshot before task)
  have counts := CellPool.every_snapshot_counts_each_object_owner_once
    (CellPool.commit task (CellOwners.releaseCell cell (CellPool.snapshot before task)) before) task handle
  rw [CellPool.snapshot_committed_task before task _ readOnly.1 readOnly.2] at counts
  have positive : 0 < CellOwners.strongCount (CellOwners.releaseCell cell (CellPool.snapshot before task)) handle := by
    rw [counts]; exact remaining
  exact CellOwners.releasing_cell_preserves_liveness_of_remaining_owners cell (CellPool.snapshot before task) handle positive

end PerlLocal.OwnerProjection
