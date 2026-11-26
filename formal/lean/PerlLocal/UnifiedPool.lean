import PerlLocal.UnifiedScopes

/-! Shared cell allocation with task-private hash/array views and one tagged
cleanup stack per task. Commands are abstract atomic steps; maps, lists and
natural IDs are specification representations, not a parallel allocator/GC. -/

namespace PerlLocal.UnifiedPool
open Places AggregateViews MixedPaths UnifiedScopes

structure Task where
  hashView : View := .empty
  arrays : ArrayView := .empty
  captured : List Loc := []
  pending : List UnifiedScopes.Frame := []
  restored : List UnifiedScopes.Frame := []
  reason : UnifiedScopes.Reason := .normal
  blocked : Bool := false

structure Pool where
  heap : Heap
  next : Loc
  baseArrays : ObjectId → Shape
  tasks : Nat → Task
  selected : Nat := 0

def snapshot (pool : Pool) (task : Nat) : UnifiedScopes.State where
  machine := {
    core := {
      state := { heap := pool.heap, scope := { view := (pool.tasks task).hashView } }
      next := pool.next
      captured := (pool.tasks task).captured }
    baseArrays := pool.baseArrays
    arrays := (pool.tasks task).arrays }
  pending := (pool.tasks task).pending
  restored := (pool.tasks task).restored
  reason := (pool.tasks task).reason
  blocked := (pool.tasks task).blocked

def payload (state : UnifiedScopes.State) : Task where
  hashView := state.machine.core.state.scope.view
  arrays := state.machine.arrays
  captured := state.machine.core.captured
  pending := state.pending
  restored := state.restored
  reason := state.reason
  blocked := state.blocked

def WellFormed (pool : Pool) : Prop := ∀ task, UnifiedScopes.WellFormed (snapshot pool task)

def setShape (encoding : MixedPaths.Encoding) (object : ObjectId) (cells : Shape)
    (state : UnifiedScopes.State) : UnifiedScopes.State :=
  { state with machine := MixedPaths.setShape encoding state.machine object cells }

def grow (encoding : MixedPaths.Encoding) (front : Bool) (object : ObjectId) (value : Datum)
    (state : UnifiedScopes.State) : UnifiedScopes.State :=
  let old := shape encoding state.machine object
  let allocated := MixedPaths.allocate value state.machine
  { state with
    machine := MixedPaths.setShape encoding allocated object
      (if front then state.machine.core.next :: old else old ++ [state.machine.core.next]) }

theorem setting_bounded_shape_preserves_allocation (encoding : MixedPaths.Encoding) (object : ObjectId)
    (cells : Shape) (state : UnifiedScopes.State) (well : UnifiedScopes.WellFormed state)
    (bound : ShapeBound state.machine.core.next cells) : UnifiedScopes.WellFormed (setShape encoding object cells state) :=
  ⟨MixedPaths.setting_bounded_shape_preserves_allocation encoding state.machine object cells well.machine bound,
    well.legacyEmpty, well.pending⟩

theorem growth_preserves_allocation (encoding : MixedPaths.Encoding) (front : Bool) (object : ObjectId)
    (value : Datum) (state : UnifiedScopes.State) (well : UnifiedScopes.WellFormed state) :
    UnifiedScopes.WellFormed (grow encoding front object value state) := by
  have old := selected_shape_is_allocated encoding state.machine object well.machine
  constructor
  · apply MixedPaths.setting_bounded_shape_preserves_allocation
    · exact allocation_preserves_all_array_roots state.machine value well.machine
    · intro location member
      cases front with
      | true =>
          simp at member
          rcases member with equal | member
          · subst location; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (old location member)
      | false =>
          simp only [Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at member
          rcases member with member | equal
          · exact Nat.lt_succ_of_lt (old location member)
          · subst location; exact Nat.lt_succ_self _
  · exact well.legacyEmpty
  · intro frame member
    exact frame_bound_monotone _ _ frame (Nat.le_succ _) (well.pending frame member)

inductive Command where
  | enterHash (object : ObjectId) (key : String) (value : Datum)
  | enterArray (object : ObjectId) (selector : ArrayLocal.Selector) (value : Datum)
  | captureHash (object : ObjectId) (key : String)
  | captureArray (object : ObjectId) (selector : ArrayLocal.Selector)
  | writeCaptured (index : Nat) (value : Datum)
  | grow (front : Bool) (object : ObjectId) (value : Datum)
  | clearArray (object : ObjectId)
  | setReason (reason : UnifiedScopes.Reason)
  | unwind

def accept (result : Option UnifiedScopes.State) (before : UnifiedScopes.State) : UnifiedScopes.State :=
  result.getD { before with blocked := true }

def performRaw (encoding : MixedPaths.Encoding) : Command → UnifiedScopes.State → UnifiedScopes.State
  | .enterHash object key value, state => UnifiedScopes.enterHash encoding (.hashElement object key) value state
  | .enterArray object selector value, state => accept (UnifiedScopes.enterArray encoding object selector value state) state
  | .captureHash object key, state => UnifiedScopes.captureHash encoding object key state
  | .captureArray object selector, state => accept (UnifiedScopes.captureArray encoding object selector state) state
  | .writeCaptured index value, state => UnifiedScopes.writeCaptured index value state
  | .grow front object value, state => grow encoding front object value state
  | .clearArray object, state => setShape encoding object [] state
  | .setReason reason, state => { state with reason }
  | .unwind, state => unwindStep encoding state

/-- Unsupported commands block only this task. All subsequent commands for
that task are absorbed; preconditions are checked before any allocation. -/
def perform (encoding : MixedPaths.Encoding) (command : Command) (state : UnifiedScopes.State) : UnifiedScopes.State :=
  if state.blocked then state else performRaw encoding command state

theorem raw_command_preserves_allocation (encoding : MixedPaths.Encoding) (command : Command)
    (state : UnifiedScopes.State) (well : UnifiedScopes.WellFormed state) :
    UnifiedScopes.WellFormed (performRaw encoding command state) := by
  cases command with
  | enterHash object key value => exact hash_entry_preserves_allocation encoding _ value state well
  | enterArray object selector value =>
      cases entered : UnifiedScopes.enterArray encoding object selector value state with
      | none =>
          simp only [performRaw, accept, entered, Option.getD_none]
          exact ⟨well.machine, well.legacyEmpty, well.pending⟩
      | some result =>
          simpa [performRaw, accept, entered] using array_entry_preserves_allocation encoding object selector value state result well entered
  | captureHash object key => exact hash_capture_preserves_allocation encoding object key state well
  | captureArray object selector =>
      cases captured : UnifiedScopes.captureArray encoding object selector state with
      | none =>
          simp only [performRaw, accept, captured, Option.getD_none]
          exact ⟨well.machine, well.legacyEmpty, well.pending⟩
      | some result =>
          simpa [performRaw, accept, captured] using array_capture_preserves_allocation encoding object selector state result well captured
  | writeCaptured index value => exact captured_write_preserves_allocation index value state well
  | grow front object value => exact growth_preserves_allocation encoding front object value state well
  | clearArray object => exact setting_bounded_shape_preserves_allocation encoding object [] state well (by intro l member; cases member)
  | setReason reason => exact ⟨well.machine, well.legacyEmpty, well.pending⟩
  | unwind => exact unwind_step_preserves_allocation encoding state well

theorem command_preserves_allocation (encoding : MixedPaths.Encoding) (command : Command)
    (state : UnifiedScopes.State) (well : UnifiedScopes.WellFormed state) :
    UnifiedScopes.WellFormed (perform encoding command state) := by
  cases blocked : state.blocked <;> simp only [perform, blocked]
  · exact raw_command_preserves_allocation encoding command state well
  · exact well

/-- Properties needed to update every peer's bounds when a command changes
the shared cell heap/supply. Base bindings/shapes remain fixed. -/
theorem raw_command_shared_properties (encoding : MixedPaths.Encoding) (command : Command) (state : UnifiedScopes.State) :
    (performRaw encoding command state).machine.core.state.heap.entries = state.machine.core.state.heap.entries ∧
    (performRaw encoding command state).machine.baseArrays = state.machine.baseArrays ∧
    state.machine.core.next ≤ (performRaw encoding command state).machine.core.next := by
  cases command with
  | enterHash object key value => exact ⟨rfl, rfl, Nat.le_succ _⟩
  | enterArray object selector value =>
      cases index : ArrayLocal.resolveIndex selector (shape encoding state.machine object).length with
      | none => simp [performRaw, UnifiedScopes.enterArray, index, accept]
      | some position =>
          cases previous : ArrayLocal.getAt (shape encoding state.machine object) position <;>
            simp [performRaw, UnifiedScopes.enterArray, index, previous, accept, MixedPaths.allocate, HashAllocation.allocate,
              MixedPaths.setShape, HashScopes.setCell]
  | captureHash object key =>
      cases selected : entry state.machine.core.state.heap encoding.entries state.machine.core.state.scope.view (.hashElement object key) <;>
        simp [performRaw, UnifiedScopes.captureHash, selected, UnifiedScopes.captureCell]
  | captureArray object selector =>
      cases index : ArrayLocal.resolveIndex selector (shape encoding state.machine object).length with
      | none => simp [performRaw, UnifiedScopes.captureArray, index, accept]
      | some position =>
          cases previous : ArrayLocal.getAt (shape encoding state.machine object) position <;>
            simp [performRaw, UnifiedScopes.captureArray, index, previous, accept, UnifiedScopes.captureCell]
  | writeCaptured index value =>
      cases root : state.machine.core.captured[index]? <;>
        simp [performRaw, UnifiedScopes.writeCaptured, HashAllocation.writeCaptured, root, HashScopes.setCell]
  | grow front object value => exact ⟨rfl, rfl, Nat.le_succ _⟩
  | clearArray object => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | setReason reason => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | unwind =>
      have kept := unwind_step_keeps_current_heap_and_supply encoding state
      refine ⟨congrArg Heap.entries kept.1, ?_, Nat.le_of_eq kept.2.symm⟩
      cases blocked : state.blocked with
      | true => simp [performRaw, unwindStep, blocked]
      | false =>
          cases pending : state.pending with
          | nil => simp [performRaw, unwindStep, blocked, pending]
          | cons frame rest =>
              cases restored : restoreFrame encoding frame state.machine with
              | none => simp [performRaw, unwindStep, blocked, pending, restored]
              | some result =>
                  cases frame with
                  | hash key saved => simp [restoreFrame] at restored; subst result; simp [performRaw, unwindStep, blocked, pending, restoreFrame]
                  | array object selector previous =>
                      cases outcome : ArrayLocal.restore { selector, previous } (shape encoding state.machine object) with
                      | none => simp [restoreFrame, outcome] at restored
                      | some cells => simp [restoreFrame, outcome] at restored; subst result
                                      simp [performRaw, unwindStep, blocked, pending, restoreFrame, outcome, MixedPaths.setShape]

theorem command_shared_properties (encoding : MixedPaths.Encoding) (command : Command) (state : UnifiedScopes.State) :
    (perform encoding command state).machine.core.state.heap.entries = state.machine.core.state.heap.entries ∧
    (perform encoding command state).machine.baseArrays = state.machine.baseArrays ∧
    state.machine.core.next ≤ (perform encoding command state).machine.core.next := by
  cases blocked : state.blocked <;> simp only [perform, blocked]
  · exact raw_command_shared_properties encoding command state
  · exact ⟨rfl, rfl, Nat.le_refl _⟩

def commit (task : Nat) (result : UnifiedScopes.State) (pool : Pool) : Pool :=
  { pool with
    heap := result.machine.core.state.heap
    next := result.machine.core.next
    tasks := fun query => if query = task then payload result else pool.tasks query }

def executeAt (encoding : MixedPaths.Encoding) (task : Nat) (command : Command) (pool : Pool) : Pool :=
  commit task (perform encoding command (snapshot pool task)) pool

theorem snapshot_committed_task (pool : Pool) (task : Nat) (result : UnifiedScopes.State)
    (legacyEmpty : result.machine.core.state.scope.frames = [])
    (fixedArrays : result.machine.baseArrays = pool.baseArrays) :
    snapshot (commit task result pool) task = result := by
  cases result with
  | mk machine pending restored reason blocked =>
      cases machine with
      | mk core baseArrays arrays =>
          cases core with
          | mk state next captured =>
              cases state with
              | mk heap scope =>
                  cases scope with
                  | mk view frames =>
                      simp only at legacyEmpty fixedArrays
                      subst frames
                      subst baseArrays
                      simp [snapshot, commit, payload]

theorem execute_at_preserves_all_task_roots (encoding : MixedPaths.Encoding) (task : Nat) (command : Command)
    (pool : Pool) (well : WellFormed pool) : WellFormed (executeAt encoding task command pool) := by
  intro query
  have before := well query
  have current := command_preserves_allocation encoding command (snapshot pool task) (well task)
  have shared := command_shared_properties encoding command (snapshot pool task)
  by_cases same : query = task
  · subst query
    rw [executeAt, snapshot_committed_task pool task _ current.legacyEmpty shared.2.1]
    exact current
  · simp only [executeAt, snapshot, commit, ite_eq_right same]
    constructor
    · constructor
      · constructor
        · intro place
          change HashAllocation.EntryBound (perform encoding command (snapshot pool task)).machine.core.next
            ((perform encoding command (snapshot pool task)).machine.core.state.heap.entries place)
          rw [shared.1]
          exact HashAllocation.entry_bound_monotone _ _ _ shared.2.2 (before.machine.core.base place)
        · intro key
          exact HashAllocation.override_bound_monotone _ _ _ shared.2.2 (before.machine.core.view key)
        · intro frame member
          simp at member
        · intro location member
          exact Nat.lt_of_lt_of_le (before.machine.core.captured location member) shared.2.2
      · intro object
        exact shape_bound_monotone _ _ _ shared.2.2 (before.machine.base object)
      · intro key cells selected
        exact shape_bound_monotone _ _ _ shared.2.2 (before.machine.views key cells selected)
    · rfl
    · intro frame member
      exact frame_bound_monotone _ _ frame shared.2.2 (before.pending frame member)

def select (task : Nat) (pool : Pool) : Pool := { pool with selected := task }

def execute (encoding : MixedPaths.Encoding) (command : Command) (pool : Pool) : Pool :=
  executeAt encoding pool.selected command pool

def interleave : MixedPaths.Encoding → List (Nat × Command) → Pool → Pool
  | _, [], pool => pool
  | encoding, (task, command) :: rest, pool => interleave encoding rest (execute encoding command (select task pool))

theorem selection_preserves_every_task_snapshot (pool : Pool) (task other : Nat) :
    snapshot (select task pool) other = snapshot pool other := rfl

theorem arbitrary_interleaving_preserves_all_task_roots (encoding : MixedPaths.Encoding)
    (schedule : List (Nat × Command)) (pool : Pool) (well : WellFormed pool) :
    WellFormed (interleave encoding schedule pool) := by
  induction schedule generalizing pool with
  | nil => exact well
  | cons action rest ih =>
      exact ih _ (execute_at_preserves_all_task_roots encoding action.1 action.2 (select action.1 pool) well)

theorem execution_keeps_peer_payload (encoding : MixedPaths.Encoding) (task other : Nat) (command : Command)
    (pool : Pool) (distinct : other ≠ task) :
    (executeAt encoding task command pool).tasks other = pool.tasks other := by
  simp [executeAt, commit, distinct]

theorem arbitrary_peer_commands_keep_payload (encoding : MixedPaths.Encoding) (schedule : List (Nat × Command))
    (pool : Pool) (task : Nat) (peers : ∀ action ∈ schedule, action.1 ≠ task) :
    (interleave encoding schedule pool).tasks task = pool.tasks task := by
  induction schedule generalizing pool with
  | nil => rfl
  | cons action rest ih =>
      obtain ⟨peer, command⟩ := action
      have distinct : peer ≠ task := peers (peer, command) (by simp)
      have remaining : ∀ action ∈ rest, action.1 ≠ task := by
        intro action member
        exact peers action (List.mem_cons_of_mem _ member)
      rw [interleave, ih _ remaining]
      exact execution_keeps_peer_payload encoding peer task command (select peer pool) (Ne.symm distinct)

theorem blocked_task_absorbs_all_commands (encoding : MixedPaths.Encoding) (command : Command)
    (state : UnifiedScopes.State) (blocked : state.blocked = true) : perform encoding command state = state := by
  simp [perform, blocked]

theorem unsupported_array_entry_has_no_partial_effects (encoding : MixedPaths.Encoding)
    (state : UnifiedScopes.State) (object : ObjectId) (selector : ArrayLocal.Selector) (value : Datum)
    (running : state.blocked = false) (unsupported : UnifiedScopes.enterArray encoding object selector value state = none) :
    perform encoding (.enterArray object selector value) state = { state with blocked := true } := by
  simp [perform, running, performRaw, accept, unsupported]

/-- Enumerate dereferenced runtime cell roots; historical audit frames are
observations, not program references. Legacy frame stacks are absent. -/
inductive Root (pool : Pool) (task : Nat) (location : Loc) : Prop where
  | base (place : Place) : pool.heap.entries place = .cell location → Root pool task location
  | hashView (key : List Bool) : Views.get (pool.tasks task).hashView key = some (.cell location) → Root pool task location
  | baseArray (object : ObjectId) : location ∈ pool.baseArrays object → Root pool task location
  | arrayView (key : List Bool) (cells : Shape) : Views.get (pool.tasks task).arrays key = some cells →
      location ∈ cells → Root pool task location
  | savedHash (key : List Bool) : .hash key (some (.cell location)) ∈ (pool.tasks task).pending → Root pool task location
  | savedArray (object : ObjectId) (selector : ArrayLocal.Selector) :
      .array object selector location ∈ (pool.tasks task).pending → Root pool task location
  | captured : location ∈ (pool.tasks task).captured → Root pool task location

theorem every_runtime_root_precedes_shared_frontier (pool : Pool) (well : WellFormed pool)
    (task : Nat) (location : Loc) (root : Root pool task location) : location < pool.next := by
  have bounded := well task
  cases root with
  | base place selected => simpa [snapshot, selected, HashAllocation.EntryBound] using bounded.machine.core.base place
  | hashView key selected => simpa [snapshot, selected, HashAllocation.OverrideBound, HashAllocation.EntryBound]
      using bounded.machine.core.view key
  | baseArray object member => exact bounded.machine.base object location member
  | arrayView key cells selected member => exact bounded.machine.views key cells selected location member
  | savedHash key member => exact bounded.pending (.hash key (some (.cell location))) member
  | savedArray object selector member => exact bounded.pending (.array object selector location) member
  | captured member => exact bounded.machine.core.captured location member

theorem shared_frontier_is_fresh_for_all_tasks (pool : Pool) (well : WellFormed pool)
    (task : Nat) (location : Loc) (root : Root pool task location) : location ≠ pool.next :=
  Nat.ne_of_lt (every_runtime_root_precedes_shared_frontier pool well task location root)

/-- This is value preservation, not just well-formedness: a fresh hash local
cannot overwrite any earlier cell, including a peer's frame-only root. -/
theorem fresh_hash_entry_keeps_every_old_cell (encoding : MixedPaths.Encoding)
    (task object : Nat) (key : String) (value : Datum) (pool : Pool) (location : Loc) (old : location < pool.next) :
    (executeAt encoding task (.enterHash object key value) pool).heap.cells location = pool.heap.cells location := by
  cases blocked : (pool.tasks task).blocked <;>
    simp [executeAt, commit, perform, snapshot, blocked, performRaw, UnifiedScopes.enterHash,
      MixedPaths.allocate, HashAllocation.allocate, HashScopes.setCell, Nat.ne_of_lt old]

theorem fresh_array_growth_keeps_every_old_cell (encoding : MixedPaths.Encoding)
    (task object : Nat) (front : Bool) (value : Datum) (pool : Pool) (location : Loc) (old : location < pool.next) :
    (executeAt encoding task (.grow front object value) pool).heap.cells location = pool.heap.cells location := by
  cases blocked : (pool.tasks task).blocked <;>
    simp [executeAt, commit, perform, snapshot, blocked, performRaw, grow, MixedPaths.setShape,
      MixedPaths.allocate, HashAllocation.allocate, HashScopes.setCell, Nat.ne_of_lt old]

theorem raw_array_entry_keeps_every_old_cell (encoding : MixedPaths.Encoding) (state : UnifiedScopes.State)
    (object : Nat) (selector : ArrayLocal.Selector) (value : Datum) (location : Loc)
    (old : location < state.machine.core.next) :
    (performRaw encoding (.enterArray object selector value) state).machine.core.state.heap.cells location =
      state.machine.core.state.heap.cells location := by
  cases index : ArrayLocal.resolveIndex selector (shape encoding state.machine object).length with
  | none => simp [performRaw, UnifiedScopes.enterArray, index, accept]
  | some position =>
      cases previous : ArrayLocal.getAt (shape encoding state.machine object) position <;>
        simp [performRaw, UnifiedScopes.enterArray, index, previous, accept, MixedPaths.setShape,
          MixedPaths.allocate, HashAllocation.allocate, HashScopes.setCell, Nat.ne_of_lt old]

theorem fresh_array_entry_keeps_every_old_cell (encoding : MixedPaths.Encoding)
    (task object : Nat) (selector : ArrayLocal.Selector) (value : Datum) (pool : Pool) (location : Loc)
    (old : location < pool.next) :
    (executeAt encoding task (.enterArray object selector value) pool).heap.cells location = pool.heap.cells location := by
  change (perform encoding (.enterArray object selector value) (snapshot pool task)).machine.core.state.heap.cells location =
    (snapshot pool task).machine.core.state.heap.cells location
  cases blocked : (snapshot pool task).blocked with
  | true => simp [perform, blocked]
  | false =>
      simp only [perform, blocked, Bool.false_eq_true, ite_false]
      exact raw_array_entry_keeps_every_old_cell encoding (snapshot pool task) object selector value location old

theorem allocation_cannot_clobber_peer_root (encoding : MixedPaths.Encoding) (pool : Pool)
    (well : WellFormed pool) (executing peer object : Nat) (key : String) (value : Datum)
    (location : Loc) (root : Root pool peer location) :
    (executeAt encoding executing (.enterHash object key value) pool).heap.cells location = pool.heap.cells location :=
  fresh_hash_entry_keeps_every_old_cell encoding executing object key value pool location
    (every_runtime_root_precedes_shared_frontier pool well peer location root)

end PerlLocal.UnifiedPool
