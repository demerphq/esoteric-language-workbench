import PerlLocal.AggregateViews

/-! Ordinary hash-entry scope frames restore only the captured place in the
CURRENT radix view. Popping a whole old root would discard unrelated edits.
No allocation, magic, or external concurrent base-binding policy is inferred. -/

namespace PerlLocal.HashScopes
open Places AggregateViews

structure Frame where
  key : List Bool
  saved : Option Entry

structure Scope where
  view : View
  frames : List Frame := []

structure State where
  heap : Heap
  scope : Scope

def restoreKey (view : View) (key : List Bool) (saved : Option Entry) : View :=
  match saved with
  | none => Views.erase view key
  | some value => Views.put view key value

theorem restored_override_is_exact (view : View) (key : List Bool) (saved : Option Entry) :
    Views.get (restoreKey view key saved) key = saved := by
  cases saved <;> simp [restoreKey, Views.erased_key_falls_through, Views.get_put_here]

theorem restoring_keeps_other_override (view : View) (key other : List Bool) (saved : Option Entry)
    (distinct : key ≠ other) :
    Views.get (restoreKey view key saved) other = Views.get view other := by
  cases saved <;> simp [restoreKey, Views.erasing_keeps_other_lookup _ _ _ distinct,
    Views.get_put_elsewhere _ _ _ _ distinct]

/-- Restoring an inherited binding must not install a stale explicit override.
The equality holds for ANY future base heap, not only the entry-time base. -/
theorem restored_lookup_tracks_future_base (heap : Heap) (encoding : Encoding)
    (before current : View) (place : Place) :
    entry heap encoding
      (restoreKey current (encoding place) (Views.get before (encoding place))) place =
      entry heap encoding before place := by
  simp [entry, restored_override_is_exact]

def restorationWork (view : View) (frame : Frame) : Nat :=
  match frame.saved with
  | none => Views.eraseCost view frame.key
  | some _ => Views.newNodes view frame.key

theorem restoration_work_bounded_by_key_path (view : View) (frame : Frame) :
    restorationWork view frame ≤ frame.key.length + 1 := by
  cases saved : frame.saved with
  | none => simpa [restorationWork, saved] using Views.erase_visits_at_most_key_path view frame.key
  | some value => simp [restorationWork, saved, Views.put_only_copies_key_path]

def enter (encoding : Encoding) (place : Place) (temporary : Loc) (state : State) : State :=
  { state with scope := {
    view := Views.put state.scope.view (encoding place) (.cell temporary)
    frames := { key := encoding place, saved := Views.get state.scope.view (encoding place) } ::
      state.scope.frames } }

def leave (state : State) : State :=
  match state.scope.frames with
  | [] => state
  | frame :: rest => { state with scope := {
      view := restoreKey state.scope.view frame.key frame.saved
      frames := rest } }

def setCell (heap : Heap) (location : Loc) (value : Datum) : Heap :=
  { heap with cells := fun query => if query = location then value else heap.cells query }

def setArray (heap : Heap) (object : ObjectId) (values : List Datum) : Heap :=
  { heap with arrays := fun query => if query = object then values else heap.arrays query }

inductive Edit where
  | bind (place : Place) (value : Entry)
  | writeHash (object : ObjectId) (key : String) (value : Datum)
  | writeDirect (location : Loc) (value : Datum)
  | pushArray (object : ObjectId) (value : Datum)

def edit (encoding : Encoding) (operation : Edit) (state : State) : State :=
  match operation with
  | .bind place value => { state with scope := { state.scope with
      view := Views.put state.scope.view (encoding place) value } }
  | .writeHash object key value =>
      match entry state.heap encoding state.scope.view (.hashElement object key) with
      | .cell location => { state with heap := setCell state.heap location value }
      | _ => state -- Absent-entry assignment/autovivification is not modeled.
  | .writeDirect location value => { state with heap := setCell state.heap location value }
  | .pushArray object value =>
      { state with heap := setArray state.heap object (state.heap.arrays object ++ [value]) }

def edits : Encoding → List Edit → State → State
  | _, [], state => state
  | encoding, operation :: rest, state => edits encoding rest (edit encoding operation state)

theorem edits_keep_scope_frames (encoding : Encoding) (operations : List Edit) (state : State) :
    (edits encoding operations state).scope.frames = state.scope.frames := by
  induction operations generalizing state with
  | nil => rfl
  | cons operation rest ih =>
      rw [edits, ih]
      cases operation <;> simp [edit]
      split <;> rfl

theorem edits_keep_base_entries (encoding : Encoding) (operations : List Edit) (state : State) :
    (edits encoding operations state).heap.entries = state.heap.entries := by
  induction operations generalizing state with
  | nil => rfl
  | cons operation rest ih =>
      rw [edits, ih]
      cases operation <;> simp [edit, setCell, setArray]
      split <;> rfl

theorem leaving_keeps_current_heap (state : State) : (leave state).heap = state.heap := by
  cases frames : state.scope.frames <;> simp [leave, frames]

/-- This restores only the binding. Direct writes to the saved cell remain. -/
theorem leaving_after_arbitrary_edits_restores_saved_entry
    (encoding : Encoding) (place : Place) (temporary : Loc) (state : State) (operations : List Edit) :
    let body := edits encoding operations (enter encoding place temporary state)
    entry (leave body).heap encoding (leave body).scope.view place =
      entry state.heap encoding state.scope.view place := by
  have frames := edits_keep_scope_frames encoding operations (enter encoding place temporary state)
  change (edits encoding operations (enter encoding place temporary state)).scope.frames =
    { key := encoding place, saved := Views.get state.scope.view (encoding place) } :: state.scope.frames at frames
  have base := edits_keep_base_entries encoding operations (enter encoding place temporary state)
  change (edits encoding operations (enter encoding place temporary state)).heap.entries = state.heap.entries at base
  dsimp only
  simp [leave, frames, entry, restored_override_is_exact, base]

/-- Unrelated bindings edited during the body survive leaving this scope. -/
theorem leaving_preserves_other_current_entry
    (encoding : Encoding) (place other : Place) (temporary : Loc) (state : State) (operations : List Edit)
    (distinct : encoding place ≠ encoding other) :
    let body := edits encoding operations (enter encoding place temporary state)
    entry (leave body).heap encoding (leave body).scope.view other =
      entry body.heap encoding body.scope.view other := by
  have frames := edits_keep_scope_frames encoding operations (enter encoding place temporary state)
  change (edits encoding operations (enter encoding place temporary state)).scope.frames =
    { key := encoding place, saved := Views.get state.scope.view (encoding place) } :: state.scope.frames at frames
  dsimp only
  simp [leave, frames, entry, restoring_keeps_other_override _ _ _ _ distinct]

theorem nested_same_place_restores_outer_cell
    (encoding : Encoding) (place : Place) (outer inner : Loc) (state : State) (operations : List Edit) :
    let nested := enter encoding place inner (enter encoding place outer state)
    let body := edits encoding operations nested
    entry (leave body).heap encoding (leave body).scope.view place = .cell outer := by
  dsimp only
  rw [leaving_after_arbitrary_edits_restores_saved_entry]
  simp [enter, entry, Views.get_put_here]

theorem two_leaves_restore_original_entry
    (encoding : Encoding) (place : Place) (outer inner : Loc) (state : State) (operations : List Edit) :
    let nested := enter encoding place inner (enter encoding place outer state)
    let body := edits encoding operations nested
    entry (leave (leave body)).heap encoding (leave (leave body)).scope.view place =
      entry state.heap encoding state.scope.view place := by
  have frames := edits_keep_scope_frames encoding operations
    (enter encoding place inner (enter encoding place outer state))
  change (edits encoding operations (enter encoding place inner (enter encoding place outer state))).scope.frames =
    { key := encoding place, saved := Views.get (Views.put state.scope.view (encoding place) (.cell outer))
        (encoding place) } ::
      { key := encoding place, saved := Views.get state.scope.view (encoding place) } :: state.scope.frames at frames
  rw [Views.get_put_here] at frames
  have base := edits_keep_base_entries encoding operations
    (enter encoding place inner (enter encoding place outer state))
  change (edits encoding operations
    (enter encoding place inner (enter encoding place outer state))).heap.entries = state.heap.entries at base
  dsimp only
  simp [leave, frames, entry, restored_override_is_exact, base]

/-- Ordinary assignment follows the currently selected cell, independently
of the source spelling/alias used to reach the containing hash. -/
theorem assignment_writes_selected_cell (encoding : Encoding) (object : ObjectId) (key : String)
    (value : Datum) (state : State) (location : Loc)
    (selected : entry state.heap encoding state.scope.view (.hashElement object key) = .cell location) :
    (edit encoding (.writeHash object key value) state).heap.cells location = value := by
  simp [edit, selected, setCell]

theorem direct_assignment_preserves_other_cell (encoding : Encoding) (state : State)
    (old other : Loc) (value : Datum) (distinct : other ≠ old) :
    (edit encoding (.writeDirect old value) state).heap.cells other = state.heap.cells other := by
  simp [edit, setCell, distinct]

inductive Operation where
  | enter (place : Place) (temporary : Loc)
  | leave
  | edit (operation : Edit)

def perform (encoding : Encoding) : Operation → State → State
  | .enter place temporary, state => enter encoding place temporary state
  | .leave, state => leave state
  | .edit operation, state => edit encoding operation state

structure Runtime where
  heap : Heap
  tasks : Nat → Scope
  selected : Nat

def select (task : Nat) (runtime : Runtime) : Runtime := { runtime with selected := task }

def execute (encoding : Encoding) (operation : Operation) (runtime : Runtime) : Runtime :=
  let result := perform encoding operation { heap := runtime.heap, scope := runtime.tasks runtime.selected }
  { runtime with
    heap := result.heap
    tasks := fun task => if task = runtime.selected then result.scope else runtime.tasks task }

def interleave : Encoding → List (Nat × Operation) → Runtime → Runtime
  | _, [], runtime => runtime
  | encoding, (task, operation) :: rest, runtime =>
      interleave encoding rest (execute encoding operation (select task runtime))

/-- A context switch does not exit scopes, copy a payload, or walk any view. -/
theorem selecting_keeps_heap_and_all_scopes (runtime : Runtime) (task : Nat) :
    (select task runtime).heap = runtime.heap ∧ (select task runtime).tasks = runtime.tasks :=
  ⟨rfl, rfl⟩

theorem operation_keeps_other_scope (encoding : Encoding) (runtime : Runtime)
    (operation : Operation) (other : Nat) (distinct : other ≠ runtime.selected) :
    (execute encoding operation runtime).tasks other = runtime.tasks other := by
  simp [execute, distinct]

/-- Peer scopes may enter, unwind, delete/reinsert or mutate shared referents.
They cannot replace this task's view/frames. Shared cell VALUES are not isolated. -/
theorem arbitrary_peer_operations_keep_scope (encoding : Encoding) (schedule : List (Nat × Operation))
    (runtime : Runtime) (task : Nat) (peers : ∀ action ∈ schedule, action.1 ≠ task) :
    (interleave encoding schedule runtime).tasks task = runtime.tasks task := by
  induction schedule generalizing runtime with
  | nil => rfl
  | cons action rest ih =>
      obtain ⟨peer, operation⟩ := action
      have distinct : peer ≠ task := peers (peer, operation) (by simp)
      have remaining : ∀ action ∈ rest, action.1 ≠ task := by
        intro action member
        exact peers action (List.mem_cons_of_mem _ member)
      rw [interleave, ih _ remaining]
      exact operation_keeps_other_scope encoding (select peer runtime) operation task (Ne.symm distinct)

end PerlLocal.HashScopes
