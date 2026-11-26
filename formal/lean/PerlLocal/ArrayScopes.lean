import PerlLocal.MixedPaths

/-! Existing/in-range ordinary array-entry localizers over the mixed-path
shape provider. Frames capture ARRAY ID + signed selector + saved CELL.
Restoration rebases the selector on current shape, not a fixed old position.
Holes, extension, magic and a native sequence cost bound are excluded. -/

namespace PerlLocal.ArrayScopes
open Places AggregateViews MixedPaths

structure Frame where
  object : ObjectId
  saved : ArrayLocal.Saved Loc

structure State where
  machine : MixedPaths.Machine
  frames : List Frame := []

structure WellFormed (state : State) : Prop where
  machine : MixedPaths.WellFormed state.machine
  saved : ∀ frame ∈ state.frames, frame.saved.previous < state.machine.core.next

theorem get_at_returns_member (cells : List α) (index : Nat) (value : α)
    (selected : ArrayLocal.getAt cells index = some value) : value ∈ cells := by
  induction cells generalizing index with
  | nil => simp [ArrayLocal.getAt] at selected
  | cons head rest ih =>
      cases index with
      | zero => simp [ArrayLocal.getAt] at selected; subst value; simp
      | succ index => exact List.mem_cons_of_mem _ (ih index selected)

theorem replacement_keeps_allocation (next : Loc) (cells : Shape) (index : Nat) (value : Loc)
    (old : ShapeBound next cells) (allocated : value < next) :
    ShapeBound next (ArrayLocal.replace cells index value) := by
  induction cells generalizing index with
  | nil => intro location member; simp [ArrayLocal.replace] at member
  | cons head rest ih =>
      have tail : ShapeBound next rest := fun location member => old location (List.mem_cons_of_mem _ member)
      cases index with
      | zero =>
          intro location member
          simp only [ArrayLocal.replace, List.mem_cons] at member
          rcases member with equal | member
          · subst location; exact allocated
          · exact tail location member
      | succ index =>
          intro location member
          simp only [ArrayLocal.replace, List.mem_cons] at member
          rcases member with equal | member
          · subst location; exact old head (by simp)
          · exact ih index tail location member

def enter (encoding : MixedPaths.Encoding) (object : ObjectId) (selector : ArrayLocal.Selector)
    (value : Datum) (state : State) : Option State := do
  let cells := shape encoding state.machine object
  let index ← ArrayLocal.resolveIndex selector cells.length
  let previous ← ArrayLocal.getAt cells index
  let fresh := state.machine.core.next
  let allocated := MixedPaths.allocate value state.machine
  return {
    machine := setShape encoding allocated object (ArrayLocal.replace cells index fresh)
    frames := { object, saved := { selector, previous } } :: state.frames }

def leave (encoding : MixedPaths.Encoding) (state : State) : Option State :=
  match state.frames with
  | [] => some state
  | frame :: rest => do
      let restored ← ArrayLocal.restore frame.saved (shape encoding state.machine frame.object)
      return { machine := setShape encoding state.machine frame.object restored, frames := rest }

def enterPath (encoding : MixedPaths.Encoding) (root : Datum) (parents : List Hop)
    (selector : ArrayLocal.Selector) (value : Datum) (state : State) : Option State := do
  let .arrayRef object ← MixedPaths.resolve encoding state.machine root parents | none
  enter encoding object selector value state

theorem resolved_array_path_captures_array (encoding : MixedPaths.Encoding) (root : Datum) (parents : List Hop)
    (selector : ArrayLocal.Selector) (value : Datum) (state : State) (object : ObjectId)
    (resolved : MixedPaths.resolve encoding state.machine root parents = some (.arrayRef object)) :
    enterPath encoding root parents selector value state = enter encoding object selector value state := by
  simp [enterPath, resolved]

theorem entering_preserves_allocation (encoding : MixedPaths.Encoding) (object : ObjectId)
    (selector : ArrayLocal.Selector) (value : Datum) (state result : State) (well : WellFormed state)
    (entered : enter encoding object selector value state = some result) : WellFormed result := by
  cases index : ArrayLocal.resolveIndex selector (shape encoding state.machine object).length with
  | none => simp [enter, index] at entered
  | some position =>
      cases previous : ArrayLocal.getAt (shape encoding state.machine object) position with
      | none => simp [enter, index, previous] at entered
      | some location =>
          simp [enter, index, previous] at entered
          subst result
          have old := selected_shape_is_allocated encoding state.machine object well.machine
          have prior : location < state.machine.core.next := old location
            (get_at_returns_member _ _ _ previous)
          constructor
          · apply setting_bounded_shape_preserves_allocation
            · exact allocation_preserves_all_array_roots state.machine value well.machine
            · exact replacement_keeps_allocation _ _ _ _
                (shape_bound_monotone _ _ _ (Nat.le_succ _) old) (Nat.lt_succ_self _)
          · intro frame member
            simp only [List.mem_cons] at member
            rcases member with equal | member
            · subst frame; exact Nat.lt_succ_of_lt prior
            · exact Nat.lt_succ_of_lt (well.saved frame member)

theorem leaving_preserves_allocation (encoding : MixedPaths.Encoding) (state result : State)
    (well : WellFormed state) (left : leave encoding state = some result) : WellFormed result := by
  cases frames : state.frames with
  | nil => simp [leave, frames] at left; subst result; exact well
  | cons frame rest =>
      cases index : ArrayLocal.resolveIndex frame.saved.selector (shape encoding state.machine frame.object).length with
      | none => simp [leave, frames, ArrayLocal.restore, index] at left
      | some position =>
          simp [leave, frames, ArrayLocal.restore, index] at left
          subst result
          constructor
          · apply setting_bounded_shape_preserves_allocation
            · exact well.machine
            · exact replacement_keeps_allocation _ _ _ _
                (selected_shape_is_allocated encoding state.machine frame.object well.machine)
                (well.saved frame (by simp [frames]))
          · intro other member
            exact well.saved other (by rw [frames]; exact List.mem_cons_of_mem _ member)

/-- Arbitrary current shape is allowed: the target array ID and signed selector
come from the frame, and only the CURRENT selected position is overwritten. -/
theorem restoration_uses_captured_array_and_current_shape (encoding : MixedPaths.Encoding)
    (machine : MixedPaths.Machine) (frame : Frame) (rest : List Frame) (index : Nat)
    (inRange : ArrayLocal.resolveIndex frame.saved.selector (shape encoding machine frame.object).length = some index) :
    leave encoding { machine, frames := frame :: rest } = some {
      machine := setShape encoding machine frame.object
        (ArrayLocal.replace (shape encoding machine frame.object) index frame.saved.previous)
      frames := rest } := by
  simp [leave, ArrayLocal.restore, inRange]

theorem restoration_keeps_other_array_position (encoding : MixedPaths.Encoding)
    (machine : MixedPaths.Machine) (frame : Frame) (index other : Nat) (distinct : other ≠ index) :
    ArrayLocal.getAt (ArrayLocal.replace (shape encoding machine frame.object) index frame.saved.previous) other =
      ArrayLocal.getAt (shape encoding machine frame.object) other :=
  ArrayLocal.replace_preserves_other_position _ _ _ _ distinct

theorem restoration_keeps_current_heap_and_supply (encoding : MixedPaths.Encoding) (state result : State)
    (left : leave encoding state = some result) :
    result.machine.core = state.machine.core := by
  cases frames : state.frames with
  | nil => simp [leave, frames] at left; subst result; rfl
  | cons frame rest =>
      cases restored : ArrayLocal.restore frame.saved (shape encoding state.machine frame.object) with
      | none => simp [leave, frames, restored] at left
      | some cells =>
          simp [leave, frames, restored] at left
          subst result
          rfl

def captureCell (location : Loc) (state : State) : State :=
  { state with machine := { state.machine with core := { state.machine.core with
      captured := location :: state.machine.core.captured } } }

/-- The caller must obtain the cell from a checked entry/array read. -/
theorem capturing_allocated_cell_preserves_allocation (location : Loc) (state : State)
    (well : WellFormed state) (allocated : location < state.machine.core.next) :
    WellFormed (captureCell location state) := by
  constructor
  · constructor
    · constructor
      · exact well.machine.core.base
      · exact well.machine.core.view
      · exact well.machine.core.saved
      · intro root member
        simp only [captureCell, List.mem_cons] at member
        rcases member with equal | member
        · subst root; exact allocated
        · exact well.machine.core.captured root member
    · exact well.machine.base
    · exact well.machine.views
  · exact well.saved

theorem fresh_cell_does_not_alias_saved_array_cell (state : State) (well : WellFormed state)
    (frame : Frame) (saved : frame ∈ state.frames) :
    frame.saved.previous ≠ state.machine.core.next :=
  Nat.ne_of_lt (well.saved frame saved)

def allocate (value : Datum) (state : State) : State :=
  { state with machine := MixedPaths.allocate value state.machine }

theorem allocation_preserves_saved_array_roots (value : Datum) (state : State) (well : WellFormed state) :
    WellFormed (allocate value state) := by
  constructor
  · exact allocation_preserves_all_array_roots state.machine value well.machine
  · intro frame member
    exact Nat.lt_succ_of_lt (well.saved frame member)

def setShape (encoding : MixedPaths.Encoding) (object : ObjectId) (cells : Shape) (state : State) : State :=
  { state with machine := MixedPaths.setShape encoding state.machine object cells }

theorem shape_change_preserves_saved_array_roots (encoding : MixedPaths.Encoding)
    (object : ObjectId) (cells : Shape) (state : State) (well : WellFormed state)
    (allocated : ShapeBound state.machine.core.next cells) : WellFormed (setShape encoding object cells state) := by
  exact ⟨setting_bounded_shape_preserves_allocation encoding state.machine object cells well.machine allocated,
    well.saved⟩

def capture (encoding : MixedPaths.Encoding) (object : ObjectId) (selector : ArrayLocal.Selector)
    (state : State) : Option State := do
  let cells := shape encoding state.machine object
  let index ← ArrayLocal.resolveIndex selector cells.length
  let location ← ArrayLocal.getAt cells index
  return captureCell location state

theorem capturing_selected_cell_preserves_allocation (encoding : MixedPaths.Encoding) (object : ObjectId)
    (selector : ArrayLocal.Selector) (state result : State) (well : WellFormed state)
    (captured : capture encoding object selector state = some result) : WellFormed result := by
  cases index : ArrayLocal.resolveIndex selector (shape encoding state.machine object).length with
  | none => simp [capture, index] at captured
  | some position =>
      cases previous : ArrayLocal.getAt (shape encoding state.machine object) position with
      | none => simp [capture, index, previous] at captured
      | some location =>
          simp [capture, index, previous] at captured
          subst result
          apply capturing_allocated_cell_preserves_allocation location state well
          exact selected_shape_is_allocated encoding state.machine object well.machine location
            (get_at_returns_member _ _ _ previous)

def writeCaptured (index : Nat) (value : Datum) (state : State) : State :=
  { state with machine := { state.machine with
      core := HashAllocation.writeCaptured index value state.machine.core } }

theorem captured_write_preserves_allocation (index : Nat) (value : Datum) (state : State)
    (well : WellFormed state) : WellFormed (writeCaptured index value state) := by
  cases found : state.machine.core.captured[index]? with
  | none => simpa [writeCaptured, HashAllocation.writeCaptured, found] using well
  | some location =>
      simp only [writeCaptured, HashAllocation.writeCaptured, found]
      exact ⟨⟨⟨well.machine.core.base, well.machine.core.view, well.machine.core.saved,
        well.machine.core.captured⟩, well.machine.base, well.machine.views⟩, well.saved⟩

end PerlLocal.ArrayScopes
