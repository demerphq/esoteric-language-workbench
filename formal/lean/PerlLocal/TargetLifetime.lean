import PerlLocal.ArrayLocal
import PerlLocal.WeakSlots
import PerlLocal.OwnershipCounters

/-! A bounded target-container lifecycle component. One admitted text array has
one parent edge, nested restoration-frame edges and independent copied values.
Cells are stable identities;
there are no escaped element aliases, object-valued children or shape edits.
This component is not yet joined to MixedOwners' task-private views. -/
namespace PerlLocal.TargetLifetime

open WeakSlots

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

abbrev Loc := Nat
abbrev Cells := Loc → Option String

def encoding : OwnershipCounters.Encoding Unit where
  key := fun _ => []
  injective := by intro first second _; cases first; cases second; rfl

structure State where
  target : Handle
  parent : Bool
  shape : Option (List Loc)
  cells : Cells
  next : Nat
  frames : List (ArrayLocal.Saved Loc) := []
  copies : List Value := []
  counter : OwnershipCounters.Table
  registry : Registry
  observer : Value
  events : List Event := []

def owners (state : State) : Nat :=
  (if state.parent then 1 else 0) + state.frames.length + WeakSlots.count state.target state.copies

def Counted (state : State) : Prop :=
  OwnershipCounters.get encoding state.counter () = owners state

/-- These are child-cell holders, not additional owners of the array itself.
The shape contributes once regardless of the number of incoming target edges. -/
def childHolders (state : State) : List Loc :=
  state.shape.getD [] ++ state.frames.map (·.previous)

def readAt (state : State) (index : Nat) : Option String := do
  let shape ← state.shape
  let cell ← ArrayLocal.getAt shape index
  state.cells cell

def weakRead (state : State) : Observed := observe state.registry state.observer

/-- Dereference the actual stored weak observer, rejecting expired references
and handles outside this component's one admitted target. -/
def readWeakAt (state : State) (index : Nat) : Option String :=
  match weakRead state with
  | .object handle true => if handle = state.target then readAt state index else none
  | _ => none

def eraseCell (cells : Cells) (cell : Loc) : Cells :=
  fun query => if query = cell then none else cells query

def eraseChildren (cells : Cells) (shape : List Loc) : Cells :=
  shape.foldl eraseCell cells

/-- The destructor reads the current restored array before weak retirement and
before its outgoing child holders are detached. No arbitrary callback executes. -/
def destroy (observedIndex : Nat) (state : State) : State := {
  state with
  events := state.events ++ [.destroy state.target
    (match readAt state observedIndex with | some text => .text text | none => .undef)]
  registry := retire state.registry state.target
  cells := eraseChildren state.cells (state.shape.getD [])
  shape := none }

def releaseTarget (observedIndex : Nat) (state : State) : Option State :=
  (OwnershipCounters.release encoding state.counter ()).map fun (counter, last) =>
    let updated := { state with counter }
    if last then destroy observedIndex updated else updated

/-- Acquire the target hold before installing the local view. The displaced
cell moves to the frame; the fresh temporary becomes an array-owned child. -/
def enter (selector : ArrayLocal.Selector) (temporary : String) (state : State) : Option State :=
  match state.shape with
  | none => none
  | some shape => match ArrayLocal.enter selector state.next shape with
    | none => none
    | some (localized, saved) => if state.cells state.next ≠ none then none else some { state with
    shape := some localized
    cells := fun query => if query = state.next then some temporary else state.cells query
    next := state.next + 1
    frames := saved :: state.frames
    counter := OwnershipCounters.acquire encoding state.counter () }

/-- Parent rebinding changes the incoming edge, not the captured target. The
replacement aggregate is outside this component's admitted object inventory. -/
def rebindParent (observedIndex : Nat) (state : State) : Option State :=
  if state.parent then releaseTarget observedIndex { state with parent := false } else none

/-- Publish restoration and discard the displaced unaliased text cell BEFORE
releasing the frame's distinct target hold. Unsupported selectors retain the
original state by returning none; no rollback/exception semantics is claimed. -/
def prepareLeave (state : State) : Option State :=
  match state.frames, state.shape with
  | saved :: rest, some shape =>
    match ArrayLocal.resolveIndex saved.selector shape.length with
    | none => none
    | some index => match ArrayLocal.getAt shape index with
      | none => none
      | some outgoing =>
        if outgoing ∈ ArrayLocal.replace shape index saved.previous ++ rest.map (·.previous)
        then none else some { state with
    shape := some (ArrayLocal.replace shape index saved.previous)
    cells := eraseCell state.cells outgoing
    frames := rest }
  | _, _ => none

def leave (observedIndex : Nat) (state : State) : Option State :=
  (prepareLeave state).bind (releaseTarget observedIndex)

theorem incoming_edges_do_not_multiply_child_holders (state : State) (parent : Bool)
    (counter : OwnershipCounters.Table) :
    childHolders { state with parent, counter } = childHolders state := rfl

theorem erasing_one_cell_keeps_every_other_cell (cells : Cells) (cell other : Loc)
    (different : other ≠ cell) : eraseCell cells cell other = cells other := by
  simp only [eraseCell, ite_eq_right different]

theorem erasure_preserves_absence (cells : Cells) (shape : List Loc) (cell : Loc)
    (absent : cells cell = none) : eraseChildren cells shape cell = none := by
  induction shape generalizing cells with
  | nil => exact absent
  | cons head tail ih =>
      apply ih
      by_cases same : cell = head
      · simp only [eraseCell, same, ↓reduceIte]
      · simp only [eraseCell, ite_eq_right same, absent]

theorem erased_children_are_absent (cells : Cells) (shape : List Loc) (cell : Loc)
    (member : cell ∈ shape) : eraseChildren cells shape cell = none := by
  induction shape generalizing cells with
  | nil => cases member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      change eraseChildren (eraseCell cells head) tail cell = none
      cases member with
      | inl same =>
          apply erasure_preserves_absence
          simp only [eraseCell, same, ↓reduceIte]
      | inr inside => exact ih _ inside

theorem detaching_children_preserves_every_other_cell (cells : Cells) (shape : List Loc) (cell : Loc)
    (outside : cell ∉ shape) : eraseChildren cells shape cell = cells cell := by
  induction shape generalizing cells with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.mem_cons, not_or] at outside
      change eraseChildren (eraseCell cells head) tail cell = cells cell
      rw [ih _ outside.2]
      exact erasing_one_cell_keeps_every_other_cell _ _ _ outside.1

theorem destruction_retires_target_and_detaches_its_children (index : Nat) (state : State) (weak : state.observer = .weak state.target) :
    (destroy index state).shape = none ∧
    weakRead (destroy index state) = .undef ∧
    (∀ cell ∈ state.shape.getD [], (destroy index state).cells cell = none) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [weakRead, destroy, weak, observe, retire, ↓reduceIte, Bool.false_eq_true]
  · intro cell member
    exact erased_children_are_absent state.cells _ cell member

theorem destructor_observes_the_actual_pre_detachment_array (index : Nat) (state : State)
    (text : String) (read : readAt state index = some text) :
    (destroy index state).events = state.events ++ [.destroy state.target (.text text)] := by
  simp only [destroy, read]

theorem successful_entry_adds_exactly_one_target_owner (state after : State)
    (selector : ArrayLocal.Selector) (text : String) (counted : Counted state)
    (entered : enter selector text state = some after) : Counted after := by
  unfold enter at entered
  cases shapeEq : state.shape with
  | none => simp only [shapeEq] at entered; cases entered
  | some shape =>
      cases entryEq : ArrayLocal.enter selector state.next shape with
      | none => simp only [shapeEq, entryEq] at entered; cases entered
      | some result =>
          rcases result with ⟨localized, saved⟩
          simp only [shapeEq, entryEq] at entered
          split at entered
          · cases entered
          · simp only [Option.some.injEq] at entered
            subst after
            unfold Counted owners at *
            rw [OwnershipCounters.acquiring_updates_exactly_one_count]
            simp only [↓reduceIte, List.length_cons]
            omega

theorem prepared_exit_captures_actual_restoration (state prepared : State)
    (completed : prepareLeave state = some prepared) :
    ∃ saved rest shape index outgoing,
      state.frames = saved :: rest ∧ state.shape = some shape ∧
      ArrayLocal.resolveIndex saved.selector shape.length = some index ∧
      ArrayLocal.getAt shape index = some outgoing ∧
      outgoing ∉ ArrayLocal.replace shape index saved.previous ++ rest.map (·.previous) ∧
      prepared = { state with
        shape := some (ArrayLocal.replace shape index saved.previous)
        cells := eraseCell state.cells outgoing
        frames := rest } := by
  unfold prepareLeave at completed
  cases framesEq : state.frames with
  | nil => simp only [framesEq] at completed; cases completed
  | cons saved rest =>
      cases shapeEq : state.shape with
      | none => simp only [framesEq, shapeEq] at completed; cases completed
      | some shape =>
          cases indexEq : ArrayLocal.resolveIndex saved.selector shape.length with
          | none => simp only [framesEq, shapeEq, indexEq] at completed; cases completed
          | some index =>
              cases outgoingEq : ArrayLocal.getAt shape index with
              | none => simp only [framesEq, shapeEq, indexEq, outgoingEq] at completed; cases completed
              | some outgoing =>
                  simp only [framesEq, shapeEq, indexEq, outgoingEq] at completed
                  split at completed
                  · cases completed
                  · rename_i unaliased
                    simp only [Option.some.injEq] at completed
                    exact ⟨saved, rest, shape, index, outgoing, rfl, rfl,
                      indexEq, outgoingEq, unaliased, completed.symm⟩

theorem prepared_exit_removes_one_target_owner (state prepared : State)
    (completed : prepareLeave state = some prepared) :
    owners state = owners prepared + 1 ∧ prepared.counter = state.counter := by
  rcases prepared_exit_captures_actual_restoration state prepared completed with
    ⟨saved, rest, shape, index, outgoing, framesEq, _, _, _, _, same⟩
  subst prepared
  refine ⟨?_, rfl⟩
  simp only [owners, framesEq, List.length_cons]
  omega

theorem prepared_exit_preserves_every_remaining_child (state prepared : State)
    (completed : prepareLeave state = some prepared) :
    ∀ cell ∈ childHolders prepared, prepared.cells cell = state.cells cell := by
  rcases prepared_exit_captures_actual_restoration state prepared completed with
    ⟨saved, rest, shape, index, outgoing, _, _, _, _, unaliased, same⟩
  subst prepared
  intro cell member
  have different : cell ≠ outgoing := by
    intro equal
    subst cell
    exact unaliased member
  exact erasing_one_cell_keeps_every_other_cell _ outgoing cell different

theorem prepared_exit_restores_the_selected_cell (state prepared : State)
    (completed : prepareLeave state = some prepared) :
    ∃ saved rest shape index,
      state.frames = saved :: rest ∧ state.shape = some shape ∧
      ArrayLocal.resolveIndex saved.selector shape.length = some index ∧
      prepared.shape = some (ArrayLocal.replace shape index saved.previous) ∧
      ArrayLocal.getAt (ArrayLocal.replace shape index saved.previous) index = some saved.previous ∧
      prepared.cells saved.previous = state.cells saved.previous ∧ prepared.frames = rest := by
  rcases prepared_exit_captures_actual_restoration state prepared completed with
    ⟨saved, rest, shape, index, outgoing, framesEq, shapeEq, resolved, _, unaliased, same⟩
  have selected := ArrayLocal.replace_selects_new_cell shape index saved.previous
    (ArrayLocal.resolved_index_is_in_range _ _ _ resolved)
  have member : saved.previous ∈ childHolders prepared := by
    rw [same]
    change saved.previous ∈ ArrayLocal.replace shape index saved.previous ++ rest.map (·.previous)
    apply List.mem_append_left
    -- A successful positional read selects an actual member.
    have getMember : ∀ (cells : List Loc) (position : Nat) (cell : Loc),
        ArrayLocal.getAt cells position = some cell → cell ∈ cells := by
      intro cells
      induction cells with
      | nil => intro position cell eq; cases position <;> cases eq
      | cons head tail ih =>
          intro position cell eq
          cases position with
          | zero => cases eq; exact List.mem_cons_self
          | succ position => exact List.mem_cons_of_mem head (ih position cell eq)
    exact getMember _ _ _ selected
  exact ⟨saved, rest, shape, index, framesEq, shapeEq, resolved, by rw [same],
    selected, prepared_exit_preserves_every_remaining_child state prepared completed _ member, by rw [same]⟩

/-- A generic pending-edge law: accounting has removed one real target edge,
but its counter decrement has not yet run. No owner inventory is scanned. -/
theorem release_preserves_exact_target_count (state after : State) (index : Nat)
    (pending : OwnershipCounters.get encoding state.counter () = owners state + 1)
    (completed : releaseTarget index state = some after) : Counted after := by
  unfold releaseTarget at completed
  cases releaseEq : OwnershipCounters.release encoding state.counter () with
  | none => simp only [releaseEq, Option.map_none] at completed; cases completed
  | some result =>
      rcases result with ⟨counter, last⟩
      have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
        encoding state.counter counter () last releaseEq
      have exactCount := delta.2.1 ()
      simp only [↓reduceIte] at exactCount
      simp only [releaseEq, Option.map_some, Option.some.injEq] at completed
      subst after
      have countEq : OwnershipCounters.get encoding counter () = owners state := by omega
      cases last <;> exact countEq

theorem successful_exit_preserves_target_count (state after : State) (index : Nat)
    (counted : Counted state) (completed : leave index state = some after) : Counted after := by
  unfold leave at completed
  cases preparedEq : prepareLeave state with
  | none => simp only [preparedEq, Option.bind_none] at completed; cases completed
  | some prepared =>
      simp only [preparedEq, Option.bind_some] at completed
      have removed := prepared_exit_removes_one_target_owner state prepared preparedEq
      apply release_preserves_exact_target_count prepared after index _ completed
      rw [removed.2, counted]
      exact removed.1

theorem successful_parent_rebind_preserves_target_count (state after : State) (index : Nat)
    (counted : Counted state) (completed : rebindParent index state = some after) : Counted after := by
  unfold rebindParent at completed
  split at completed
  · rename_i parent
    apply release_preserves_exact_target_count { state with parent := false } after index _ completed
    change OwnershipCounters.get encoding state.counter () = _
    rw [counted]
    simp only [owners, parent, ↓reduceIte, Bool.false_eq_true]
    omega
  · cases completed

theorem last_release_destroys_from_the_post_restoration_state (state : State) (index : Nat)
    (last : OwnershipCounters.get encoding state.counter () = 1) :
    releaseTarget index state = some (destroy index
      { state with counter := Views.erase state.counter (encoding.key ()) }) := by
  simp only [releaseTarget, OwnershipCounters.release, last, Option.map_some, ↓reduceIte]

theorem last_pending_release_has_no_remaining_target_edges (state : State)
    (pending : OwnershipCounters.get encoding state.counter () = owners state + 1)
    (last : OwnershipCounters.get encoding state.counter () = 1) :
    state.parent = false ∧ state.frames = [] := by
  have zero : owners state = 0 := by omega
  unfold owners at zero
  cases parentEq : state.parent
  · simp only [parentEq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at zero
    refine ⟨rfl, ?_⟩
    cases framesEq : state.frames with
    | nil => rfl
    | cons head tail =>
        simp only [framesEq, List.length_cons] at zero
        have impossible : False := by omega
        exact False.elim impossible
  · simp only [parentEq, ↓reduceIte] at zero
    have impossible : False := by omega
    exact False.elim impossible

theorem final_cleanup_destructor_uses_restored_cell_contents
    (state prepared : State) (index : Nat) (text : String)
    (completed : prepareLeave state = some prepared)
    (last : OwnershipCounters.get encoding state.counter () = 1)
    (read : readAt prepared index = some text) :
    ∃ after, leave index state = some after ∧
      after.events = state.events ++ [.destroy state.target (.text text)] ∧
      after.shape = none ∧ after.registry state.target = false := by
  rcases prepared_exit_captures_actual_restoration state prepared completed with
    ⟨saved, rest, shape, position, outgoing, _, _, _, _, _, same⟩
  have release := last_release_destroys_from_the_post_restoration_state prepared index
    (by rw [same]; exact last)
  refine ⟨destroy index { prepared with
    counter := Views.erase prepared.counter (encoding.key ()) }, ?_, ?_, rfl, ?_⟩
  · simp only [leave, completed, Option.bind_some, release]
  · change (destroy index _).events = _
    have updatedRead : readAt { prepared with
        counter := Views.erase prepared.counter (encoding.key ()) } index = some text := read
    rw [destructor_observes_the_actual_pre_detachment_array index _ text updatedRead]
    rw [same]
  · simp only [destroy, retire, same, ↓reduceIte]

theorem remaining_target_owner_prevents_destruction (state after : State) (index : Nat)
    (pending : OwnershipCounters.get encoding state.counter () = owners state + 1)
    (remaining : 0 < owners state) (completed : releaseTarget index state = some after) :
    after.shape = state.shape ∧ after.cells = state.cells ∧
    after.registry = state.registry ∧ after.events = state.events := by
  unfold releaseTarget at completed
  cases released : OwnershipCounters.release encoding state.counter () with
  | none => simp only [released, Option.map_none] at completed; cases completed
  | some result =>
      rcases result with ⟨counter, last⟩
      have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
        encoding state.counter counter () last released
      have notLast : last = false := by
        cases last
        · rfl
        · have one := delta.2.2.mp rfl
          have impossible : False := by omega
          exact False.elim impossible
      simp only [released, notLast, Option.map_some, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at completed
      subst after
      exact ⟨rfl, rfl, rfl, rfl⟩

inductive Action where
  | enter (selector : ArrayLocal.Selector) (text : String)
  | leave (observedIndex : Nat)
  | rebindParent (observedIndex : Nat)

def step : Action → State → Option State
  | .enter selector text => enter selector text
  | .leave index => leave index
  | .rebindParent index => rebindParent index

def run : List Action → State → Option State
  | [], state => some state
  | action :: rest, state => (step action state).bind (run rest)

theorem successful_lifecycle_step_preserves_target_ownership (action : Action) (state after : State)
    (counted : Counted state) (completed : step action state = some after) : Counted after := by
  cases action with
  | enter selector text => exact successful_entry_adds_exactly_one_target_owner _ _ _ _ counted completed
  | leave index => exact successful_exit_preserves_target_count _ _ _ counted completed
  | rebindParent index => exact successful_parent_rebind_preserves_target_count _ _ _ counted completed

theorem finite_lifecycle_execution_preserves_target_ownership (actions : List Action) (state after : State)
    (counted : Counted state) (completed : run actions state = some after) : Counted after := by
  induction actions generalizing state with
  | nil => cases completed; exact counted
  | cons action rest ih =>
      unfold run at completed
      cases executed : step action state with
      | none => simp only [executed, Option.bind_none] at completed; cases completed
      | some next =>
          simp only [executed, Option.bind_some] at completed
          exact ih next (successful_lifecycle_step_preserves_target_ownership action state next counted executed) completed

end PerlLocal.TargetLifetime
