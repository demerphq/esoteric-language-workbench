import PerlLocal.HashPaths
import PerlLocal.ArrayLocal
import PerlLocal.Switching

/-! Existing mixed hash/array parent paths. Arrays are a distinct provider:
a task's persistent shape view selects dense lists of scalar CELL HANDLES.
List length/index costs are explicit; no efficient sequence representation or
holes/extension/autovivification is inferred. -/

namespace PerlLocal.MixedPaths
open Places AggregateViews

abbrev Shape := List Loc
abbrev ArrayEncoding := ObjectId → List Bool
abbrev ArrayView := Views.Tree Shape

structure Machine where
  core : HashAllocation.Machine
  baseArrays : ObjectId → Shape
  arrays : ArrayView := .empty

structure Encoding where
  entries : AggregateViews.Encoding
  arrays : ArrayEncoding

def shape (encoding : Encoding) (machine : Machine) (object : ObjectId) : Shape :=
  (Views.get machine.arrays (encoding.arrays object)).getD (machine.baseArrays object)

def readArray (encoding : Encoding) (machine : Machine) (object : ObjectId)
    (selector : ArrayLocal.Selector) : Option Datum := do
  let cells := shape encoding machine object
  let index ← ArrayLocal.resolveIndex selector cells.length
  let location ← ArrayLocal.getAt cells index
  return machine.core.state.heap.cells location

inductive Hop where
  | hash (key : String)
  | array (selector : ArrayLocal.Selector)
  deriving DecidableEq, Repr

def advance (encoding : Encoding) (machine : Machine) : Datum → Hop → Option Datum
  | .hashRef object, .hash key =>
      some (readHash machine.core.state.heap encoding.entries machine.core.state.scope.view object key)
  | .arrayRef object, .array selector => readArray encoding machine object selector
  | _, _ => none

def resolve (encoding : Encoding) (machine : Machine) : Datum → List Hop → Option Datum
  | value, [] => some value
  | value, hop :: rest => (advance encoding machine value hop).bind fun next => resolve encoding machine next rest

def target (encoding : Encoding) (machine : Machine) (root : Datum) (parents : List Hop)
    (key : String) : Option Place := do
  let .hashRef object ← resolve encoding machine root parents | none
  return .hashElement object key

def localize (encoding : Encoding) (machine : Machine) (root : Datum) (parents : List Hop)
    (key : String) (value : Datum) : Option Machine :=
  (target encoding machine root parents key).map fun place =>
    { machine with core := HashAllocation.localize encoding.entries place value machine.core }

def ShapeBound (next : Loc) (cells : Shape) : Prop := ∀ location ∈ cells, location < next

structure WellFormed (machine : Machine) : Prop where
  core : HashAllocation.WellFormed machine.core
  base : ∀ object, ShapeBound machine.core.next (machine.baseArrays object)
  views : ∀ key cells, Views.get machine.arrays key = some cells → ShapeBound machine.core.next cells

theorem array_view_selects_shape (encoding : Encoding) (machine : Machine) (object : ObjectId)
    (cells : Shape) :
    shape encoding { machine with arrays := Views.put machine.arrays (encoding.arrays object) cells } object = cells := by
  simp [shape, Views.get_put_here]

theorem shape_override_preserves_other_array (encoding : Encoding) (machine : Machine)
    (object other : ObjectId) (cells : Shape) (distinct : encoding.arrays object ≠ encoding.arrays other) :
    shape encoding { machine with arrays := Views.put machine.arrays (encoding.arrays object) cells } other =
      shape encoding machine other := by
  simp [shape, Views.get_put_elsewhere _ _ _ _ distinct]

theorem shape_bound_monotone (small large : Loc) (cells : Shape) (bound : small ≤ large)
    (allocated : ShapeBound small cells) : ShapeBound large cells := by
  intro location member
  exact Nat.lt_of_lt_of_le (allocated location member) bound

theorem selected_shape_is_allocated (encoding : Encoding) (machine : Machine) (object : ObjectId)
    (well : WellFormed machine) : ShapeBound machine.core.next (shape encoding machine object) := by
  cases found : Views.get machine.arrays (encoding.arrays object) with
  | none => simpa [shape, found] using well.base object
  | some cells => simpa [shape, found] using well.views _ _ found

theorem fresh_cell_is_not_in_any_selected_array (encoding : Encoding) (machine : Machine)
    (well : WellFormed machine) (object : ObjectId) :
    machine.core.next ∉ shape encoding machine object := by
  intro member
  exact Nat.lt_irrefl _ (selected_shape_is_allocated encoding machine object well _ member)

def allocate (value : Datum) (machine : Machine) : Machine :=
  { machine with core := HashAllocation.allocate value machine.core }

theorem allocation_preserves_all_array_roots (machine : Machine) (value : Datum)
    (well : WellFormed machine) : WellFormed (allocate value machine) := by
  constructor
  · exact HashAllocation.allocation_preserves_well_formed value machine.core well.core
  · intro object
    exact shape_bound_monotone _ _ _ (Nat.le_succ _) (well.base object)
  · intro key cells selected
    exact shape_bound_monotone _ _ _ (Nat.le_succ _) (well.views key cells selected)

def setShape (encoding : Encoding) (machine : Machine) (object : ObjectId) (cells : Shape) : Machine :=
  { machine with arrays := Views.put machine.arrays (encoding.arrays object) cells }

def leaveHash (machine : Machine) : Machine :=
  { machine with core := HashAllocation.leave machine.core }

/-- Current array edits survive hash cleanup, regardless of how the arrays
changed since entry. No saved whole-array snapshot participates in this exit. -/
theorem hash_exit_keeps_arbitrary_current_shape (encoding : Encoding) (machine : Machine) (object : ObjectId) :
    shape encoding (leaveHash machine) object = shape encoding machine object := rfl

theorem hash_exit_preserves_allocation (machine : Machine) (well : WellFormed machine) :
    WellFormed (leaveHash machine) :=
  ⟨HashAllocation.leaving_preserves_well_formed machine.core well.core, well.base, well.views⟩

theorem setting_bounded_shape_preserves_allocation (encoding : Encoding) (machine : Machine)
    (object : ObjectId) (cells : Shape) (well : WellFormed machine)
    (bound : ShapeBound machine.core.next cells) : WellFormed (setShape encoding machine object cells) := by
  constructor
  · exact well.core
  · exact well.base
  · intro key selected found
    by_cases same : encoding.arrays object = key
    · subst key
      simp [setShape, Views.get_put_here] at found
      subst selected
      exact bound
    · simp only [setShape, Views.get_put_elsewhere _ _ _ _ same] at found
      exact well.views key selected found

theorem resolved_target_localizes_fresh_cell (encoding : Encoding) (machine : Machine)
    (root : Datum) (parents : List Hop) (key : String) (value : Datum) (object : ObjectId)
    (resolved : resolve encoding machine root parents = some (.hashRef object)) :
    localize encoding machine root parents key value = some { machine with
      core := HashAllocation.localize encoding.entries (.hashElement object key) value machine.core } := by
  simp [localize, target, resolved]

theorem mixed_localization_preserves_allocation (encoding : Encoding) (machine result : Machine)
    (root : Datum) (parents : List Hop) (key : String) (value : Datum)
    (well : WellFormed machine) (localized : localize encoding machine root parents key value = some result) :
    WellFormed result := by
  cases found : target encoding machine root parents key with
  | none => simp [localize, found] at localized
  | some place =>
      simp only [localize, found, Option.map_some, Option.some.injEq] at localized
      subst result
      constructor
      · exact HashAllocation.localize_preserves_well_formed encoding.entries place value machine.core well.core
      · intro object
        exact shape_bound_monotone _ _ _ (Nat.le_succ _) (well.base object)
      · intro query cells selected
        exact shape_bound_monotone _ _ _ (Nat.le_succ _) (well.views query cells selected)

/-- Even array hops are evaluated only on entry. Body edits need not preserve
parent bindings; the captured hash target supplies restoration identity. -/
theorem mixed_restoration_does_not_rewalk_path (encoding : Encoding) (machine : Machine)
    (root : Datum) (parents : List Hop) (key : String) (value : Datum) (object : ObjectId)
    (operations : List HashScopes.Edit)
    (resolved : resolve encoding machine root parents = some (.hashRef object)) :
    let entered := { machine with
      core := HashAllocation.localize encoding.entries (.hashElement object key) value machine.core }
    localize encoding machine root parents key value = some entered ∧
    (let body := HashScopes.edits encoding.entries operations entered.core.state
     entry (HashScopes.leave body).heap encoding.entries (HashScopes.leave body).scope.view (.hashElement object key) =
       entry machine.core.state.heap encoding.entries machine.core.state.scope.view (.hashElement object key)) := by
  dsimp only
  exact ⟨resolved_target_localizes_fresh_cell encoding machine root parents key value object resolved,
    HashScopes.leaving_after_arbitrary_edits_restores_saved_entry encoding.entries
      (.hashElement object key) machine.core.next (HashAllocation.allocate value machine.core).state operations⟩

structure RetainedViews where
  hashScope : HashScopes.Scope
  arrays : ArrayView

theorem arbitrary_switches_preserve_hash_and_array_views
    (runtime : Switching.Machine RetainedViews Unit Unit String) (schedule : List Nat) :
    (Switching.switches schedule runtime).pool = runtime.pool :=
  Switching.arbitrary_switches_preserve_continuations schedule runtime

end PerlLocal.MixedPaths
