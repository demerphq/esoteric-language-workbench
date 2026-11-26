import PerlLocal.HashScopes

/-! Fresh scalar cells for the ordinary hash-scope model. The invariant covers
base/view/saved-frame bindings and explicit captured scalar roots. Aggregate
objects have a separate identity space; arbitrary Perl heap reachability,
concurrent allocation and reclamation are not established here. -/

namespace PerlLocal.HashAllocation
open Places AggregateViews HashScopes

structure Machine where
  state : State
  next : Loc
  captured : List Loc := []

def EntryBound (next : Loc) : Entry → Prop
  | .cell location => location < next
  | _ => True

def OverrideBound (next : Loc) : Option Entry → Prop
  | none => True
  | some value => EntryBound next value

def ViewBound (next : Loc) (view : View) : Prop :=
  ∀ key, OverrideBound next (Views.get view key)

structure WellFormed (machine : Machine) : Prop where
  base : ∀ place, EntryBound machine.next (machine.state.heap.entries place)
  view : ViewBound machine.next machine.state.scope.view
  saved : ∀ frame ∈ machine.state.scope.frames, OverrideBound machine.next frame.saved
  captured : ∀ location ∈ machine.captured, location < machine.next

theorem entry_bound_monotone (small large : Loc) (value : Entry) (bound : small ≤ large)
    (allocated : EntryBound small value) : EntryBound large value := by
  cases value with
  | cell location => exact Nat.lt_of_lt_of_le allocated bound
  | absent => trivial
  | object id => trivial

theorem override_bound_monotone (small large : Loc) (value : Option Entry) (bound : small ≤ large)
    (allocated : OverrideBound small value) : OverrideBound large value := by
  cases value with
  | none => trivial
  | some entry => exact entry_bound_monotone small large entry bound allocated

theorem put_preserves_view_bound (next : Loc) (view : View) (key : List Bool) (value : Entry)
    (old : ViewBound next view) (allocated : EntryBound next value) :
    ViewBound next (Views.put view key value) := by
  intro query
  by_cases same : key = query
  · subst query
    simpa [Views.get_put_here, OverrideBound] using allocated
  · simpa [Views.get_put_elsewhere _ _ _ _ same] using old query

theorem erase_preserves_view_bound (next : Loc) (view : View) (key : List Bool)
    (old : ViewBound next view) : ViewBound next (Views.erase view key) := by
  intro query
  by_cases same : key = query
  · subst query
    simp [Views.erased_key_falls_through, OverrideBound]
  · simpa [Views.erasing_keeps_other_lookup _ _ _ same] using old query

theorem effective_entry_is_allocated (machine : Machine) (encoding : Encoding) (place : Place)
    (well : WellFormed machine) :
    EntryBound machine.next (entry machine.state.heap encoding machine.state.scope.view place) := by
  cases found : Views.get machine.state.scope.view (encoding place) with
  | none => simpa [entry, found] using well.base place
  | some value => simpa [entry, found, OverrideBound] using well.view (encoding place)

def allocate (value : Datum) (machine : Machine) : Machine :=
  { machine with
    state := { machine.state with heap := setCell machine.state.heap machine.next value }
    next := machine.next + 1 }

theorem allocation_preserves_well_formed (value : Datum) (machine : Machine)
    (well : WellFormed machine) : WellFormed (allocate value machine) := by
  constructor
  · intro place
    exact entry_bound_monotone _ _ _ (Nat.le_succ _) (well.base place)
  · intro key
    exact override_bound_monotone _ _ _ (Nat.le_succ _) (well.view key)
  · intro frame member
    exact override_bound_monotone _ _ _ (Nat.le_succ _) (well.saved frame member)
  · intro location member
    exact Nat.lt_succ_of_lt (well.captured location member)

theorem allocation_keeps_all_old_cells (value : Datum) (machine : Machine) (location : Loc)
    (old : location < machine.next) :
    (allocate value machine).state.heap.cells location = machine.state.heap.cells location := by
  simp [allocate, setCell, Nat.ne_of_lt old]

theorem allocation_is_fresh_for_captured_roots (value : Datum) (machine : Machine)
    (well : WellFormed machine) (location : Loc) (root : location ∈ machine.captured) :
    location ≠ machine.next ∧
      (allocate value machine).state.heap.cells location = machine.state.heap.cells location :=
  ⟨Nat.ne_of_lt (well.captured location root),
    allocation_keeps_all_old_cells value machine location (well.captured location root)⟩

theorem bounded_entry_does_not_select_next (next : Loc) (value : Entry) (bound : EntryBound next value) :
    value ≠ .cell next := by
  intro same
  subst value
  exact Nat.lt_irrefl next bound

theorem bounded_override_does_not_select_next (next : Loc) (value : Option Entry)
    (bound : OverrideBound next value) : value ≠ some (.cell next) := by
  intro same
  subst value
  exact Nat.lt_irrefl next bound

/-- All currently modeled scalar roots are covered, including dormant frames.
This is conditional on WellFormed, not on arbitrary externally supplied IDs. -/
theorem next_is_fresh_for_all_modeled_roots (machine : Machine) (well : WellFormed machine) :
    (∀ place, machine.state.heap.entries place ≠ .cell machine.next) ∧
    (∀ key, Views.get machine.state.scope.view key ≠ some (.cell machine.next)) ∧
    (∀ frame ∈ machine.state.scope.frames, frame.saved ≠ some (.cell machine.next)) ∧
    machine.next ∉ machine.captured := by
  refine ⟨fun place => bounded_entry_does_not_select_next _ _ (well.base place),
    fun key => bounded_override_does_not_select_next _ _ (well.view key),
    fun frame member => bounded_override_does_not_select_next _ _ (well.saved frame member), ?_⟩
  intro member
  exact Nat.lt_irrefl _ (well.captured _ member)

def localize (encoding : Encoding) (place : Place) (value : Datum) (machine : Machine) : Machine :=
  let allocated := allocate value machine
  { allocated with state := enter encoding place machine.next allocated.state }

theorem localize_initializes_fresh_selected_cell (encoding : Encoding) (object : ObjectId)
    (key : String) (value : Datum) (machine : Machine) :
    let result := localize encoding (.hashElement object key) value machine
    readHash result.state.heap encoding result.state.scope.view object key = value ∧
      result.next = machine.next + 1 := by
  simp [localize, allocate, enter, readHash, entry, Views.get_put_here, setCell]

theorem localize_preserves_well_formed (encoding : Encoding) (place : Place)
    (value : Datum) (machine : Machine) (well : WellFormed machine) :
    WellFormed (localize encoding place value machine) := by
  have allocated := allocation_preserves_well_formed value machine well
  constructor
  · exact allocated.base
  · exact put_preserves_view_bound _ _ _ _ allocated.view (Nat.lt_succ_self _)
  · intro frame member
    simp only [localize, enter, List.mem_cons] at member
    rcases member with equal | member
    · subst frame
      exact allocated.view (encoding place)
    · exact allocated.saved frame member
  · exact allocated.captured

def assign (encoding : Encoding) (object : ObjectId) (key : String) (value : Datum)
    (machine : Machine) : Machine :=
  let place := Place.hashElement object key
  match entry machine.state.heap encoding machine.state.scope.view place with
  | .cell location => { machine with state := { machine.state with heap := setCell machine.state.heap location value } }
  | .absent =>
      let allocated := allocate value machine
      { allocated with state := edit encoding (.bind place (.cell machine.next)) allocated.state }
  | .object _ => machine -- Invalid scalar-entry representation; excluded by ordinary-entry elaboration.

theorem assignment_reads_back_value (encoding : Encoding) (object : ObjectId) (key : String)
    (value : Datum) (machine : Machine)
    (ordinary : ∀ id, entry machine.state.heap encoding machine.state.scope.view (.hashElement object key) ≠ .object id) :
    let result := assign encoding object key value machine
    readHash result.state.heap encoding result.state.scope.view object key = value := by
  cases found : entry machine.state.heap encoding machine.state.scope.view (.hashElement object key) with
  | cell location =>
      dsimp only
      simp only [assign, found]
      change (match entry machine.state.heap encoding machine.state.scope.view (.hashElement object key) with
        | .cell loc => (setCell machine.state.heap location value).cells loc
        | _ => .undef) = value
      simp [found, setCell]
  | absent =>
      dsimp only
      simp only [assign, found]
      simp [edit, allocate, readHash, entry, Views.get_put_here, setCell]
  | object id => exact False.elim (ordinary id found)

theorem assignment_preserves_well_formed (encoding : Encoding) (object : ObjectId) (key : String)
    (value : Datum) (machine : Machine) (well : WellFormed machine) :
    WellFormed (assign encoding object key value machine) := by
  cases found : entry machine.state.heap encoding machine.state.scope.view (.hashElement object key) with
  | object id => simpa [assign, found] using well
  | cell location =>
      simp only [assign, found]
      exact ⟨well.base, well.view, well.saved, well.captured⟩
  | absent =>
      have allocated := allocation_preserves_well_formed value machine well
      simp only [assign, found]
      constructor
      · exact allocated.base
      · exact put_preserves_view_bound _ _ _ _ allocated.view (Nat.lt_succ_self _)
      · exact allocated.saved
      · exact allocated.captured

theorem assignment_to_present_cell_keeps_identity (encoding : Encoding) (object : ObjectId) (key : String)
    (value : Datum) (machine : Machine) (location : Loc)
    (present : entry machine.state.heap encoding machine.state.scope.view (.hashElement object key) = .cell location) :
    let result := assign encoding object key value machine
    entry result.state.heap encoding result.state.scope.view (.hashElement object key) = .cell location ∧
      result.next = machine.next := by
  dsimp only
  simp only [assign, present]
  exact ⟨present, True.intro⟩

theorem assignment_to_absent_entry_allocates_once (encoding : Encoding) (object : ObjectId) (key : String)
    (value : Datum) (machine : Machine)
    (absent : entry machine.state.heap encoding machine.state.scope.view (.hashElement object key) = .absent) :
    let result := assign encoding object key value machine
    entry result.state.heap encoding result.state.scope.view (.hashElement object key) = .cell machine.next ∧
      result.next = machine.next + 1 := by
  dsimp only
  simp only [assign, absent]
  simp [edit, allocate, entry, Views.get_put_here]

def delete (encoding : Encoding) (place : Place) (machine : Machine) : Machine :=
  { machine with state := edit encoding (.bind place .absent) machine.state }

def leave (machine : Machine) : Machine := { machine with state := HashScopes.leave machine.state }

theorem delete_preserves_well_formed (encoding : Encoding) (place : Place)
    (machine : Machine) (well : WellFormed machine) : WellFormed (delete encoding place machine) := by
  constructor
  · exact well.base
  · exact put_preserves_view_bound _ _ _ _ well.view True.intro
  · exact well.saved
  · exact well.captured

theorem leaving_preserves_well_formed (machine : Machine) (well : WellFormed machine) :
    WellFormed (leave machine) := by
  cases frames : machine.state.scope.frames with
  | nil => simpa [leave, HashScopes.leave, frames] using well
  | cons frame rest =>
      constructor
      · simpa [leave, HashScopes.leave, frames] using well.base
      · have saved := well.saved frame (by simp [frames])
        cases found : frame.saved with
        | none =>
            simpa [leave, HashScopes.leave, frames, restoreKey, found] using
              erase_preserves_view_bound machine.next machine.state.scope.view frame.key well.view
        | some value =>
            simpa [leave, HashScopes.leave, frames, restoreKey, found] using
              put_preserves_view_bound machine.next machine.state.scope.view frame.key value well.view
                (by simpa [found, OverrideBound] using saved)
      · intro other member
        simp only [leave, HashScopes.leave, frames] at member
        exact well.saved other (by rw [frames]; exact List.mem_cons_of_mem _ member)
      · exact well.captured

def capture (encoding : Encoding) (place : Place) (machine : Machine) : Machine :=
  match entry machine.state.heap encoding machine.state.scope.view place with
  | .cell location => { machine with captured := location :: machine.captured }
  | _ => machine

theorem capture_preserves_well_formed (encoding : Encoding) (place : Place) (machine : Machine)
    (well : WellFormed machine) : WellFormed (capture encoding place machine) := by
  cases found : entry machine.state.heap encoding machine.state.scope.view place with
  | absent => simpa [capture, found] using well
  | object id => simpa [capture, found] using well
  | cell location =>
      simp only [capture, found]
      constructor
      · exact well.base
      · exact well.view
      · exact well.saved
      · intro root member
        simp only [List.mem_cons] at member
        rcases member with equal | member
        · subst root
          simpa [found, EntryBound] using effective_entry_is_allocated machine encoding place well
        · exact well.captured root member

def writeCaptured (index : Nat) (value : Datum) (machine : Machine) : Machine :=
  match machine.captured[index]? with
  | none => machine
  | some location => { machine with state := { machine.state with heap := setCell machine.state.heap location value } }

theorem captured_write_preserves_well_formed (index : Nat) (value : Datum) (machine : Machine)
    (well : WellFormed machine) : WellFormed (writeCaptured index value machine) := by
  cases found : machine.captured[index]? with
  | none => simpa [writeCaptured, found] using well
  | some location =>
      simp only [writeCaptured, found]
      exact ⟨well.base, well.view, well.saved, well.captured⟩

inductive Command where
  | localize (place : Place) (value : Datum)
  | assign (object : ObjectId) (key : String) (value : Datum)
  | delete (place : Place)
  | leave
  | capture (place : Place)
  | writeCaptured (index : Nat) (value : Datum)

def step (encoding : Encoding) : Command → Machine → Machine
  | .localize place value, machine => localize encoding place value machine
  | .assign object key value, machine => assign encoding object key value machine
  | .delete place, machine => delete encoding place machine
  | .leave, machine => leave machine
  | .capture place, machine => capture encoding place machine
  | .writeCaptured index value, machine => writeCaptured index value machine

def run : Encoding → List Command → Machine → Machine
  | _, [], machine => machine
  | encoding, command :: rest, machine => run encoding rest (step encoding command machine)

theorem command_preserves_well_formed (encoding : Encoding) (command : Command)
    (machine : Machine) (well : WellFormed machine) : WellFormed (step encoding command machine) := by
  cases command with
  | localize place value => exact localize_preserves_well_formed encoding place value machine well
  | assign object key value => exact assignment_preserves_well_formed encoding object key value machine well
  | delete place => exact delete_preserves_well_formed encoding place machine well
  | leave => exact leaving_preserves_well_formed machine well
  | capture place => exact capture_preserves_well_formed encoding place machine well
  | writeCaptured index value => exact captured_write_preserves_well_formed index value machine well

theorem finite_commands_preserve_well_formed (encoding : Encoding) (commands : List Command)
    (machine : Machine) (well : WellFormed machine) : WellFormed (run encoding commands machine) := by
  induction commands generalizing machine with
  | nil => exact well
  | cons command rest ih => exact ih _ (command_preserves_well_formed encoding command machine well)

theorem command_supply_is_monotone (encoding : Encoding) (command : Command) (machine : Machine) :
    machine.next ≤ (step encoding command machine).next := by
  cases command with
  | localize place value => exact Nat.le_succ _
  | assign object key value =>
      cases found : entry machine.state.heap encoding machine.state.scope.view (.hashElement object key) <;>
        simp [step, assign, found, allocate]
  | delete place => exact Nat.le_refl _
  | leave => exact Nat.le_refl _
  | capture place =>
      cases found : entry machine.state.heap encoding machine.state.scope.view place <;>
        simp [step, capture, found]
  | writeCaptured index value =>
      cases found : machine.captured[index]? <;> simp [step, writeCaptured, found]

theorem finite_command_supply_is_monotone (encoding : Encoding) (commands : List Command) (machine : Machine) :
    machine.next ≤ (run encoding commands machine).next := by
  induction commands generalizing machine with
  | nil => exact Nat.le_refl _
  | cons command rest ih =>
      exact Nat.le_trans (command_supply_is_monotone encoding command machine) (ih _)

theorem command_keeps_base_entries (encoding : Encoding) (command : Command) (machine : Machine) :
    (step encoding command machine).state.heap.entries = machine.state.heap.entries := by
  cases command with
  | localize place value => rfl
  | assign object key value =>
      cases found : entry machine.state.heap encoding machine.state.scope.view (.hashElement object key) <;>
        simp [step, assign, found, allocate, edit, setCell]
  | delete place => rfl
  | leave =>
      cases frames : machine.state.scope.frames <;> simp [step, leave, HashScopes.leave, frames]
  | capture place =>
      cases found : entry machine.state.heap encoding machine.state.scope.view place <;>
        simp [step, capture, found]
  | writeCaptured index value =>
      cases found : machine.captured[index]? <;> simp [step, writeCaptured, found, setCell]

structure Pool where
  heap : Heap
  next : Loc
  scopes : Nat → Scope
  captured : Nat → List Loc

def snapshot (pool : Pool) (task : Nat) : Machine :=
  { state := { heap := pool.heap, scope := pool.scopes task }, next := pool.next,
    captured := pool.captured task }

def PoolWellFormed (pool : Pool) : Prop := ∀ task, WellFormed (snapshot pool task)

/-- One abstract atomic runtime command uses the shared allocation supply.
No independent per-task supply is cloned on suspension or task selection. -/
def executeAt (encoding : Encoding) (task : Nat) (command : Command) (pool : Pool) : Pool :=
  let result := step encoding command (snapshot pool task)
  { heap := result.state.heap, next := result.next,
    scopes := fun query => if query = task then result.state.scope else pool.scopes query,
    captured := fun query => if query = task then result.captured else pool.captured query }

theorem execute_at_preserves_global_allocation (encoding : Encoding) (task : Nat) (command : Command)
    (pool : Pool) (well : PoolWellFormed pool) : PoolWellFormed (executeAt encoding task command pool) := by
  intro query
  have current := well query
  have result := command_preserves_well_formed encoding command (snapshot pool task) (well task)
  by_cases same : query = task
  · subst query
    simpa [snapshot, executeAt] using result
  · have supply := command_supply_is_monotone encoding command (snapshot pool task)
    have base := command_keeps_base_entries encoding command (snapshot pool task)
    simp only [snapshot, executeAt, ite_eq_right same]
    constructor
    · intro place
      change EntryBound (step encoding command (snapshot pool task)).next
        ((step encoding command (snapshot pool task)).state.heap.entries place)
      rw [base]
      exact entry_bound_monotone _ _ _ supply (current.base place)
    · intro key
      exact override_bound_monotone _ _ _ supply (current.view key)
    · intro frame member
      exact override_bound_monotone _ _ _ supply (current.saved frame member)
    · intro location member
      exact Nat.lt_of_lt_of_le (current.captured location member) supply

def interleave : Encoding → List (Nat × Command) → Pool → Pool
  | _, [], pool => pool
  | encoding, (task, command) :: rest, pool => interleave encoding rest (executeAt encoding task command pool)

theorem arbitrary_interleaving_preserves_global_allocation (encoding : Encoding)
    (schedule : List (Nat × Command)) (pool : Pool) (well : PoolWellFormed pool) :
    PoolWellFormed (interleave encoding schedule pool) := by
  induction schedule generalizing pool with
  | nil => exact well
  | cons action rest ih =>
      exact ih _ (execute_at_preserves_global_allocation encoding action.1 action.2 pool well)

theorem shared_supply_is_fresh_for_every_task (pool : Pool) (well : PoolWellFormed pool) (task : Nat) :
    pool.next ∉ pool.captured task ∧
    (∀ frame ∈ (pool.scopes task).frames, frame.saved ≠ some (.cell pool.next)) := by
  have fresh := next_is_fresh_for_all_modeled_roots (snapshot pool task) (well task)
  exact ⟨fresh.2.2.2, fresh.2.2.1⟩

end PerlLocal.HashAllocation
