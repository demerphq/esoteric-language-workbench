import PerlLocal.OwnerProjection
import PerlLocal.ArrayOwners

/-! Actual mixed-path capture over one scalar heap, typed retained containers,
radix hash/array views and ONE tagged restoration stack. Aggregate root lists
exist only in the proof projection, never in the executable point operations. -/
namespace PerlLocal.MixedOwners
local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal
open CounterRelease
open CellOwners (Loc)
open WeakSlots (Handle)
open Places (Entry)

inductive ArrayId where
  | root | original | replacement
  deriving DecidableEq, Repr
inductive HashId where
  | original | replacement
  deriving DecidableEq, Repr
inductive Container where
  | array (id : ArrayId)
  | hash (id : HashId)
  deriving DecidableEq, Repr

def containers : List Container := [.array .root, .array .original, .array .replacement, .hash .original, .hash .replacement]

structure Config where
  arrays : OwnershipCounters.Encoding ArrayId
  hashes : OwnershipCounters.Encoding HashId
  arrayBase : ArrayId → List Loc
  hashBase : HashId → Loc
  handle : Container → Handle
  distinct : Function.Injective handle

def pins (config : Config) : List WeakSlots.Value := containers.map fun object => .strong (config.handle object)

def classify (config : Config) (handle : Handle) : Option Container :=
  containers.find? fun object => decide (config.handle object = handle)

inductive Frame where
  | hash (id : HashId) (raw : Option Entry) (previous : Loc)
  | array (id : ArrayId) (selector : ArrayLocal.Selector) (previous : Loc)
  deriving DecidableEq, Repr

def Frame.previous : Frame → Loc
  | .hash _ _ cell => cell
  | .array _ _ cell => cell

def Frame.target : Frame → Container
  | .hash id _ _ => .hash id
  | .array id _ _ => .array id

structure Scope where
  hashes : AggregateViews.View := .empty
  arrays : MixedPaths.ArrayView := .empty
  pending : List Frame := []

structure State (size : Nat) where
  core : CounterRelease.State size
  scopes : Fin size → Scope

def array (config : Config) (scope : Scope) (id : ArrayId) : List Loc :=
  (Views.get scope.arrays (config.arrays.key id)).getD (config.arrayBase id)

def decodeHash (config : Config) (id : HashId) (raw : Option Entry) : Option Loc :=
  match raw with
  | none => some (config.hashBase id)
  | some (.cell cell) => some cell
  | _ => none

def hash (config : Config) (scope : Scope) (id : HashId) : Option Loc :=
  decodeHash config id (Views.get scope.hashes (config.hashes.key id))

/-- Specification only. A canonical container position contributes once per
admitted task view, independently of how many paths lead to that container. -/
def bindings (config : Config) (scope : Scope) : List Loc :=
  array config scope .root ++ array config scope .original ++ array config scope .replacement ++
    (hash config scope .original).toList ++ (hash config scope .replacement).toList

def roots (config : Config) (scope : Scope) : List Loc := bindings config scope ++ scope.pending.map Frame.previous

def erase {size : Nat} (config : Config) (state : State size) : CounterRelease.State size :=
  OwnerProjection.state (fun task => roots config (state.scopes task)) state.core

def Retained {size : Nat} (config : Config) (state : State size) : Prop :=
  (∀ task, (state.core.pool.tasks task).saved = [] ∧ (state.core.pool.tasks task).external = pins config) ∧
    (∀ object, state.core.pool.registry (config.handle object) = true)

def Restorable {size : Nat} (config : Config) (state : State size) : Prop :=
  ∀ task frame, frame ∈ (state.scopes task).pending → match frame with
    | .hash id raw previous => decodeHash config id raw = some previous
    | .array _ _ _ => True

def Valid {size : Nat} (layout : Layout) (config : Config) (state : State size) : Prop :=
  Counted layout (erase config state) ∧ CellPool.Coherent (erase config state).pool ∧
    Retained config state ∧ Restorable config state

inductive Hop where
  | array (selector : ArrayLocal.Selector)
  | hash
  deriving DecidableEq, Repr

def selectedCell (config : Config) (scope : Scope) : Container → Hop → Option Loc
  | .array id, .array selector => do
      let cells := array config scope id
      let index ← ArrayLocal.resolveIndex selector cells.length
      ArrayLocal.getAt cells index
  | .hash id, .hash => hash config scope id
  | _, _ => none

/-- Strong and weak parent references must name a currently live admitted
container, including its generation. Noncontainers and wrong kinds fail. -/
def containerValue {size : Nat} (config : Config) (state : State size) : WeakSlots.Value → Option Container
  | .strong handle | .weak handle => if state.core.pool.registry handle then classify config handle else none
  | _ => none

def follow {size : Nat} (config : Config) (state : State size) (task : Fin size) : Container → List Hop → Option Container
  | object, [] => some object
  | object, hop :: rest => do
      let cell ← selectedCell config (state.scopes task) object hop
      let value ← CellOwners.lookup state.core.pool.cells cell
      let next ← containerValue config state value
      follow config state task next rest

def resolve {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (root : WeakSlots.Value) (parents : List Hop) : Option Container := do
  let object ← containerValue config state root
  follow config state task object parents

def setScope {size : Nat} (state : State size) (task : Fin size) (scope : Scope)
    (core : CounterRelease.State size) : State size :=
  { core, scopes := fun peer => if peer = task then scope else state.scopes peer }

def setArray (config : Config) (scope : Scope) (id : ArrayId) (cells : List Loc) : Scope :=
  { scope with arrays := Views.put scope.arrays (config.arrays.key id) cells }

def setHash (config : Config) (scope : Scope) (id : HashId) (raw : Option Entry) : Scope :=
  { scope with hashes := HashScopes.restoreKey scope.hashes (config.hashes.key id) raw }

def freshCore {size : Nat} (layout : Layout) (state : State size) (value : WeakSlots.Value) : CounterRelease.State size :=
  { state.core with
    pool := { state.core.pool with cells := state.core.pool.cells ++ [some value] },
    holders := OwnershipCounters.acquire layout.holders state.core.holders state.core.pool.cells.length,
    objects := CounterAcquire.acquireValue layout value state.core.objects }

def prepareArray {size : Nat} (layout : Layout) (config : Config) (state : State size) (task : Fin size)
    (id : ArrayId) (selector : ArrayLocal.Selector) (index : Nat) (previous : Loc) (value : WeakSlots.Value) : State size :=
  let scope := state.scopes task
  let view := setArray config scope id (ArrayLocal.replace (array config scope id) index state.core.pool.cells.length)
  setScope state task { view with pending := .array id selector previous :: scope.pending } (freshCore layout state value)

def prepareHash {size : Nat} (layout : Layout) (config : Config) (state : State size) (task : Fin size)
    (id : HashId) (previous : Loc) (value : WeakSlots.Value) : State size :=
  let scope := state.scopes task
  let raw := Views.get scope.hashes (config.hashes.key id)
  let view := setHash config scope id (some (.cell state.core.pool.cells.length))
  setScope state task { view with pending := .hash id raw previous :: scope.pending } (freshCore layout state value)

def enterArray {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (id : ArrayId)
    (selector : ArrayLocal.Selector) (value : WeakSlots.Value) (state : State size) : Option (State size) :=
  match ArrayLocal.resolveIndex selector (array config (state.scopes task) id).length with
  | none => none
  | some index => match ArrayLocal.getAt (array config (state.scopes task) id) index with
    | none => none
    | some previous => some (prepareArray layout config state task id selector index previous value)

def enterHash {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (id : HashId)
    (value : WeakSlots.Value) (state : State size) : Option (State size) :=
  (hash config (state.scopes task) id).map fun previous => prepareHash layout config state task id previous value

def enterPathArray {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (root : WeakSlots.Value)
    (parents : List Hop) (selector : ArrayLocal.Selector) (value : WeakSlots.Value) (state : State size) : Option (State size) := do
  let .array id ← resolve config state task root parents | none
  enterArray layout config task id selector value state

def prepareRestore {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : Frame) (rest : List Frame) (index : Nat) : State size :=
  let scope := state.scopes task
  let view := match frame with
    | .hash id raw _ => setHash config scope id raw
    | .array id _ previous => setArray config scope id (ArrayLocal.replace (array config scope id) index previous)
  setScope state task { view with pending := rest } state.core

def restoreTarget (config : Config) (scope : Scope) : Frame → Option (Nat × Loc)
  | .hash id _ _ => (hash config scope id).map fun cell => (0, cell)
  | .array id selector _ => match ArrayLocal.resolveIndex selector (array config scope id).length with
    | none => none
    | some index => (ArrayLocal.getAt (array config scope id) index).map fun cell => (index, cell)

def leave {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (state : State size) : Option (State size) :=
  match (state.scopes task).pending with
  | [] => none
  | frame :: rest =>
      (restoreTarget config (state.scopes task) frame).bind fun (index, outgoing) =>
        let staged := prepareRestore config state task frame rest index
        (releaseCell layout task outgoing staged.core).map fun core => { staged with core }

/-- Protected container aliases in external storage cannot be popped here. -/
inductive Scalar where
  | capture (cell : Loc)
  | write (cell : Loc) (value : WeakSlots.Value)
  | dropCapture

def Scalar.action : Scalar → ElementOwners.Scalar
  | .capture cell => .capture cell
  | .write cell value => .write cell value
  | .dropCapture => .dropCapture

def scalar {size : Nat} (layout : Layout) (task : Fin size) (action : Scalar) (state : State size) : Option (State size) :=
  (CounterScopes.step layout task action.action.action state.core).map fun core => { state with core }

theorem classification_preserves_full_handle (config : Config) (handle : Handle) (object : Container)
    (classified : classify config handle = some object) : config.handle object = handle := by
  have found : decide (config.handle object = handle) = true :=
    List.find?_some (p := fun candidate => decide (config.handle candidate = handle)) classified
  exact of_decide_eq_true found

theorem resolved_array_path_captures_target {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (root : WeakSlots.Value) (parents : List Hop) (id : ArrayId) (selector : ArrayLocal.Selector)
    (value : WeakSlots.Value) (resolved : resolve config state task root parents = some (.array id)) :
    enterPathArray layout config task root parents selector value state = enterArray layout config task id selector value state := by
  simp only [enterPathArray, resolved]
  rfl

theorem selected_array_after_update (config : Config) (scope : Scope) (id query : ArrayId) (cells : List Loc) :
    array config (setArray config scope id cells) query = if query = id then cells else array config scope query := by
  by_cases same : query = id
  · subst query; simp only [array, setArray, Views.get_put_here, Option.getD_some, ↓reduceIte]
  · have distinct : config.arrays.key id ≠ config.arrays.key query := fun equal => same (config.arrays.injective equal).symm
    simp only [array, setArray, Views.get_put_elsewhere _ _ _ _ distinct, ite_eq_right same]

theorem selected_hash_after_update (config : Config) (scope : Scope) (id query : HashId) (raw : Option Entry) :
    hash config (setHash config scope id raw) query = if query = id then decodeHash config query raw else hash config scope query := by
  by_cases same : query = id
  · subst query; simp only [hash, setHash, HashScopes.restored_override_is_exact, ↓reduceIte]
  · have distinct : config.hashes.key id ≠ config.hashes.key query := fun equal => same (config.hashes.injective equal).symm
    simp only [hash, setHash, HashScopes.restoring_keeps_other_override _ _ _ _ distinct, ite_eq_right same]

theorem hash_after_array_update (config : Config) (scope : Scope) (id : ArrayId) (cells : List Loc) (query : HashId) :
    hash config (setArray config scope id cells) query = hash config scope query := rfl

theorem array_after_hash_update (config : Config) (scope : Scope) (id : HashId) (raw : Option Entry) (query : ArrayId) :
    array config (setHash config scope id raw) query = array config scope query := rfl

theorem erasure_keeps_cells {size : Nat} (config : Config) (state : State size) :
    (erase config state).pool.cells = state.core.pool.cells := rfl

theorem projected_scope_change {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (scope : Scope) (storage : CellOwners.Cells) :
    (erase config (setScope state task scope { state.core with pool := { state.core.pool with cells := storage } })).pool =
      { ElementOwners.setRoots (erase config state).pool task (roots config scope) with cells := storage } := by
  simp only [erase, setScope, OwnerProjection.state, OwnerProjection.pool, ElementOwners.setRoots, CellPool.commit, CellPool.payload, localContext]
  congr 1
  funext peer
  by_cases same : peer = task
  · subst peer; simp only [↓reduceIte]
  · simp only [ite_eq_right same]

theorem projected_holder_balance {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (scope : Scope) (storage : CellOwners.Cells) (query : Loc) :
    holderCount (erase config (setScope state task scope { state.core with pool := { state.core.pool with cells := storage } })).pool query +
      OwnershipCounters.occurrences query (roots config (state.scopes task)) =
    holderCount (erase config state).pool query + OwnershipCounters.occurrences query (roots config scope) := by
  rw [projected_scope_change]
  exact ElementOwners.root_change_counts_actual_occurrences (erase config state).pool task _ query

theorem projected_fresh_content_count {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (scope : Scope) (value : WeakSlots.Value) (handle : Handle) :
    CellPool.strongCount (erase config (setScope state task scope { state.core with pool := { state.core.pool with cells := state.core.pool.cells ++ [some value] } })).pool handle =
      CellPool.strongCount (erase config state).pool handle + WeakSlots.owns handle value := by
  rw [projected_scope_change]
  have same := ElementOwners.root_change_keeps_content_counts (erase config state).pool task (roots config scope) handle
  simp only [CellPool.strongCount, ElementOwners.root_change_keeps_cells, erasure_keeps_cells] at same
  simp only [CellPool.strongCount, CellOwners.table_count_append, CellOwners.cellCount, erasure_keeps_cells]
  omega

theorem array_binding_occurrence_balance (config : Config) (scope : Scope) (id : ArrayId) (index : Nat)
    (previous fresh query : Loc) (selected : ArrayLocal.getAt (array config scope id) index = some previous) :
    OwnershipCounters.occurrences query (bindings config (setArray config scope id (ArrayLocal.replace (array config scope id) index fresh))) +
      (if query = previous then 1 else 0) =
      OwnershipCounters.occurrences query (bindings config scope) + if query = fresh then 1 else 0 := by
  have replaced := ArrayOwners.replacing_counts_exactly_the_displaced_occurrence _ index previous fresh query selected
  cases id <;>
    simp only [bindings, selected_array_after_update, hash_after_array_update, reduceCtorEq, ↓reduceIte, occurrences_append] <;> omega

theorem hash_binding_occurrence_balance (config : Config) (scope : Scope) (id : HashId) (raw : Option Entry)
    (previous fresh query : Loc) (selected : hash config scope id = some previous)
    (installed : decodeHash config id raw = some fresh) :
    OwnershipCounters.occurrences query (bindings config (setHash config scope id raw)) + (if query = previous then 1 else 0) =
      OwnershipCounters.occurrences query (bindings config scope) + if query = fresh then 1 else 0 := by
  cases id <;>
    simp only [bindings, array_after_hash_update, selected_hash_after_update, reduceCtorEq, ↓reduceIte,
      occurrences_append, installed, selected, Option.toList_some, OwnershipCounters.occurrences, Nat.add_zero] <;> omega

theorem scope_array_entry_root_delta (config : Config) (scope : Scope) (id : ArrayId)
    (selector : ArrayLocal.Selector) (index : Nat) (previous fresh query : Loc)
    (selected : ArrayLocal.getAt (array config scope id) index = some previous) :
    OwnershipCounters.occurrences query (roots config { setArray config scope id (ArrayLocal.replace (array config scope id) index fresh) with
      pending := .array id selector previous :: scope.pending }) =
      OwnershipCounters.occurrences query (roots config scope) + if query = fresh then 1 else 0 := by
  have changed := array_binding_occurrence_balance config scope id index previous fresh query selected
  simp only [roots, occurrences_append, List.map_cons, OwnershipCounters.occurrences, Frame.previous]
  change OwnershipCounters.occurrences query (bindings config (setArray config scope id (ArrayLocal.replace (array config scope id) index fresh))) + _ = _
  omega

theorem scope_hash_entry_root_delta (config : Config) (scope : Scope) (id : HashId) (previous fresh query : Loc)
    (selected : hash config scope id = some previous) :
    OwnershipCounters.occurrences query (roots config { setHash config scope id (some (.cell fresh)) with
      pending := .hash id (Views.get scope.hashes (config.hashes.key id)) previous :: scope.pending }) =
      OwnershipCounters.occurrences query (roots config scope) + if query = fresh then 1 else 0 := by
  have changed := hash_binding_occurrence_balance config scope id (some (.cell fresh)) previous fresh query selected rfl
  simp only [roots, occurrences_append, List.map_cons, OwnershipCounters.occurrences, Frame.previous]
  change OwnershipCounters.occurrences query (bindings config (setHash config scope id (some (.cell fresh)))) + _ = _
  omega

theorem fresh_holder_delta {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (scope : Scope) (value : WeakSlots.Value)
    (changed : ∀ query, OwnershipCounters.occurrences query (roots config scope) =
      OwnershipCounters.occurrences query (roots config (state.scopes task)) + if query = state.core.pool.cells.length then 1 else 0)
    (query : Loc) :
    holderCount (erase config (setScope state task scope (freshCore layout state value))).pool query =
      holderCount (erase config state).pool query + if query = state.core.pool.cells.length then 1 else 0 := by
  have delta := projected_holder_balance config state task scope (state.core.pool.cells ++ [some value]) query
  rw [changed] at delta
  change holderCount (erase config (setScope state task scope { state.core with pool := { state.core.pool with cells := state.core.pool.cells ++ [some value] } })).pool query =
    holderCount (erase config state).pool query + if query = state.core.pool.cells.length then 1 else 0
  omega

theorem fresh_scope_counts_and_coherence {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (scope : Scope) (value : WeakSlots.Value)
    (counted : Counted layout (erase config state)) (well : CellPool.Coherent (erase config state).pool)
    (changed : ∀ query, OwnershipCounters.occurrences query (roots config scope) =
      OwnershipCounters.occurrences query (roots config (state.scopes task)) + if query = state.core.pool.cells.length then 1 else 0) :
    Counted layout (erase config (setScope state task scope (freshCore layout state value))) ∧
      CellPool.Coherent (erase config (setScope state task scope (freshCore layout state value))).pool := by
  constructor
  · constructor
    · intro query
      change OwnershipCounters.get layout.holders (OwnershipCounters.acquire layout.holders state.core.holders state.core.pool.cells.length) query = _
      rw [OwnershipCounters.acquiring_updates_exactly_one_count]
      have before := counted.1 query
      change OwnershipCounters.get layout.holders state.core.holders query = _ at before
      rw [before]
      exact (fresh_holder_delta layout config state task scope value changed query).symm
    · intro handle
      change OwnershipCounters.get layout.objects (CounterAcquire.acquireValue layout value state.core.objects) handle = _
      rw [CounterAcquire.acquired_value_updates_exactly_its_strong_ownership]
      have before := counted.2 handle
      change OwnershipCounters.get layout.objects state.core.objects handle = _ at before
      rw [before]
      exact (projected_fresh_content_count config state task scope value handle).symm
  · apply ArrayOwners.coherent_after_fresh_holder (erase config state).pool _ task value well rfl
    exact fresh_holder_delta layout config state task scope value changed

theorem fresh_scope_keeps_retained {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (scope : Scope) (value : WeakSlots.Value) (retained : Retained config state) :
    Retained config (setScope state task scope (freshCore layout state value)) := retained

theorem changed_scope_is_restorable {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (scope : Scope) (core : CounterRelease.State size) (before : Restorable config state)
    (pending : ∀ frame ∈ scope.pending, match frame with
      | .hash id raw previous => decodeHash config id raw = some previous
      | .array _ _ _ => True) :
    Restorable config (setScope state task scope core) := by
  intro peer frame member
  by_cases same : peer = task
  · subst peer
    simp only [setScope, ↓reduceIte] at member
    exact pending frame member
  · simp only [setScope, ite_eq_right same] at member
    exact before peer frame member

theorem array_preparation_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (id : ArrayId) (selector : ArrayLocal.Selector) (index : Nat) (previous : Loc) (value : WeakSlots.Value)
    (selected : ArrayLocal.getAt (array config (state.scopes task) id) index = some previous)
    (valid : Valid layout config state) :
    Valid layout config (prepareArray layout config state task id selector index previous value) := by
  have checked := fresh_scope_counts_and_coherence layout config state task
    { setArray config (state.scopes task) id (ArrayLocal.replace (array config (state.scopes task) id) index state.core.pool.cells.length) with
      pending := .array id selector previous :: (state.scopes task).pending } value valid.1 valid.2.1
    (scope_array_entry_root_delta config (state.scopes task) id selector index previous state.core.pool.cells.length · selected)
  refine ⟨checked.1, checked.2, fresh_scope_keeps_retained layout config state task _ value valid.2.2.1, ?_⟩
  apply changed_scope_is_restorable config state task _ _ valid.2.2.2
  intro frame member
  rcases List.mem_cons.mp member with same | prior
  · subst frame; exact True.intro
  · exact valid.2.2.2 task frame prior

theorem hash_preparation_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (id : HashId) (previous : Loc) (value : WeakSlots.Value)
    (selected : hash config (state.scopes task) id = some previous) (valid : Valid layout config state) :
    Valid layout config (prepareHash layout config state task id previous value) := by
  have checked := fresh_scope_counts_and_coherence layout config state task
    { setHash config (state.scopes task) id (some (.cell state.core.pool.cells.length)) with
      pending := .hash id (Views.get (state.scopes task).hashes (config.hashes.key id)) previous :: (state.scopes task).pending }
    value valid.1 valid.2.1
    (scope_hash_entry_root_delta config (state.scopes task) id previous state.core.pool.cells.length · selected)
  refine ⟨checked.1, checked.2, fresh_scope_keeps_retained layout config state task _ value valid.2.2.1, ?_⟩
  apply changed_scope_is_restorable config state task _ _ valid.2.2.2
  intro frame member
  rcases List.mem_cons.mp member with same | prior
  · subst frame; exact selected
  · exact valid.2.2.2 task frame prior

theorem every_container_is_listed (object : Container) : object ∈ containers := by
  cases object with
  | array id => cases id <;> decide
  | hash id => cases id <;> decide

theorem strong_member_has_positive_count (handle : Handle) (values : List WeakSlots.Value)
    (member : WeakSlots.Value.strong handle ∈ values) : 0 < WeakSlots.count handle values := by
  induction values with
  | nil => cases member
  | cons value rest ih =>
      rcases List.mem_cons.mp member with same | prior
      · subst value; simp only [WeakSlots.count, WeakSlots.owns, ↓reduceIte]; omega
      · have positive := ih prior
        simp only [WeakSlots.count]
        omega

theorem protected_alias_implies_positive_global_count {size : Nat} (config : Config) (state : State size)
    (task : Fin size) (object : Container) (external : ∀ peer, (state.core.pool.tasks peer).external = pins config) :
    0 < CellPool.strongCount (erase config state).pool (config.handle object) := by
  have listed : WeakSlots.Value.strong (config.handle object) ∈ pins config :=
    List.mem_map_of_mem (every_container_is_listed object)
  have positive := strong_member_has_positive_count (config.handle object) (pins config) listed
  rw [← external task] at positive
  rw [← CellPool.every_snapshot_counts_each_object_owner_once (erase config state).pool task (config.handle object)]
  simp only [CellOwners.strongCount, CellPool.snapshot]
  change 0 < CellOwners.cellCount _ _ + WeakSlots.count _ (state.core.pool.tasks task).external + _
  omega

def restoreScope (config : Config) (scope : Scope) (frame : Frame) (rest : List Frame) (index : Nat) : Scope :=
  let view := match frame with
    | .hash id raw _ => setHash config scope id raw
    | .array id _ previous => setArray config scope id (ArrayLocal.replace (array config scope id) index previous)
  { view with pending := rest }

def Displaced (config : Config) (scope : Scope) (frame : Frame) (index : Nat) (outgoing : Loc) : Prop :=
  match frame with
  | .hash id raw previous => hash config scope id = some outgoing ∧ decodeHash config id raw = some previous
  | .array id _ _ => ArrayLocal.getAt (array config scope id) index = some outgoing

theorem scope_restore_root_delta (config : Config) (scope : Scope) (frame : Frame) (rest : List Frame)
    (index : Nat) (outgoing query : Loc) (pending : scope.pending = frame :: rest)
    (selected : Displaced config scope frame index outgoing) :
    OwnershipCounters.occurrences query (roots config (restoreScope config scope frame rest index)) +
      (if query = outgoing then 1 else 0) = OwnershipCounters.occurrences query (roots config scope) := by
  cases frame with
  | array id selector previous =>
      have changed := array_binding_occurrence_balance config scope id index outgoing previous query selected
      simp only [restoreScope, roots, occurrences_append, pending, List.map_cons, OwnershipCounters.occurrences, Frame.previous]
      change OwnershipCounters.occurrences query (bindings config (setArray config scope id (ArrayLocal.replace (array config scope id) index previous))) + _ + _ = _
      omega
  | hash id raw previous =>
      have changed := hash_binding_occurrence_balance config scope id raw outgoing previous query selected.1 selected.2
      simp only [restoreScope, roots, occurrences_append, pending, List.map_cons, OwnershipCounters.occurrences, Frame.previous]
      change OwnershipCounters.occurrences query (bindings config (setHash config scope id raw)) + _ + _ = _
      omega

theorem projected_restore_holder_delta {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : Frame) (rest : List Frame) (index : Nat) (outgoing query : Loc)
    (pending : (state.scopes task).pending = frame :: rest) (selected : Displaced config (state.scopes task) frame index outgoing) :
    holderCount (erase config state).pool query =
      holderCount (erase config (prepareRestore config state task frame rest index)).pool query + if query = outgoing then 1 else 0 := by
  have scopeChanged := scope_restore_root_delta config (state.scopes task) frame rest index outgoing query pending selected
  have changed := projected_holder_balance config state task (restoreScope config (state.scopes task) frame rest index) state.core.pool.cells query
  change holderCount (erase config (setScope state task (restoreScope config (state.scopes task) frame rest index) state.core)).pool query +
    OwnershipCounters.occurrences query (roots config (state.scopes task)) =
      holderCount (erase config state).pool query + OwnershipCounters.occurrences query (roots config (restoreScope config (state.scopes task) frame rest index)) at changed
  change holderCount (erase config state).pool query =
    holderCount (erase config (setScope state task (restoreScope config (state.scopes task) frame rest index) state.core)).pool query + _
  omega

theorem projected_restore_content_unchanged {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : Frame) (rest : List Frame) (index : Nat) (handle : Handle) :
    CellPool.strongCount (erase config (prepareRestore config state task frame rest index)).pool handle =
      CellPool.strongCount (erase config state).pool handle := by
  change CellPool.strongCount (erase config (setScope state task (restoreScope config (state.scopes task) frame rest index)
    { state.core with pool := { state.core.pool with cells := state.core.pool.cells } })).pool handle = _
  rw [projected_scope_change]
  exact ElementOwners.root_change_keeps_content_counts (erase config state).pool task _ handle

theorem array_cell_is_binding_root (config : Config) (scope : Scope) (id : ArrayId) (index : Nat) (cell : Loc)
    (selected : ArrayLocal.getAt (array config scope id) index = some cell) : cell ∈ roots config scope := by
  have member := ArrayScopes.get_at_returns_member _ _ _ selected
  apply List.mem_append_left
  simp only [bindings, List.mem_append]
  cases id with
  | root => exact Or.inl (Or.inl (Or.inl (Or.inl member)))
  | original => exact Or.inl (Or.inl (Or.inl (Or.inr member)))
  | replacement => exact Or.inl (Or.inl (Or.inr member))

theorem hash_cell_is_binding_root (config : Config) (scope : Scope) (id : HashId) (cell : Loc)
    (selected : hash config scope id = some cell) : cell ∈ roots config scope := by
  apply List.mem_append_left
  simp only [bindings, List.mem_append]
  cases id with
  | original => exact Or.inl (Or.inr (by rw [selected]; exact List.mem_cons_self))
  | replacement => exact Or.inr (by rw [selected]; exact List.mem_cons_self)

theorem displaced_cell_is_occupied {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : Frame) (index : Nat) (outgoing : Loc) (selected : Displaced config (state.scopes task) frame index outgoing)
    (well : CellPool.Coherent (erase config state).pool) :
    ∃ value, CellOwners.lookup state.core.pool.cells outgoing = some value := by
  apply (well outgoing).mpr
  refine ⟨task, List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl ?_)))⟩
  change outgoing ∈ roots config (state.scopes task)
  cases frame with
  | hash id raw previous => exact hash_cell_is_binding_root config (state.scopes task) id outgoing selected.1
  | array id selector previous => exact array_cell_is_binding_root config (state.scopes task) id index outgoing selected

theorem restore_stage_keeps_metadata {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : Frame) (rest : List Frame) (index : Nat) (retained : Retained config state)
    (restorable : Restorable config state) (pending : (state.scopes task).pending = frame :: rest) :
    Retained config (prepareRestore config state task frame rest index) ∧
      Restorable config (prepareRestore config state task frame rest index) := by
  refine ⟨retained, ?_⟩
  apply changed_scope_is_restorable config state task _ _ restorable
  intro prior member
  exact restorable task prior (pending ▸ List.mem_cons_of_mem frame member)

theorem finish_projected_release {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (outgoing : Loc) (old : WeakSlots.Value)
    (occupied : CellOwners.lookup state.core.pool.cells outgoing = some old)
    (pending : PendingCell layout (erase config state) outgoing)
    (topology : CellOwners.PendingRelease outgoing (CellPool.snapshot (erase config state).pool task))
    (retained : Retained config state) (restorable : Restorable config state) :
    ∃ core, releaseCell layout task outgoing state.core = some core ∧ Valid layout config { state with core } ∧
      some (erase config { state with core }).pool = scanReleaseCell task outgoing (erase config state).pool := by
  obtain ⟨expected, projectedStep, accurate, saved, well, projected⟩ :=
    ElementOwners.counter_release_with_pending_topology layout (erase config state) task outgoing old occupied pending topology
  have commuting := OwnerProjection.release_cell_commutes_with_projection layout (fun peer => roots config (state.scopes peer)) state.core task outgoing
  rw [erase, commuting] at projectedStep
  cases completed : releaseCell layout task outgoing state.core with
  | none => rw [completed, Option.map_none] at projectedStep; cases projectedStep
  | some core =>
      rw [completed, Option.map_some] at projectedStep
      have equal : expected = erase config { state with core } := (Option.some.inj projectedStep).symm
      rw [equal] at accurate well projected
      have tasks := OwnerProjection.cell_release_keeps_task_payloads layout state.core core task outgoing completed
      have privateData : ∀ peer, (core.pool.tasks peer).saved = [] ∧ (core.pool.tasks peer).external = pins config := by
        intro peer; rw [tasks]; exact retained.1 peer
      have live : ∀ object, core.pool.registry (config.handle object) = true := by
        intro object
        have remaining := protected_alias_implies_positive_global_count config { state with core } task object (fun peer => (privateData peer).2)
        exact (OwnerProjection.scan_cell_release_preserves_remaining_liveness (erase config state).pool
          (erase config { state with core }).pool task outgoing old (config.handle object) occupied projected remaining).trans (retained.2 object)
      exact ⟨core, rfl, ⟨accurate, well, ⟨privateData, live⟩, restorable⟩, projected⟩

theorem restore_then_release_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (frame : Frame) (rest : List Frame) (index : Nat) (outgoing : Loc)
    (frames : (state.scopes task).pending = frame :: rest)
    (selected : Displaced config (state.scopes task) frame index outgoing) (valid : Valid layout config state) :
    ∃ core, releaseCell layout task outgoing (prepareRestore config state task frame rest index).core = some core ∧
      Valid layout config { prepareRestore config state task frame rest index with core } ∧
      some (erase config { prepareRestore config state task frame rest index with core }).pool =
        scanReleaseCell task outgoing (erase config (prepareRestore config state task frame rest index)).pool := by
  let staged := prepareRestore config state task frame rest index
  have pending : PendingCell layout (erase config staged) outgoing := by
    constructor
    · intro query
      rw [← projected_restore_holder_delta config state task frame rest index outgoing query frames selected]
      exact valid.1.1 query
    · intro handle
      rw [projected_restore_content_unchanged]
      exact valid.1.2 handle
  obtain ⟨old, occupied⟩ := displaced_cell_is_occupied config state task frame index outgoing selected valid.2.1
  have topology := ArrayOwners.pending_topology_after_one_holder_removed (erase config state).pool
    (erase config staged).pool task outgoing valid.2.1 rfl
    (fun query => projected_restore_holder_delta config state task frame rest index outgoing query frames selected)
  have metadata := restore_stage_keeps_metadata config state task frame rest index valid.2.2.1 valid.2.2.2 frames
  exact finish_projected_release layout config staged task outgoing old occupied pending topology metadata.1 metadata.2

theorem capture_pop_keeps_metadata {size : Nat} (before : CellPool.Pool size) (task peer : Fin size) (rest : List Loc) :
    ((popCapture before task rest).tasks peer).saved = (before.tasks peer).saved ∧
      ((popCapture before task rest).tasks peer).external = (before.tasks peer).external := by
  by_cases same : peer = task
  · subst peer; simp only [popCapture, CellPool.commit, CellPool.payload, localContext, ↓reduceIte, and_self]
  · simp only [popCapture, CellPool.commit, ite_eq_right same, and_self]

theorem scalar_core_keeps_metadata {size : Nat} (layout : Layout) (before after : CounterRelease.State size)
    (task : Fin size) (action : Scalar) (executed : CounterScopes.step layout task action.action.action before = some after) :
    ∀ peer, (after.pool.tasks peer).saved = (before.pool.tasks peer).saved ∧
      (after.pool.tasks peer).external = (before.pool.tasks peer).external := by
  cases action with
  | capture cell =>
      cases found : CellOwners.lookup before.pool.cells cell with
      | none => simp only [Scalar.action, ElementOwners.Scalar.action, CounterScopes.step, CounterAcquire.step, found] at executed; cases executed
      | some value =>
          simp only [Scalar.action, ElementOwners.Scalar.action, CounterScopes.step, CounterAcquire.step, found, Option.some.injEq] at executed
          subst after
          intro peer
          exact capture_pop_keeps_metadata before.pool task peer (cell :: (before.pool.tasks task).captured)
  | write cell value =>
      cases found : CellOwners.lookup before.pool.cells cell with
      | none => simp only [Scalar.action, ElementOwners.Scalar.action, CounterScopes.step, found] at executed; cases executed
      | some old =>
          simp only [Scalar.action, ElementOwners.Scalar.action, CounterScopes.step, found] at executed
          have tasks := OwnerProjection.value_release_keeps_task_payloads layout
            { before with
              pool := CounterScopes.replace before.pool cell value,
              objects := CounterAcquire.acquireValue layout value before.objects } after task old executed
          intro peer; rw [tasks]; exact ⟨rfl, rfl⟩
  | dropCapture =>
      cases captured : (before.pool.tasks task).captured with
      | nil => simp only [Scalar.action, ElementOwners.Scalar.action, CounterScopes.step, CounterRelease.step, captured] at executed; cases executed
      | cons cell rest =>
          simp only [Scalar.action, ElementOwners.Scalar.action, CounterScopes.step, CounterRelease.step, captured] at executed
          have tasks := OwnerProjection.cell_release_keeps_task_payloads layout
            { before with pool := popCapture before.pool task rest } after task cell executed
          intro peer; rw [tasks]; exact capture_pop_keeps_metadata before.pool task peer rest

theorem scalar_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state result : State size)
    (task : Fin size) (action : Scalar) (valid : Valid layout config state)
    (executed : scalar layout task action state = some result) : Valid layout config result := by
  cases completed : CounterScopes.step layout task action.action.action state.core with
  | none => simp only [scalar, completed, Option.map_none] at executed; cases executed
  | some core =>
      simp only [scalar, completed, Option.map_some, Option.some.injEq] at executed
      subst result
      have projectedStep : CounterScopes.step layout task action.action.action (erase config state) =
          some (erase config { state with core }) := by
        rw [erase, OwnerProjection.scalar_step_commutes_with_projection, completed, Option.map_some]
        rfl
      have refined := CounterScopes.every_scalar_step_refines_reference layout (erase config state) task action.action.action valid.1 valid.2.1
      have reference : CellPool.executeAt task action.action.action (erase config state).pool =
          some (erase config { state with core }).pool := by
        have same := refined.1
        rw [projectedStep, Option.map_some] at same
        exact same.symm
      have metadata := scalar_core_keeps_metadata layout state.core core task action completed
      have privateData : ∀ peer, (core.pool.tasks peer).saved = [] ∧ (core.pool.tasks peer).external = pins config := by
        intro peer
        exact ⟨(metadata peer).1.trans (valid.2.2.1.1 peer).1, (metadata peer).2.trans (valid.2.2.1.1 peer).2⟩
      have live : ∀ object, core.pool.registry (config.handle object) = true := by
        intro object
        have remaining := protected_alias_implies_positive_global_count config { state with core } task object (fun peer => (privateData peer).2)
        exact (CellPool.task_step_cannot_retire_a_globally_owned_referent (erase config state).pool
          (erase config { state with core }).pool task action.action.action (config.handle object) reference remaining).trans (valid.2.2.1.2 object)
      exact ⟨refined.2 _ projectedStep,
        CellPool.actual_task_step_preserves_global_cell_ownership task action.action.action _ _ valid.2.1 reference,
        ⟨privateData, live⟩, valid.2.2.2⟩

theorem selected_restore_target_is_displaced (config : Config) (scope : Scope) (frame : Frame)
    (index : Nat) (outgoing : Loc) (selected : restoreTarget config scope frame = some (index, outgoing))
    (correct : match frame with | .hash id raw previous => decodeHash config id raw = some previous | .array _ _ _ => True) :
    Displaced config scope frame index outgoing := by
  cases frame with
  | hash id raw previous =>
      cases found : hash config scope id with
      | none => simp only [restoreTarget, found, Option.map_none] at selected; cases selected
      | some cell =>
          simp only [restoreTarget, found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
          rcases selected with ⟨sameIndex, sameCell⟩
          subst index; subst outgoing; exact ⟨found, correct⟩
  | array id selector previous =>
      cases resolved : ArrayLocal.resolveIndex selector (array config scope id).length with
      | none => simp only [restoreTarget, resolved] at selected; cases selected
      | some position =>
          cases found : ArrayLocal.getAt (array config scope id) position with
          | none => simp only [restoreTarget, resolved, found, Option.map_none] at selected; cases selected
          | some cell =>
              simp only [restoreTarget, resolved, found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
              rcases selected with ⟨sameIndex, sameCell⟩
              subst index; subst outgoing; exact found

theorem enter_array_result_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state result : State size)
    (task : Fin size) (id : ArrayId) (selector : ArrayLocal.Selector) (value : WeakSlots.Value)
    (valid : Valid layout config state) (executed : enterArray layout config task id selector value state = some result) :
    Valid layout config result := by
  cases resolved : ArrayLocal.resolveIndex selector (array config (state.scopes task) id).length with
  | none => simp only [enterArray, resolved] at executed; cases executed
  | some index =>
      cases selected : ArrayLocal.getAt (array config (state.scopes task) id) index with
      | none => simp only [enterArray, resolved, selected] at executed; cases executed
      | some previous =>
          simp only [enterArray, resolved, selected, Option.some.injEq] at executed
          subst result
          exact array_preparation_preserves_valid layout config state task id selector index previous value selected valid

theorem enter_hash_result_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state result : State size)
    (task : Fin size) (id : HashId) (value : WeakSlots.Value) (valid : Valid layout config state)
    (executed : enterHash layout config task id value state = some result) : Valid layout config result := by
  cases selected : hash config (state.scopes task) id with
  | none => simp only [enterHash, selected, Option.map_none] at executed; cases executed
  | some previous =>
      simp only [enterHash, selected, Option.map_some, Option.some.injEq] at executed
      subst result
      exact hash_preparation_preserves_valid layout config state task id previous value selected valid

theorem leave_result_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state result : State size)
    (task : Fin size) (valid : Valid layout config state) (executed : leave layout config task state = some result) :
    Valid layout config result := by
  cases frames : (state.scopes task).pending with
  | nil => simp only [leave, frames] at executed; cases executed
  | cons frame rest =>
      cases selected : restoreTarget config (state.scopes task) frame with
      | none => simp only [leave, frames, selected, Option.bind_none] at executed; cases executed
      | some pair =>
          obtain ⟨index, outgoing⟩ := pair
          have correct := valid.2.2.2 task frame (frames ▸ List.mem_cons_self)
          have displaced : Displaced config (state.scopes task) frame index outgoing := by
            cases frame with
            | hash id raw previous => exact selected_restore_target_is_displaced config (state.scopes task) (.hash id raw previous) index outgoing selected correct
            | array id selector previous => exact selected_restore_target_is_displaced config (state.scopes task) (.array id selector previous) index outgoing selected correct
          obtain ⟨core, completed, well, projected⟩ :=
            restore_then_release_preserves_valid layout config state task frame rest index outgoing frames displaced valid
          simp only [leave, frames, selected, Option.bind_some] at executed
          rw [completed, Option.map_some, Option.some.injEq] at executed
          subst result
          exact well

def enterPathHash {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (root : WeakSlots.Value)
    (parents : List Hop) (value : WeakSlots.Value) (state : State size) : Option (State size) := do
  let .hash id ← resolve config state task root parents | none
  enterHash layout config task id value state

inductive Action where
  | array (id : ArrayId) (selector : ArrayLocal.Selector) (value : WeakSlots.Value)
  | hash (id : HashId) (value : WeakSlots.Value)
  | pathArray (root : WeakSlots.Value) (parents : List Hop) (selector : ArrayLocal.Selector) (value : WeakSlots.Value)
  | pathHash (root : WeakSlots.Value) (parents : List Hop) (value : WeakSlots.Value)
  | scalar (action : Scalar)
  | leave
  | output (value : String)

def step {size : Nat} (layout : Layout) (config : Config) (task : Fin size) : Action → State size → Option (State size)
  | .array id selector value, state => enterArray layout config task id selector value state
  | .hash id value, state => enterHash layout config task id value state
  | .pathArray root parents selector value, state => enterPathArray layout config task root parents selector value state
  | .pathHash root parents value, state => enterPathHash layout config task root parents value state
  | .scalar action, state => scalar layout task action state
  | .leave, state => leave layout config task state
  | .output value, state => some { state with core := { state.core with
      pool := { state.core.pool with events := state.core.pool.events ++ [.output value] } } }

theorem actual_mixed_step_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state result : State size)
    (task : Fin size) (action : Action) (valid : Valid layout config state)
    (executed : step layout config task action state = some result) : Valid layout config result := by
  cases action with
  | array id selector value => exact enter_array_result_preserves_valid layout config state result task id selector value valid executed
  | hash id value => exact enter_hash_result_preserves_valid layout config state result task id value valid executed
  | scalar action => exact scalar_preserves_valid layout config state result task action valid executed
  | leave => exact leave_result_preserves_valid layout config state result task valid executed
  | output value => cases executed; exact valid
  | pathArray root parents selector value =>
      cases resolved : resolve config state task root parents with
      | none => simp only [step, enterPathArray, resolved] at executed; cases executed
      | some object =>
          cases object with
          | hash id => simp only [step, enterPathArray, resolved] at executed; cases executed
          | array id =>
              simp only [step, enterPathArray, resolved] at executed
              exact enter_array_result_preserves_valid layout config state result task id selector value valid executed
  | pathHash root parents value =>
      cases resolved : resolve config state task root parents with
      | none => simp only [step, enterPathHash, resolved] at executed; cases executed
      | some object =>
          cases object with
          | array id => simp only [step, enterPathHash, resolved] at executed; cases executed
          | hash id =>
              simp only [step, enterPathHash, resolved] at executed
              exact enter_hash_result_preserves_valid layout config state result task id value valid executed

def select {size : Nat} (task : Fin size) (state : State size) : State size :=
  { state with core := CounterRelease.select task state.core }

def run {size : Nat} : Layout → Config → List (Fin size × Action) → State size → Option (State size)
  | _, _, [], state => some state
  | layout, config, (task, action) :: rest, state =>
      (step layout config task action (select task state)).bind (run layout config rest)

theorem finite_mixed_schedules_preserve_projected_ownership_and_retention {size : Nat}
    (layout : Layout) (config : Config) (actions : List (Fin size × Action)) (state result : State size)
    (valid : Valid layout config state) (executed : run layout config actions state = some result) : Valid layout config result := by
  induction actions generalizing state with
  | nil => cases executed; exact valid
  | cons action rest ih =>
      cases completed : step layout config action.1 action.2 (select action.1 state) with
      | none => simp only [run, completed, Option.bind_none] at executed; cases executed
      | some next =>
          simp only [run, completed, Option.bind_some] at executed
          have selectedValid : Valid layout config (select action.1 state) := valid
          exact ih next (actual_mixed_step_preserves_valid layout config (select action.1 state) next action.1 action.2 selectedValid completed) executed

def bootstrap {size : Nat} (layout : Layout) (config : Config) (before : CellPool.Pool size) (scopes : Fin size → Scope) : State size :=
  let raw : State size := { core := { pool := before, holders := .empty, objects := .empty }, scopes }
  let counted := CounterRelease.bootstrap layout (erase config raw).pool
  { raw with core := { raw.core with holders := counted.holders, objects := counted.objects } }

theorem bootstrap_uses_projected_aggregate_roots {size : Nat} (layout : Layout) (config : Config)
    (before : CellPool.Pool size) (scopes : Fin size → Scope) :
    Counted layout (erase config (bootstrap layout config before scopes)) :=
  CounterRelease.bootstrap_counts_all_owners_once layout _

theorem scalar_keeps_all_container_views_and_frames {size : Nat} (layout : Layout) (state result : State size)
    (task : Fin size) (action : Scalar) (executed : scalar layout task action state = some result) :
    result.scopes = state.scopes := by
  cases completed : CounterScopes.step layout task action.action.action state.core with
  | none => simp only [scalar, completed, Option.map_none] at executed; cases executed
  | some core =>
      simp only [scalar, completed, Option.map_some, Option.some.injEq] at executed
      subst result; rfl

theorem successful_array_leave_restores_the_captured_container {size : Nat} (layout : Layout) (config : Config)
    (state result : State size) (task : Fin size) (id : ArrayId) (selector : ArrayLocal.Selector)
    (previous : Loc) (rest : List Frame) (frames : (state.scopes task).pending = .array id selector previous :: rest)
    (executed : leave layout config task state = some result) :
    ∃ index, ArrayLocal.resolveIndex selector (array config (state.scopes task) id).length = some index ∧
      ArrayLocal.getAt (array config (result.scopes task) id) index = some previous ∧
      (result.scopes task).hashes = (state.scopes task).hashes ∧
      (∀ other, other ≠ id → array config (result.scopes task) other = array config (state.scopes task) other) ∧
      (result.scopes task).pending = rest := by
  cases resolved : ArrayLocal.resolveIndex selector (array config (state.scopes task) id).length with
  | none => simp only [leave, frames, restoreTarget, resolved, Option.bind_none] at executed; cases executed
  | some index =>
      cases found : ArrayLocal.getAt (array config (state.scopes task) id) index with
      | none => simp only [leave, frames, restoreTarget, resolved, found, Option.map_none, Option.bind_none] at executed; cases executed
      | some outgoing =>
          simp only [leave, frames, restoreTarget, resolved, found, Option.map_some, Option.bind_some] at executed
          cases released : releaseCell layout task outgoing (prepareRestore config state task (.array id selector previous) rest index).core with
          | none => rw [released, Option.map_none] at executed; cases executed
          | some core =>
              rw [released, Option.map_some, Option.some.injEq] at executed
              subst result
              refine ⟨index, rfl, ?_, ?_, ?_, ?_⟩
              · simp only [prepareRestore, setScope, ↓reduceIte, array, setArray, Views.get_put_here, Option.getD_some]
                exact ArrayLocal.replace_selects_new_cell (array config (state.scopes task) id) index previous
                  (ArrayLocal.resolved_index_is_in_range selector _ index resolved)
              · simp only [prepareRestore, setScope, ↓reduceIte, setArray]
              · intro other different
                simp only [prepareRestore, setScope, ↓reduceIte]
                change array config (setArray config (state.scopes task) id (ArrayLocal.replace (array config (state.scopes task) id) index previous)) other = _
                rw [selected_array_after_update, ite_eq_right different]
              · simp only [prepareRestore, setScope, ↓reduceIte]

end PerlLocal.MixedOwners
