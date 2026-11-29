import PerlLocal.TextArena
import PerlLocal.ArrayOwners
import PerlLocal.TargetLifetime

/-! One shared text arena and weak registry with admitted task-relative ARRAY
views. Explicit incoming strong values/frame holds own the target; each live
view contributes its children once. No re-admission or weak-only acquisition. -/
namespace PerlLocal.ViewLifetime

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

local instance finEquality {size : Nat} : BEq (Fin size) := ⟨fun left right => decide (left = right)⟩
local instance finEqualityIsReflexive {size : Nat} : ReflBEq (Fin size) where
  rfl := by intro identity; exact decide_eq_true rfl
local instance finEqualityIsLawful {size : Nat} : LawfulBEq (Fin size) where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

structure Config where
  keys : OwnershipCounters.Encoding Nat
  target : WeakSlots.Handle
  observedIndex : Nat

structure Task where
  shape : Option (List Nat)
  frames : List (ArrayLocal.Saved Nat) := []
  values : List WeakSlots.Value := []
  captured : List Nat := []

def Task.owners (task : Task) : Nat := task.values.length + task.frames.length

def Task.empty (task : Task) : Bool := task.values.isEmpty && task.frames.isEmpty

theorem Task.empty_iff_no_owners (task : Task) : task.empty = true ↔ task.owners = 0 := by
  cases values : task.values <;> cases frames : task.frames <;>
    simp only [Task.empty, Task.owners, values, frames, List.isEmpty_nil, List.isEmpty_cons,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, List.length_nil, List.length_cons]
  all_goals constructor
  all_goals intro impossible
  all_goals first | exact False.elim impossible | omega

def Task.roots (task : Task) : List Nat :=
  task.shape.getD [] ++ task.frames.map (·.previous) ++ task.captured

structure State (size : Nat) where
  arena : TextArena.State
  targetCounter : OwnershipCounters.Table
  tasks : Fin size → Task
  registry : WeakSlots.Registry
  observer : WeakSlots.Handle
  events : List WeakSlots.Event := []
  selected : Fin size

def total {size : Nat} (measure : Fin size → Nat) : Nat := ((List.finRange size).map measure).sum

def holderCount {size : Nat} (state : State size) (cell : Nat) : Nat :=
  total fun task => OwnershipCounters.occurrences cell (state.tasks task).roots

def objectOwners {size : Nat} (state : State size) : Nat := total fun task => (state.tasks task).owners

def setTask {size : Nat} (state : State size) (task : Fin size) (value : Task) : State size :=
  { state with tasks := fun peer => if peer = task then value else state.tasks peer }

def select {size : Nat} (task : Fin size) (state : State size) : State size := { state with selected := task }

def readAt {size : Nat} (state : State size) (task : Fin size) (index : Nat) : Option String := do
  let shape ← (state.tasks task).shape
  let cell ← ArrayLocal.getAt shape index
  let value ← CellOwners.lookup state.arena.cells cell
  match value with | .text text => some text | _ => none

def readCaptured {size : Nat} (state : State size) (task : Fin size) (slot : Nat) : Option String := do
  let cell ← ArrayLocal.getAt (state.tasks task).captured slot
  let value ← CellOwners.lookup state.arena.cells cell
  match value with | .text text => some text | _ => none

def weak {size : Nat} (state : State size) : WeakSlots.Observed := WeakSlots.observe state.registry (.weak state.observer)

def readWeak {size : Nat} (cfg : Config) (state : State size) (task : Fin size) (index : Nat) : Option String :=
  match weak state with
  | .object handle true => if handle = cfg.target then readAt state task index else none
  | _ => none

structure MemoryValid {size : Nat} (cfg : Config) (state : State size) : Prop where
  arena : TextArena.Coherent cfg.keys state.arena
  cells : ∀ cell, TextArena.count cfg.keys state.arena cell = holderCount state cell

structure CoreValid {size : Nat} (cfg : Config) (state : State size) : Prop where
  objects : OwnershipCounters.get TargetLifetime.encoding state.targetCounter () = objectOwners state
  active : ∀ task, (state.tasks task).shape.isSome = decide (0 < (state.tasks task).owners)
  incoming : ∀ task value, value ∈ (state.tasks task).values → value = .strong cfg.target
  live : state.registry cfg.target = decide (0 < objectOwners state)

structure Valid {size : Nat} (cfg : Config) (state : State size) : Prop extends MemoryValid cfg state, CoreValid cfg state

def selectedCell {size : Nat} (state : State size) (selector : ArrayLocal.Selector) : Option Nat := do
  let shape ← (state.tasks state.selected).shape
  let index ← ArrayLocal.resolveIndex selector shape.length
  ArrayLocal.getAt shape index

def releaseCell {size : Nat} (cfg : Config) (cell : Nat) (state : State size) : Option (State size) :=
  (TextArena.release cfg.keys cell state.arena).map fun arena => { state with arena }

/-- Shape membership is removed once. The actual positional occurrences are
then dropped through maintained cell counts, preserving aliases and peers. -/
def retireView {size : Nat} (cfg : Config) (state : State size) : Option (State size) :=
  match (state.tasks state.selected).shape with
  | none => none
  | some shape =>
      let staged := setTask state state.selected { state.tasks state.selected with shape := none }
      (TextArena.releaseMany cfg.keys shape state.arena).map fun arena => { staged with arena }

def markDeath {size : Nat} (cfg : Config) (state : State size) : State size := {
  state with
  events := state.events ++ [.destroy cfg.target
    (match readAt state state.selected cfg.observedIndex with | some text => .text text | none => .undef)]
  registry := WeakSlots.retire state.registry cfg.target }

/-- Owner metadata has already lost one actual incoming value or frame hold.
The releasing view remains staged until the global last test and destructor. -/
def releaseTarget {size : Nat} (cfg : Config) (state : State size) : Option (State size) :=
  (OwnershipCounters.release TargetLifetime.encoding state.targetCounter ()).bind fun (counter, last) =>
    let updated := { state with targetCounter := counter }
    if last then
      if (state.tasks state.selected).empty then retireView cfg (markDeath cfg updated) else none
    else if (state.tasks state.selected).empty then retireView cfg updated else some updated

def dropValue {size : Nat} (cfg : Config) (state : State size) : Option (State size) :=
  match (state.tasks state.selected).values, (state.tasks state.selected).shape with
  | value :: rest, some _ => if value = .strong cfg.target then
      releaseTarget cfg (setTask state state.selected { state.tasks state.selected with values := rest }) else none
  | _, _ => none

def copyValue {size : Nat} (cfg : Config) (slot : Nat) (state : State size) : Option (State size) :=
  (ArrayLocal.getAt (state.tasks state.selected).values slot).bind fun value =>
    if value = .strong cfg.target ∧ state.registry cfg.target = true then
      match (state.tasks state.selected).shape with
      | none => none
      | some _ => some { setTask state state.selected
          { state.tasks state.selected with values := value :: (state.tasks state.selected).values } with
          targetCounter := OwnershipCounters.acquire TargetLifetime.encoding state.targetCounter () }
    else none

def prepareFresh {size : Nat} (cfg : Config) (state : State size) (shape : List Nat) (index previous : Nat)
    (selector : ArrayLocal.Selector) (text : String) (localize : Bool) : State size :=
  let current := state.tasks state.selected
  let next := { current with
    shape := some (ArrayLocal.replace shape index state.arena.cells.length)
    frames := if localize then { selector, previous } :: current.frames else current.frames }
  { setTask state state.selected next with
    arena := TextArena.fresh cfg.keys text state.arena
    targetCounter := if localize then OwnershipCounters.acquire TargetLifetime.encoding state.targetCounter () else state.targetCounter }

def freshBinding {size : Nat} (cfg : Config) (selector : ArrayLocal.Selector) (text : String)
    (localize : Bool) (state : State size) : Option (State size) := do
  let shape ← (state.tasks state.selected).shape
  let index ← ArrayLocal.resolveIndex selector shape.length
  let previous ← ArrayLocal.getAt shape index
  let staged := prepareFresh cfg state shape index previous selector text localize
  if localize then some staged else releaseCell cfg previous staged

def prepareRestore {size : Nat} (state : State size) (shape : List Nat) (index : Nat)
    (saved : ArrayLocal.Saved Nat) (rest : List (ArrayLocal.Saved Nat)) : State size :=
  setTask state state.selected { state.tasks state.selected with
    shape := some (ArrayLocal.replace shape index saved.previous)
    frames := rest }

def leave {size : Nat} (cfg : Config) (state : State size) : Option (State size) := do
  let saved :: rest := (state.tasks state.selected).frames | none
  let shape ← (state.tasks state.selected).shape
  let index ← ArrayLocal.resolveIndex saved.selector shape.length
  let outgoing ← ArrayLocal.getAt shape index
  let staged := prepareRestore state shape index saved rest
  let released ← releaseCell cfg outgoing staged
  releaseTarget cfg released

def capture {size : Nat} (cfg : Config) (selector : ArrayLocal.Selector) (state : State size) : Option (State size) :=
  (selectedCell state selector).bind fun cell =>
    (TextArena.capture cfg.keys cell state.arena).map fun arena =>
      { setTask state state.selected { state.tasks state.selected with captured := cell :: (state.tasks state.selected).captured } with arena }

def dropCapture {size : Nat} (cfg : Config) (state : State size) : Option (State size) :=
  match (state.tasks state.selected).captured with
  | [] => none
  | cell :: rest => releaseCell cfg cell
      (setTask state state.selected { state.tasks state.selected with captured := rest })

def write {size : Nat} (selector : ArrayLocal.Selector) (text : String) (state : State size) : Option (State size) :=
  (selectedCell state selector).bind fun cell =>
    (TextArena.write cell text state.arena).map fun arena => { state with arena }

inductive Action (size : Nat) where
  | select (task : Fin size)
  | copyValue (slot : Nat)
  | dropValue
  | enter (selector : ArrayLocal.Selector) (text : String)
  | rebind (selector : ArrayLocal.Selector) (text : String)
  | leave
  | capture (selector : ArrayLocal.Selector)
  | dropCapture
  | write (selector : ArrayLocal.Selector) (text : String)

def step {size : Nat} (cfg : Config) : Action size → State size → Option (State size)
  | .select task, state => some (select task state)
  | .copyValue slot, state => copyValue cfg slot state
  | .dropValue, state => dropValue cfg state
  | .enter selector text, state => freshBinding cfg selector text true state
  | .rebind selector text, state => freshBinding cfg selector text false state
  | .leave, state => leave cfg state
  | .capture selector, state => capture cfg selector state
  | .dropCapture, state => dropCapture cfg state
  | .write selector text, state => write selector text state

def run {size : Nat} (cfg : Config) : List (Action size) → State size → Option (State size)
  | [], state => some state
  | action :: rest, state => (step cfg action state).bind (run cfg rest)

/-- Initialization alone enumerates admitted roots. Point commands never call
Task.roots, holderCount or objectOwners. No re-admission operation is supplied. -/
def bootstrap {size : Nat} (cfg : Config) (cells : CellOwners.Cells) (tasks : Fin size → Task)
    (selected : Fin size) : State size :=
  let owners := total fun task => (tasks task).owners
  {
  arena := { cells, holders := OwnershipCounters.fromKeys cfg.keys ((List.finRange size).flatMap fun task => (tasks task).roots) }
  targetCounter := Views.put .empty (TargetLifetime.encoding.key ()) owners
  tasks
  registry := fun handle => if handle = cfg.target then decide (0 < owners) else false
  observer := cfg.target
  selected }

theorem flattened_occurrences_equal_task_sum {size : Nat} (ids : List (Fin size))
    (tasks : Fin size → Task) (cell : Nat) :
    OwnershipCounters.occurrences cell (ids.flatMap fun task => (tasks task).roots) =
      (ids.map fun task => OwnershipCounters.occurrences cell (tasks task).roots).sum := by
  induction ids with
  | nil => rfl
  | cons head rest ih => simp only [List.flatMap_cons, CounterRelease.occurrences_append,
      List.map_cons, List.sum_cons, ih]

theorem initialization_counts_admitted_views_once {size : Nat} (cfg : Config) (cells : CellOwners.Cells)
    (tasks : Fin size → Task) (selected : Fin size) :
    (∀ cell, TextArena.count cfg.keys (bootstrap cfg cells tasks selected).arena cell = holderCount (bootstrap cfg cells tasks selected) cell) ∧
      OwnershipCounters.get TargetLifetime.encoding (bootstrap cfg cells tasks selected).targetCounter () = objectOwners (bootstrap cfg cells tasks selected) := by
  constructor
  · intro cell
    change OwnershipCounters.get cfg.keys (OwnershipCounters.fromKeys cfg.keys _) cell = _
    rw [OwnershipCounters.initialized_table_is_exact, flattened_occurrences_equal_task_sum]
    rfl
  · simp only [OwnershipCounters.get, bootstrap, Views.get_put_here, Option.getD_some]
    rfl

theorem permuted_nat_sums_are_equal (first second : List Nat) (order : first.Perm second) : first.sum = second.sum := by
  induction order with
  | nil => rfl
  | cons head _ ih => simp only [List.sum_cons, ih]
  | swap first second rest => simp only [List.sum_cons]; omega
  | trans _ _ first second => exact first.trans second

theorem task_update_measure_balance {size : Nat} (state : State size) (task : Fin size)
    (value : Task) (measure : Task → Nat) :
    total (fun peer => measure ((setTask state task value).tasks peer)) + measure (state.tasks task) =
      total (fun peer => measure (state.tasks peer)) + measure value := by
  have order := CellPool.erased_member_permutation (List.finRange size) task (List.mem_finRange task)
  have afterOrder := permuted_nat_sums_are_equal _ _ (order.map (fun peer => measure ((setTask state task value).tasks peer)))
  have beforeOrder := permuted_nat_sums_are_equal _ _ (order.map (fun peer => measure (state.tasks peer)))
  have peers : ((List.finRange size).erase task).map (fun peer => measure ((setTask state task value).tasks peer)) =
      ((List.finRange size).erase task).map (fun peer => measure (state.tasks peer)) := by
    apply List.map_congr_left
    intro peer member
    have different := (CellPool.member_peer_ids task peer).mp member
    simp only [setTask, ite_eq_right different]
  unfold total
  rw [afterOrder, beforeOrder]
  simp only [List.map_cons, List.sum_cons, setTask, ↓reduceIte] at peers ⊢
  rw [peers]
  omega

theorem task_update_holder_balance {size : Nat} (state : State size) (task : Fin size)
    (value : Task) (cell : Nat) :
    holderCount (setTask state task value) cell + OwnershipCounters.occurrences cell (state.tasks task).roots =
      holderCount state cell + OwnershipCounters.occurrences cell value.roots :=
  task_update_measure_balance state task value (fun current => OwnershipCounters.occurrences cell current.roots)

theorem task_update_object_balance {size : Nat} (state : State size) (task : Fin size) (value : Task) :
    objectOwners (setTask state task value) + (state.tasks task).owners = objectOwners state + value.owners :=
  task_update_measure_balance state task value Task.owners

theorem local_owners_are_bounded_by_global_owners {size : Nat} (state : State size) (task : Fin size) :
    (state.tasks task).owners ≤ objectOwners state := by
  have order := CellPool.erased_member_permutation (List.finRange size) task (List.mem_finRange task)
  have sum := permuted_nat_sums_are_equal _ _ (order.map (fun peer => (state.tasks peer).owners))
  unfold objectOwners total
  rw [sum]
  simp only [List.map_cons, List.sum_cons]
  omega

theorem admitted_values_are_real_strong_occurrences {size : Nat} (cfg : Config) (state : State size)
    (incoming : ∀ task value, value ∈ (state.tasks task).values → value = .strong cfg.target) (task : Fin size) :
    WeakSlots.count cfg.target (state.tasks task).values = (state.tasks task).values.length := by
  have all := incoming task
  generalize (state.tasks task).values = values at all ⊢
  induction values with
  | nil => rfl
  | cons value rest ih =>
      have same := all value List.mem_cons_self
      have tail := ih (fun value member => all value (List.mem_cons_of_mem _ member))
      simp only [WeakSlots.count, same, WeakSlots.owns, ↓reduceIte, List.length_cons, tail]
      omega

theorem tasks_determine_inventory {size : Nat} (first second : State size) (same : second.tasks = first.tasks) :
    objectOwners second = objectOwners first ∧ ∀ cell, holderCount second cell = holderCount first cell := by
  unfold objectOwners holderCount
  rw [same]
  exact ⟨rfl, fun _ => rfl⟩

theorem core_metadata_transport {size : Nat} (cfg : Config) (before after : State size)
    (valid : CoreValid cfg before) (tasks : after.tasks = before.tasks)
    (counter : after.targetCounter = before.targetCounter) (registry : after.registry = before.registry) : CoreValid cfg after := by
  have inventory := (tasks_determine_inventory before after tasks).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [counter, inventory]; exact valid.objects
  · intro task; rw [tasks]; exact valid.active task
  · intro task value member; rw [tasks] at member; exact valid.incoming task value member
  · rw [registry, inventory]; exact valid.live

theorem pending_cell_release_preserves_memory {size : Nat} (cfg : Config) (before after : State size) (cell : Nat)
    (arena : TextArena.Coherent cfg.keys before.arena)
    (pending : ∀ query, TextArena.count cfg.keys before.arena query = holderCount before query + if query = cell then 1 else 0)
    (completed : releaseCell cfg cell before = some after) : MemoryValid cfg after := by
  unfold releaseCell at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨result, executed, same⟩
  cases same
  have positive : 0 < TextArena.count cfg.keys before.arena cell := by
    rw [pending]; simp only [↓reduceIte]; omega
  rcases TextArena.release_is_total_and_preserves_coherence cfg.keys before.arena cell arena positive with
    ⟨correct, released, safe, delta⟩
  have equal := Option.some.inj (released.symm.trans executed)
  subst correct
  refine ⟨safe, ?_⟩
  intro query
  have counts := pending query
  have changed := delta query
  change TextArena.count cfg.keys result query = holderCount before query
  omega

theorem cell_release_keeps_core_metadata {size : Nat} (cfg : Config) (before after : State size) (cell : Nat)
    (completed : releaseCell cfg cell before = some after) :
    after.tasks = before.tasks ∧ after.targetCounter = before.targetCounter ∧ after.registry = before.registry ∧
      after.events = before.events ∧ after.selected = before.selected := by
  unfold releaseCell at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨_, _, same⟩
  cases same
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem core_after_task_update {size : Nat} (cfg : Config) (before after : State size)
    (task : Fin size) (value : Task) (valid : CoreValid cfg before)
    (tasks : after.tasks = (setTask before task value).tasks)
    (objects : OwnershipCounters.get TargetLifetime.encoding after.targetCounter () = objectOwners after)
    (active : value.shape.isSome = decide (0 < value.owners))
    (incoming : ∀ current, current ∈ value.values → current = .strong cfg.target)
    (live : after.registry cfg.target = decide (0 < objectOwners after)) : CoreValid cfg after := by
  refine ⟨objects, ?_, ?_, live⟩
  · intro peer
    rw [tasks]
    by_cases same : peer = task
    · subst peer; simpa only [setTask, ↓reduceIte] using active
    · simp only [setTask, ite_eq_right same]
      exact valid.active peer
  · intro peer current member
    rw [tasks] at member
    by_cases same : peer = task
    · subst peer
      simp only [setTask, ↓reduceIte] at member
      exact incoming current member
    · simp only [setTask, ite_eq_right same] at member
      exact valid.incoming peer current member

theorem fresh_holder_balance {size : Nat} (cfg : Config) (state : State size) (shape : List Nat)
    (index previous : Nat) (selector : ArrayLocal.Selector) (text : String) (localize : Bool)
    (selected : (state.tasks state.selected).shape = some shape)
    (loaded : ArrayLocal.getAt shape index = some previous) (query : Nat) :
    holderCount (prepareFresh cfg state shape index previous selector text localize) query +
      (if localize then 0 else if query = previous then 1 else 0) =
      holderCount state query + if query = state.arena.cells.length then 1 else 0 := by
  have replaced := ArrayOwners.replacing_counts_exactly_the_displaced_occurrence
    shape index previous state.arena.cells.length query loaded
  let next : Task := { state.tasks state.selected with
    shape := some (ArrayLocal.replace shape index state.arena.cells.length)
    frames := if localize then { selector, previous } :: (state.tasks state.selected).frames else (state.tasks state.selected).frames }
  have balance := task_update_holder_balance state state.selected next query
  change holderCount (prepareFresh cfg state shape index previous selector text localize) query + _ = _ at balance
  simp only [Task.roots, next, selected, Option.getD_some, CounterRelease.occurrences_append] at balance
  cases localize <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons,
    OwnershipCounters.occurrences] at balance ⊢ <;> omega

theorem fresh_stage_core_valid {size : Nat} (cfg : Config) (state : State size) (shape : List Nat)
    (index previous : Nat) (selector : ArrayLocal.Selector) (text : String) (localize : Bool)
    (valid : CoreValid cfg state) (selected : (state.tasks state.selected).shape = some shape) :
    CoreValid cfg (prepareFresh cfg state shape index previous selector text localize) := by
  let next : Task := { state.tasks state.selected with
    shape := some (ArrayLocal.replace shape index state.arena.cells.length)
    frames := if localize then { selector, previous } :: (state.tasks state.selected).frames else (state.tasks state.selected).frames }
  let after := prepareFresh cfg state shape index previous selector text localize
  have beforePositive : 0 < (state.tasks state.selected).owners :=
    of_decide_eq_true ((valid.active state.selected).symm.trans (by rw [selected]; rfl))
  have globalPositive : 0 < objectOwners state := by
    have bound := local_owners_are_bounded_by_global_owners state state.selected
    omega
  have change := task_update_object_balance state state.selected next
  change objectOwners after + (state.tasks state.selected).owners = objectOwners state + next.owners at change
  have ownerDelta : next.owners = (state.tasks state.selected).owners + if localize then 1 else 0 := by
    cases localize <;> simp only [next, Task.owners, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have newGlobal : objectOwners after = objectOwners state + if localize then 1 else 0 := by omega
  have positive : 0 < objectOwners after := by rw [newGlobal]; omega
  have localPositive : 0 < next.owners := by rw [ownerDelta]; omega
  apply core_after_task_update cfg state after state.selected next valid rfl _ _ _ _
  · change OwnershipCounters.get TargetLifetime.encoding
      (if localize then OwnershipCounters.acquire TargetLifetime.encoding state.targetCounter () else state.targetCounter) () = objectOwners after
    rw [newGlobal]
    cases localize <;> simp only [Bool.false_eq_true, ↓reduceIte,
      OwnershipCounters.acquiring_updates_exactly_one_count, valid.objects, Nat.add_zero]
  · change true = decide (0 < next.owners)
    exact (decide_eq_true localPositive).symm
  · intro current member
    exact valid.incoming state.selected current member
  · change state.registry cfg.target = decide (0 < objectOwners after)
    exact (valid.live.trans (decide_eq_true globalPositive)).trans (decide_eq_true positive).symm

theorem fresh_binding_preserves_validity {size : Nat} (cfg : Config) (state after : State size)
    (selector : ArrayLocal.Selector) (text : String) (localize : Bool) (valid : Valid cfg state)
    (completed : freshBinding cfg selector text localize state = some after) : Valid cfg after := by
  unfold freshBinding at completed
  simp only [Bind.bind, Option.bind] at completed
  cases selected : (state.tasks state.selected).shape with
  | none => simp only [selected] at completed; cases completed
  | some shape =>
      cases resolved : ArrayLocal.resolveIndex selector shape.length with
      | none => simp only [selected, resolved] at completed; cases completed
      | some index =>
          cases loaded : ArrayLocal.getAt shape index with
          | none => simp only [selected, resolved, loaded] at completed; cases completed
          | some previous =>
              simp only [selected, resolved, loaded] at completed
              let staged := prepareFresh cfg state shape index previous selector text localize
              have core := fresh_stage_core_valid cfg state shape index previous selector text localize valid.toCoreValid selected
              have arena := TextArena.fresh_preserves_coherence cfg.keys state.arena text valid.arena
              have balance := fresh_holder_balance cfg state shape index previous selector text localize selected loaded
              cases localize with
              | true =>
                  simp only [↓reduceIte, Option.some.injEq] at completed
                  subst after
                  refine ⟨⟨arena, ?_⟩, core⟩
                  intro query
                  rw [show TextArena.count cfg.keys (prepareFresh cfg state shape index previous selector text true).arena query =
                      TextArena.count cfg.keys state.arena query + if query = state.arena.cells.length then 1 else 0 from
                    TextArena.count_after_fresh cfg.keys state.arena text query, valid.cells]
                  have delta := balance query
                  simp only [↓reduceIte, Nat.add_zero] at delta
                  exact delta.symm
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at completed
                  have pending : ∀ query, TextArena.count cfg.keys (prepareFresh cfg state shape index previous selector text false).arena query =
                      holderCount (prepareFresh cfg state shape index previous selector text false) query + if query = previous then 1 else 0 := by
                    intro query
                    rw [show TextArena.count cfg.keys (prepareFresh cfg state shape index previous selector text false).arena query =
                        TextArena.count cfg.keys state.arena query + if query = state.arena.cells.length then 1 else 0 from
                      TextArena.count_after_fresh cfg.keys state.arena text query, valid.cells]
                    have delta := balance query
                    simp only [Bool.false_eq_true, ↓reduceIte] at delta
                    exact delta.symm
                  have memory := pending_cell_release_preserves_memory cfg _ after previous arena pending completed
                  have metadata := cell_release_keeps_core_metadata cfg _ after previous completed
                  exact ⟨memory, core_metadata_transport cfg _ after core metadata.1 metadata.2.1 metadata.2.2.1⟩

theorem retire_view_preserves_memory {size : Nat} (cfg : Config) (state : State size)
    (shape : List Nat) (selected : (state.tasks state.selected).shape = some shape)
    (valid : MemoryValid cfg state) :
    ∃ after, retireView cfg state = some after ∧ MemoryValid cfg after ∧
      after.tasks = (setTask state state.selected { state.tasks state.selected with shape := none }).tasks ∧
      after.targetCounter = state.targetCounter ∧ after.registry = state.registry ∧
      after.events = state.events ∧ after.selected = state.selected := by
  let staged := setTask state state.selected { state.tasks state.selected with shape := none }
  have counts : ∀ query, TextArena.count cfg.keys state.arena query =
      holderCount staged query + OwnershipCounters.occurrences query shape := by
    intro query
    have balance := task_update_holder_balance state state.selected { state.tasks state.selected with shape := none } query
    rw [valid.cells]
    simp only [Task.roots, selected, Option.getD_some, Option.getD_none, List.nil_append,
      CounterRelease.occurrences_append] at balance
    change holderCount staged query + _ = _ at balance
    change holderCount state query = holderCount staged query + OwnershipCounters.occurrences query shape
    omega
  rcases TextArena.batch_detachment_consumes_occurrences cfg.keys shape state.arena (holderCount staged) valid.arena counts with
    ⟨arena, completed, safe, exactCounts⟩
  refine ⟨{ staged with arena }, ?_, ⟨safe, exactCounts⟩, rfl, rfl, rfl, rfl, rfl⟩
  simp only [retireView, selected, completed, Option.map_some]
  rfl

theorem retiring_a_view_keeps_every_remaining_cell_payload {size : Nat} (cfg : Config) (state after : State size)
    (shape : List Nat) (selected : (state.tasks state.selected).shape = some shape)
    (memory : MemoryValid cfg state) (completed : retireView cfg state = some after)
    (cell : Nat) (remaining : 0 < holderCount after cell) :
    CellOwners.lookup after.arena.cells cell = CellOwners.lookup state.arena.cells cell := by
  unfold retireView at completed
  simp only [selected, Option.map_eq_some_iff] at completed
  rcases completed with ⟨arena, executed, same⟩
  cases same
  let staged := setTask state state.selected { state.tasks state.selected with shape := none }
  have counts : ∀ query, TextArena.count cfg.keys state.arena query = holderCount staged query + OwnershipCounters.occurrences query shape := by
    intro query
    rw [memory.cells]
    have balance := task_update_holder_balance state state.selected { state.tasks state.selected with shape := none } query
    change holderCount staged query + _ = _ at balance
    simp only [Task.roots, selected, Option.getD_some, Option.getD_none, List.nil_append,
      CounterRelease.occurrences_append] at balance
    omega
  exact TextArena.batch_keeps_all_remaining_payloads cfg.keys shape state.arena arena
    (holderCount staged) memory.arena counts executed cell remaining

theorem final_release_observes_selected_view_before_detachment {size : Nat} (cfg : Config) (state after : State size)
    (one : OwnershipCounters.get TargetLifetime.encoding state.targetCounter () = 1)
    (empty : (state.tasks state.selected).empty = true) (text : String)
    (read : readAt state state.selected cfg.observedIndex = some text)
    (completed : releaseTarget cfg state = some after) :
    after.events = state.events ++ [.destroy cfg.target (.text text)] ∧ after.registry cfg.target = false := by
  unfold releaseTarget at completed
  simp only [OwnershipCounters.release, one, Option.bind_some, ↓reduceIte, empty] at completed
  unfold retireView at completed
  cases shapeEq : (state.tasks state.selected).shape with
  | none => simp only [markDeath, shapeEq] at completed; cases completed
  | some shape =>
      simp only [markDeath, shapeEq, Option.map_eq_some_iff] at completed
      rcases completed with ⟨_, _, same⟩
      cases same
      refine ⟨?_, ?_⟩
      · change state.events ++ [.destroy cfg.target
          (match readAt state state.selected cfg.observedIndex with | some text => .text text | none => .undef)] = _
        rw [read]
      · simp only [setTask, WeakSlots.retire, ↓reduceIte]

theorem retirement_restores_boundary {size : Nat} (cfg : Config) (state after : State size) (shape : List Nat)
    (selected : (state.tasks state.selected).shape = some shape) (memory : MemoryValid cfg state)
    (zero : (state.tasks state.selected).owners = 0)
    (objects : OwnershipCounters.get TargetLifetime.encoding state.targetCounter () = objectOwners state)
    (peers : ∀ peer, peer ≠ state.selected → (state.tasks peer).shape.isSome = decide (0 < (state.tasks peer).owners))
    (incoming : ∀ task value, value ∈ (state.tasks task).values → value = .strong cfg.target)
    (live : state.registry cfg.target = decide (0 < objectOwners state))
    (completed : retireView cfg state = some after) : Valid cfg after := by
  rcases retire_view_preserves_memory cfg state shape selected memory with
    ⟨correct, executed, safe, tasks, counter, registry, _, _⟩
  have equal := Option.some.inj (executed.symm.trans completed)
  subst correct
  let staged := setTask state state.selected { state.tasks state.selected with shape := none }
  have objectSame : objectOwners after = objectOwners state := by
    have inventory := (tasks_determine_inventory staged after tasks).1
    have balance := task_update_object_balance state state.selected { state.tasks state.selected with shape := none }
    change objectOwners staged + (state.tasks state.selected).owners =
      objectOwners state + (state.tasks state.selected).owners at balance
    omega
  refine ⟨safe, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [counter, objectSame]; exact objects
  · intro peer
    rw [tasks]
    by_cases same : peer = state.selected
    · subst peer
      simp only [setTask, ↓reduceIte, Option.isSome_none]
      change false = decide (0 < (state.tasks state.selected).owners)
      rw [zero]; rfl
    · simp only [setTask, ite_eq_right same]
      exact peers peer same
  · intro peer value member
    rw [tasks] at member
    by_cases same : peer = state.selected
    · subst peer
      simp only [setTask, ↓reduceIte] at member
      exact incoming _ value member
    · simp only [setTask, ite_eq_right same] at member
      exact incoming peer value member
  · rw [registry, objectSame]; exact live

theorem pending_target_release_restores_boundary {size : Nat} (cfg : Config) (state after : State size)
    (shape : List Nat) (selected : (state.tasks state.selected).shape = some shape)
    (memory : MemoryValid cfg state)
    (pending : OwnershipCounters.get TargetLifetime.encoding state.targetCounter () = objectOwners state + 1)
    (peers : ∀ peer, peer ≠ state.selected → (state.tasks peer).shape.isSome = decide (0 < (state.tasks peer).owners))
    (incoming : ∀ task value, value ∈ (state.tasks task).values → value = .strong cfg.target)
    (live : state.registry cfg.target = true)
    (completed : releaseTarget cfg state = some after) : Valid cfg after := by
  unfold releaseTarget at completed
  cases released : OwnershipCounters.release TargetLifetime.encoding state.targetCounter () with
  | none => simp only [released, Option.bind_none] at completed; cases completed
  | some result =>
      rcases result with ⟨counter, last⟩
      have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
        TargetLifetime.encoding state.targetCounter counter () last released
      have count := delta.2.1 ()
      simp only [↓reduceIte] at count
      have countEq : OwnershipCounters.get TargetLifetime.encoding counter () = objectOwners state := by omega
      simp only [released, Option.bind_some] at completed
      cases last with
      | true =>
          have one := delta.2.2.mp rfl
          have zero : objectOwners state = 0 := by omega
          have localZero : (state.tasks state.selected).owners = 0 := by
            have bound := local_owners_are_bounded_by_global_owners state state.selected
            omega
          have empty := (Task.empty_iff_no_owners _).mpr localZero
          simp only [↓reduceIte, empty] at completed
          apply retirement_restores_boundary cfg (markDeath cfg { state with targetCounter := counter }) after shape selected ⟨memory.arena, memory.cells⟩ localZero countEq peers incoming _ completed
          change (WeakSlots.retire state.registry cfg.target) cfg.target = decide (0 < objectOwners state)
          simp only [WeakSlots.retire, ↓reduceIte, zero, Nat.lt_irrefl, decide_false]
      | false =>
          have notOne : OwnershipCounters.get TargetLifetime.encoding state.targetCounter () ≠ 1 := by
            intro one
            have impossible := delta.2.2.mpr one
            cases impossible
          have positive : 0 < objectOwners state := by omega
          simp only [Bool.false_eq_true, ↓reduceIte] at completed
          split at completed
          · rename_i empty
            have localZero := (Task.empty_iff_no_owners _).mp empty
            exact retirement_restores_boundary cfg { state with targetCounter := counter } after shape selected ⟨memory.arena, memory.cells⟩ localZero countEq peers incoming
              (live.trans (decide_eq_true positive).symm) completed
          · rename_i nonempty
            have nonzero : (state.tasks state.selected).owners ≠ 0 :=
              fun zero => nonempty ((Task.empty_iff_no_owners _).mpr zero)
            simp only [Option.some.injEq] at completed
            subst after
            refine ⟨⟨memory.arena, memory.cells⟩, ⟨countEq, ?_, incoming, live.trans (decide_eq_true positive).symm⟩⟩
            intro peer
            by_cases same : peer = state.selected
            · subst peer
              rw [selected]
              change true = decide (0 < (state.tasks state.selected).owners)
              exact (decide_eq_true (by omega)).symm
            · exact peers peer same

theorem values_update_keeps_child_inventory {size : Nat} (state : State size) (task : Fin size)
    (values : List WeakSlots.Value) (cell : Nat) :
    holderCount (setTask state task { state.tasks task with values }) cell = holderCount state cell := by
  have balance := task_update_holder_balance state task { state.tasks task with values } cell
  change holderCount (setTask state task { state.tasks task with values }) cell +
      OwnershipCounters.occurrences cell (state.tasks task).roots =
    holderCount state cell + OwnershipCounters.occurrences cell (state.tasks task).roots at balance
  omega

theorem updated_incoming_values {size : Nat} (cfg : Config) (state : State size) (task : Fin size) (value : Task)
    (before : ∀ peer current, current ∈ (state.tasks peer).values → current = .strong cfg.target)
    (current : ∀ item, item ∈ value.values → item = .strong cfg.target) :
    ∀ peer item, item ∈ ((setTask state task value).tasks peer).values → item = .strong cfg.target := by
  intro peer item member
  by_cases same : peer = task
  · subst peer
    simp only [setTask, ↓reduceIte] at member
    exact current item member
  · simp only [setTask, ite_eq_right same] at member
    exact before peer item member

theorem nonowning_task_update_keeps_core {size : Nat} (cfg : Config) (state : State size)
    (task : Fin size) (value : Task) (valid : CoreValid cfg state)
    (values : value.values = (state.tasks task).values) (frames : value.frames = (state.tasks task).frames)
    (shape : value.shape = (state.tasks task).shape) : CoreValid cfg (setTask state task value) := by
  have localSame : value.owners = (state.tasks task).owners := by simp only [Task.owners, values, frames]
  have balance := task_update_object_balance state task value
  have globalSame : objectOwners (setTask state task value) = objectOwners state := by omega
  apply core_after_task_update cfg state _ task value valid rfl _ _ _ _
  · change OwnershipCounters.get TargetLifetime.encoding state.targetCounter () = _
    rw [globalSame]; exact valid.objects
  · rw [shape, localSame]; exact valid.active task
  · intro item member; rw [values] at member; exact valid.incoming task item member
  · change state.registry cfg.target = _
    rw [globalSame]; exact valid.live

theorem dropping_value_preserves_validity {size : Nat} (cfg : Config) (state after : State size)
    (valid : Valid cfg state) (completed : dropValue cfg state = some after) : Valid cfg after := by
  unfold dropValue at completed
  split at completed
  · rename_i value rest shape valuesEq shapeEq
    split at completed
    · let staged := setTask state state.selected { state.tasks state.selected with values := rest }
      have memory : MemoryValid cfg staged := by
        refine ⟨valid.arena, ?_⟩
        intro cell
        rw [values_update_keeps_child_inventory]
        exact valid.cells cell
      have balance := task_update_object_balance state state.selected { state.tasks state.selected with values := rest }
      have pending : OwnershipCounters.get TargetLifetime.encoding staged.targetCounter () = objectOwners staged + 1 := by
        change OwnershipCounters.get TargetLifetime.encoding state.targetCounter () = _
        rw [valid.objects]
        change objectOwners staged + (state.tasks state.selected).owners =
          objectOwners state + ({ state.tasks state.selected with values := rest } : Task).owners at balance
        simp only [Task.owners, valuesEq, List.length_cons] at balance
        omega
      have peers : ∀ peer, peer ≠ staged.selected → (staged.tasks peer).shape.isSome = decide (0 < (staged.tasks peer).owners) := by
        intro peer different
        change peer ≠ state.selected at different
        simp only [staged, setTask, ite_eq_right different]
        exact valid.active peer
      have incoming := updated_incoming_values cfg state state.selected { state.tasks state.selected with values := rest } valid.incoming
        (fun item member => valid.incoming state.selected item (by rw [valuesEq]; exact List.mem_cons_of_mem _ member))
      have positive : 0 < objectOwners state := by
        have bound := local_owners_are_bounded_by_global_owners state state.selected
        simp only [Task.owners, valuesEq, List.length_cons] at bound
        omega
      apply pending_target_release_restores_boundary cfg staged after shape _ memory pending peers incoming
        (valid.live.trans (decide_eq_true positive)) completed
      simp only [staged, setTask, ↓reduceIte, shapeEq]
    · cases completed
  · cases completed

theorem copying_value_preserves_validity {size : Nat} (cfg : Config) (state after : State size) (slot : Nat)
    (valid : Valid cfg state) (completed : copyValue cfg slot state = some after) : Valid cfg after := by
  unfold copyValue at completed
  cases copied : ArrayLocal.getAt (state.tasks state.selected).values slot with
  | none => simp only [copied, Option.bind_none] at completed; cases completed
  | some value =>
      simp only [copied, Option.bind_some] at completed
      split at completed
      · rename_i accepted
        cases shapeEq : (state.tasks state.selected).shape with
        | none => simp only [shapeEq] at completed; cases completed
        | some shape =>
            simp only [shapeEq, Option.some.injEq] at completed
            subst after
            rw [← shapeEq]
            let next : Task := { state.tasks state.selected with values := value :: (state.tasks state.selected).values }
            let result : State size := { setTask state state.selected next with
              targetCounter := OwnershipCounters.acquire TargetLifetime.encoding state.targetCounter () }
            have balance := task_update_object_balance state state.selected next
            change objectOwners result + (state.tasks state.selected).owners = objectOwners state + next.owners at balance
            have delta : objectOwners result = objectOwners state + 1 := by
              simp only [next, Task.owners, List.length_cons] at balance
              omega
            refine ⟨⟨valid.arena, ?_⟩, ?_⟩
            · intro cell
              change TextArena.count cfg.keys state.arena cell = holderCount (setTask state state.selected next) cell
              rw [values_update_keeps_child_inventory]
              exact valid.cells cell
            · apply core_after_task_update cfg state result state.selected next valid.toCoreValid rfl _ _ _ _
              · change OwnershipCounters.get TargetLifetime.encoding
                  (OwnershipCounters.acquire TargetLifetime.encoding state.targetCounter ()) () = _
                rw [OwnershipCounters.acquiring_updates_exactly_one_count, valid.objects, delta]
                simp only [↓reduceIte]
              · change (state.tasks state.selected).shape.isSome = decide (0 < next.owners)
                rw [shapeEq]
                have positive : 0 < next.owners := by simp only [next, Task.owners, List.length_cons]; omega
                exact (decide_eq_true positive).symm
              · intro item member
                simp only [next, List.mem_cons] at member
                cases member with
                | inl same => exact same.trans accepted.1
                | inr member => exact valid.incoming state.selected item member
              · change state.registry cfg.target = decide (0 < objectOwners result)
                have positive : 0 < objectOwners result := by rw [delta]; omega
                exact accepted.2.trans (decide_eq_true positive).symm
      · cases completed

theorem restoration_holder_balance {size : Nat} (state : State size) (shape : List Nat)
    (index outgoing : Nat) (saved : ArrayLocal.Saved Nat) (rest : List (ArrayLocal.Saved Nat))
    (selected : (state.tasks state.selected).shape = some shape)
    (frames : (state.tasks state.selected).frames = saved :: rest)
    (loaded : ArrayLocal.getAt shape index = some outgoing) (query : Nat) :
    holderCount state query = holderCount (prepareRestore state shape index saved rest) query + if query = outgoing then 1 else 0 := by
  have replaced := ArrayOwners.replacing_counts_exactly_the_displaced_occurrence shape index outgoing saved.previous query loaded
  have balance := task_update_holder_balance state state.selected { state.tasks state.selected with
    shape := some (ArrayLocal.replace shape index saved.previous), frames := rest } query
  change holderCount (prepareRestore state shape index saved rest) query + _ = _ at balance
  simp only [Task.roots, selected, frames, Option.getD_some, List.map_cons,
    CounterRelease.occurrences_append, OwnershipCounters.occurrences] at balance
  omega

theorem leaving_preserves_validity {size : Nat} (cfg : Config) (state after : State size)
    (valid : Valid cfg state) (completed : leave cfg state = some after) : Valid cfg after := by
  unfold leave at completed
  cases frames : (state.tasks state.selected).frames with
  | nil => simp only [frames] at completed; cases completed
  | cons saved rest =>
      cases selected : (state.tasks state.selected).shape with
      | none => simp only [frames, selected, Bind.bind, Option.bind] at completed; cases completed
      | some shape =>
          cases resolved : ArrayLocal.resolveIndex saved.selector shape.length with
          | none => simp only [frames, selected, resolved, Bind.bind, Option.bind] at completed; cases completed
          | some index =>
              cases loaded : ArrayLocal.getAt shape index with
              | none => simp only [frames, selected, resolved, loaded, Bind.bind, Option.bind] at completed; cases completed
              | some outgoing =>
                  simp only [frames, selected, resolved, loaded, Bind.bind, Option.bind] at completed
                  let staged := prepareRestore state shape index saved rest
                  change (releaseCell cfg outgoing staged).bind (releaseTarget cfg) = some after at completed
                  cases released : releaseCell cfg outgoing staged with
                  | none => simp only [released, Option.bind_none] at completed; cases completed
                  | some current =>
                      simp only [released, Option.bind_some] at completed
                      have pendingCells : ∀ query, TextArena.count cfg.keys staged.arena query = holderCount staged query + if query = outgoing then 1 else 0 := by
                        intro query
                        change TextArena.count cfg.keys state.arena query = _
                        rw [valid.cells]
                        exact restoration_holder_balance state shape index outgoing saved rest selected frames loaded query
                      have memory := pending_cell_release_preserves_memory cfg staged current outgoing valid.arena pendingCells released
                      have metadata := cell_release_keeps_core_metadata cfg staged current outgoing released
                      have inventory := (tasks_determine_inventory staged current metadata.1).1
                      have pendingObject : OwnershipCounters.get TargetLifetime.encoding current.targetCounter () = objectOwners current + 1 := by
                        rw [metadata.2.1, inventory]
                        change OwnershipCounters.get TargetLifetime.encoding state.targetCounter () = _
                        rw [valid.objects]
                        have balance := task_update_object_balance state state.selected { state.tasks state.selected with
                          shape := some (ArrayLocal.replace shape index saved.previous), frames := rest }
                        change objectOwners staged + _ = _ at balance
                        simp only [Task.owners, frames, List.length_cons] at balance
                        omega
                      have peers : ∀ peer, peer ≠ current.selected → (current.tasks peer).shape.isSome = decide (0 < (current.tasks peer).owners) := by
                        intro peer different
                        rw [metadata.1]
                        rw [metadata.2.2.2.2] at different
                        change peer ≠ state.selected at different
                        simp only [staged, prepareRestore, setTask, ite_eq_right different]
                        exact valid.active peer
                      have incoming : ∀ task value, value ∈ (current.tasks task).values → value = .strong cfg.target := by
                        intro task value member
                        rw [metadata.1] at member
                        have all := updated_incoming_values cfg state state.selected { state.tasks state.selected with
                          shape := some (ArrayLocal.replace shape index saved.previous), frames := rest } valid.incoming
                          (fun value member => valid.incoming state.selected value member)
                        exact all task value member
                      have positive : 0 < objectOwners state := by
                        have bound := local_owners_are_bounded_by_global_owners state state.selected
                        simp only [Task.owners, frames, List.length_cons] at bound
                        omega
                      apply pending_target_release_restores_boundary cfg current after (ArrayLocal.replace shape index saved.previous) _ memory
                        pendingObject peers incoming _ completed
                      · rw [metadata.1, metadata.2.2.2.2]
                        simp only [staged, prepareRestore, setTask, ↓reduceIte]
                      · rw [metadata.2.2.1]
                        exact valid.live.trans (decide_eq_true positive)

theorem capturing_preserves_validity {size : Nat} (cfg : Config) (state after : State size) (selector : ArrayLocal.Selector)
    (valid : Valid cfg state) (completed : capture cfg selector state = some after) : Valid cfg after := by
  unfold capture at completed
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at completed
  rcases completed with ⟨cell, _, arena, executed, same⟩
  cases same
  have safe := TextArena.capture_preserves_coherence_and_adds_one_holder cfg.keys state.arena arena cell valid.arena executed
  let next : Task := { state.tasks state.selected with captured := cell :: (state.tasks state.selected).captured }
  let staged := setTask state state.selected next
  refine ⟨⟨safe.1, ?_⟩, ?_⟩
  · intro query
    rw [safe.2, valid.cells]
    have balance := task_update_holder_balance state state.selected next query
    change holderCount staged query + _ = _ at balance
    simp only [Task.roots, next, CounterRelease.occurrences_append, OwnershipCounters.occurrences] at balance
    change holderCount state query + (if query = cell then 1 else 0) = holderCount staged query
    omega
  · exact core_metadata_transport cfg staged { staged with arena } (nonowning_task_update_keeps_core cfg state state.selected next valid.toCoreValid rfl rfl rfl) rfl rfl rfl

theorem dropping_capture_preserves_validity {size : Nat} (cfg : Config) (state after : State size)
    (valid : Valid cfg state) (completed : dropCapture cfg state = some after) : Valid cfg after := by
  unfold dropCapture at completed
  cases captured : (state.tasks state.selected).captured with
  | nil => simp only [captured] at completed; cases completed
  | cons cell rest =>
      simp only [captured] at completed
      let staged := setTask state state.selected { state.tasks state.selected with captured := rest }
      have pending : ∀ query, TextArena.count cfg.keys staged.arena query = holderCount staged query + if query = cell then 1 else 0 := by
        intro query
        change TextArena.count cfg.keys state.arena query = _
        rw [valid.cells]
        have balance := task_update_holder_balance state state.selected { state.tasks state.selected with captured := rest } query
        change holderCount staged query + _ = _ at balance
        simp only [Task.roots, captured, CounterRelease.occurrences_append, OwnershipCounters.occurrences] at balance
        omega
      have memory := pending_cell_release_preserves_memory cfg staged after cell valid.arena pending completed
      have metadata := cell_release_keeps_core_metadata cfg staged after cell completed
      exact ⟨memory, core_metadata_transport cfg staged after
        (nonowning_task_update_keeps_core cfg state state.selected _ valid.toCoreValid rfl rfl rfl)
        metadata.1 metadata.2.1 metadata.2.2.1⟩

theorem writing_preserves_validity {size : Nat} (cfg : Config) (state after : State size)
    (selector : ArrayLocal.Selector) (text : String) (valid : Valid cfg state)
    (completed : write selector text state = some after) : Valid cfg after := by
  unfold write at completed
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at completed
  rcases completed with ⟨cell, _, arena, executed, same⟩
  cases same
  have safe := TextArena.write_preserves_coherence_and_counts cfg.keys state.arena arena cell text valid.arena executed
  refine ⟨⟨safe.1, ?_⟩, core_metadata_transport cfg state { state with arena } valid.toCoreValid rfl rfl rfl⟩
  intro query
  rw [safe.2]
  exact valid.cells query

theorem selecting_only_changes_the_selector {size : Nat} (state : State size) (task : Fin size) :
    (select task state).arena = state.arena ∧ (select task state).tasks = state.tasks ∧
    (select task state).registry = state.registry ∧ (select task state).targetCounter = state.targetCounter ∧
    (select task state).observer = state.observer ∧
    (select task state).events = state.events ∧ (select task state).selected = task := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem every_successful_step_preserves_shared_ownership {size : Nat} (cfg : Config) (action : Action size)
    (state after : State size) (valid : Valid cfg state) (completed : step cfg action state = some after) : Valid cfg after := by
  cases action with
  | select task =>
      cases completed
      exact ⟨⟨valid.arena, valid.cells⟩, ⟨valid.objects, valid.active, valid.incoming, valid.live⟩⟩
  | copyValue slot => exact copying_value_preserves_validity cfg state after slot valid completed
  | dropValue => exact dropping_value_preserves_validity cfg state after valid completed
  | enter selector text => exact fresh_binding_preserves_validity cfg state after selector text true valid completed
  | rebind selector text => exact fresh_binding_preserves_validity cfg state after selector text false valid completed
  | leave => exact leaving_preserves_validity cfg state after valid completed
  | capture selector => exact capturing_preserves_validity cfg state after selector valid completed
  | dropCapture => exact dropping_capture_preserves_validity cfg state after valid completed
  | write selector text => exact writing_preserves_validity cfg state after selector text valid completed

theorem finite_schedules_preserve_views_cells_and_liveness {size : Nat} (cfg : Config) (actions : List (Action size))
    (state after : State size) (valid : Valid cfg state) (completed : run cfg actions state = some after) : Valid cfg after := by
  induction actions generalizing state with
  | nil => cases completed; exact valid
  | cons action rest ih =>
      unfold run at completed
      cases executed : step cfg action state with
      | none => simp only [executed, Option.bind_none] at completed; cases completed
      | some next =>
          simp only [executed, Option.bind_some] at completed
          exact ih next (every_successful_step_preserves_shared_ownership cfg action state next valid executed) completed

end PerlLocal.ViewLifetime
