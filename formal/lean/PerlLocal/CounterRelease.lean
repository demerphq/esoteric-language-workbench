import PerlLocal.CellPool
import PerlLocal.OwnershipCounters

/-! Counter-driven scalar-alias/value release. Global folds are specification
measures and bootstrap work; release decisions use only maintained radix counts.
This slice covers capture drop and independent copied-value drop, not general
write/entry/spawn or native atomic synchronization. -/
namespace PerlLocal.CounterRelease

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal
open WeakSlots (Handle Value Observed Event)
open CellPool (Pool Task)
open CellOwners (Loc lookup cellCount)

structure Layout where
  holders : OwnershipCounters.Encoding Loc
  objects : OwnershipCounters.Encoding Handle

structure State (size : Nat) where
  pool : Pool size
  holders : OwnershipCounters.Table
  objects : OwnershipCounters.Table

def holderKeys {size : Nat} (pool : Pool size) : List Loc :=
  (List.finRange size).flatMap fun task => (pool.tasks task).holders

def holderCount {size : Nat} (pool : Pool size) (location : Loc) : Nat := OwnershipCounters.occurrences location (holderKeys pool)

def valueObject : Value → Option Handle
  | .strong handle => some handle
  | _ => none

def objectKeys {size : Nat} (pool : Pool size) : List Handle :=
  pool.cells.filterMap (fun entry => entry.bind valueObject) ++
    ((List.finRange size).flatMap fun task => (pool.tasks task).external).filterMap valueObject

def Counted {size : Nat} (layout : Layout) (state : State size) : Prop :=
  (∀ location, OwnershipCounters.get layout.holders state.holders location = holderCount state.pool location) ∧
  (∀ handle, OwnershipCounters.get layout.objects state.objects handle = CellPool.strongCount state.pool handle)

def bootstrap {size : Nat} (layout : Layout) (pool : Pool size) : State size := {
  pool, holders := OwnershipCounters.fromKeys layout.holders (holderKeys pool),
  objects := OwnershipCounters.fromKeys layout.objects (objectKeys pool) }

theorem occurrences_append [DecidableEq Key] (key : Key) (first last : List Key) :
    OwnershipCounters.occurrences key (first ++ last) = OwnershipCounters.occurrences key first + OwnershipCounters.occurrences key last := by
  induction first with
  | nil => simp only [List.nil_append, OwnershipCounters.occurrences, Nat.zero_add]
  | cons value rest ih => simp only [List.cons_append, OwnershipCounters.occurrences, ih, Nat.add_assoc]

theorem value_object_keys_count_strong_values (values : List Value) (handle : Handle) :
    OwnershipCounters.occurrences handle (values.filterMap valueObject) = WeakSlots.count handle values := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      cases value with
      | undef => simpa only [List.filterMap_cons, Option.bind_some, valueObject, WeakSlots.count, cellCount, WeakSlots.owns, Nat.zero_add] using ih
      | text value => simpa only [List.filterMap_cons, Option.bind_some, valueObject, WeakSlots.count, cellCount, WeakSlots.owns, Nat.zero_add] using ih
      | weak value => simpa only [List.filterMap_cons, Option.bind_some, valueObject, WeakSlots.count, cellCount, WeakSlots.owns, Nat.zero_add] using ih
      | strong value =>
          by_cases same : handle = value
          · subst value; simp only [List.filterMap_cons, valueObject, OwnershipCounters.occurrences, WeakSlots.count, WeakSlots.owns, ↓reduceIte, ih]
          · have different : value ≠ handle := Ne.symm same
            simp only [List.filterMap_cons, valueObject, OwnershipCounters.occurrences, WeakSlots.count, WeakSlots.owns,
              ite_eq_right same, ite_eq_right different, Nat.zero_add, ih]

theorem occupied_cell_keys_count_contents_once (cells : CellOwners.Cells) (handle : Handle) :
    OwnershipCounters.occurrences handle (cells.filterMap (fun entry => entry.bind valueObject)) = cellCount handle cells := by
  induction cells with
  | nil => rfl
  | cons entry rest ih =>
      cases entry with
      | none => exact ih
      | some value =>
          cases value with
          | undef => simpa only [List.filterMap_cons, Option.bind_some, valueObject, WeakSlots.count, cellCount, WeakSlots.owns, Nat.zero_add] using ih
          | text value => simpa only [List.filterMap_cons, Option.bind_some, valueObject, WeakSlots.count, cellCount, WeakSlots.owns, Nat.zero_add] using ih
          | weak value => simpa only [List.filterMap_cons, Option.bind_some, valueObject, WeakSlots.count, cellCount, WeakSlots.owns, Nat.zero_add] using ih
          | strong value =>
              by_cases same : handle = value
              · subst value; simp only [List.filterMap_cons, Option.bind_some, valueObject, OwnershipCounters.occurrences,
                  cellCount, WeakSlots.owns, ↓reduceIte, ih]
              · have different : value ≠ handle := Ne.symm same
                simp only [List.filterMap_cons, Option.bind_some, valueObject, OwnershipCounters.occurrences, cellCount,
                  WeakSlots.owns, ite_eq_right same, ite_eq_right different, Nat.zero_add, ih]

theorem object_keys_agree_with_global_owner_count {size : Nat} (pool : Pool size) (handle : Handle) :
    OwnershipCounters.occurrences handle (objectKeys pool) = CellPool.strongCount pool handle := by
  simp only [objectKeys, occurrences_append, occupied_cell_keys_count_contents_once,
    value_object_keys_count_strong_values, CellPool.strongCount]

theorem bootstrap_counts_all_owners_once {size : Nat} (layout : Layout) (pool : Pool size) : Counted layout (bootstrap layout pool) := by
  constructor
  · intro location; exact OwnershipCounters.initialized_table_is_exact _ _ _
  · intro handle
    rw [show OwnershipCounters.get layout.objects (bootstrap layout pool).objects handle = OwnershipCounters.occurrences handle (objectKeys pool) from
      OwnershipCounters.initialized_table_is_exact _ _ _]
    exact object_keys_agree_with_global_owner_count pool handle

/-- Private payload reconstruction has no peer folds. -/
def localContext {size : Nat} (pool : Pool size) (task : Fin size) : CellOwners.State where
  cells := pool.cells
  slot := (pool.tasks task).slot
  saved := (pool.tasks task).saved
  captured := (pool.tasks task).captured
  external := (pool.tasks task).external
  registry := pool.registry
  events := pool.events

def observeCurrent {size : Nat} (pool : Pool size) (task : Fin size) : Observed :=
  WeakSlots.observe pool.registry ((lookup pool.cells (pool.tasks task).slot).getD .undef)

def destroy {size : Nat} (task : Fin size) (handle : Handle) (pool : Pool size) : Pool size :=
  { pool with registry := WeakSlots.retire pool.registry handle, events := pool.events ++ [.destroy handle (observeCurrent pool task)] }

/-- Called only after detaching one actual strong value occurrence. It consumes
one object count; the last flag determines destruction without a global fold. -/
def releaseValue {size : Nat} (layout : Layout) (task : Fin size) (old : Value) (state : State size) : Option (State size) :=
  match old with
  | .strong handle => do
      let (objects, last) ← OwnershipCounters.release layout.objects state.objects handle
      return { state with objects, pool := if last then destroy task handle state.pool else state.pool }
  | _ => some state

/-- Called after removing one actual cell holder. A last holder tombstones the
cell, then detaches exactly its one content-value owner. -/
def releaseCell {size : Nat} (layout : Layout) (task : Fin size) (location : Loc) (state : State size) : Option (State size) := do
  let (holders, last) ← OwnershipCounters.release layout.holders state.holders location
  let state := { state with holders }
  if last then
    let old ← lookup state.pool.cells location
    releaseValue layout task old { state with pool := { state.pool with cells := state.pool.cells.set location none } }
  else return state

inductive Action where
  | dropCapture
  | dropValue

def step {size : Nat} (layout : Layout) (task : Fin size) (action : Action) (state : State size) : Option (State size) :=
  match action with
  | .dropCapture => match (state.pool.tasks task).captured with
      | [] => none
      | location :: rest =>
          let current := localContext state.pool task
          let pool := CellPool.commit task { current with captured := rest } state.pool
          releaseCell layout task location { state with pool }
  | .dropValue => match (state.pool.tasks task).external with
      | [] => none
      | old :: rest =>
          let current := localContext state.pool task
          let pool := CellPool.commit task { current with external := rest } state.pool
          releaseValue layout task old { state with pool }

/-- Proof-only scanning specification for final value release. -/
def scanReleaseValue {size : Nat} (task : Fin size) (old : Value) (pool : Pool size) : Pool size := match old with
  | .strong handle => if CellPool.strongCount pool handle = 0 then destroy task handle pool else pool
  | _ => pool

def PendingValue {size : Nat} (layout : Layout) (state : State size) (old : Value) : Prop :=
  (∀ location, OwnershipCounters.get layout.holders state.holders location = holderCount state.pool location) ∧
  (∀ handle, OwnershipCounters.get layout.objects state.objects handle = CellPool.strongCount state.pool handle + WeakSlots.owns handle old)

theorem strong_ownership_is_a_single_occurrence (handle target : Handle) :
    WeakSlots.owns handle (.strong target) = if handle = target then 1 else 0 := by
  by_cases same : handle = target
  · subst target; simp only [WeakSlots.owns, ↓reduceIte]
  · simp only [WeakSlots.owns, ite_eq_right same, ite_eq_right (Ne.symm same)]

theorem pending_nonobject_value_is_counted {size : Nat} (layout : Layout) (state : State size) (old : Value)
    (pending : PendingValue layout state old) (noOwner : ∀ handle, WeakSlots.owns handle old = 0) : Counted layout state := by
  exact ⟨pending.1, fun handle => by simpa only [noOwner handle, Nat.add_zero] using pending.2 handle⟩

/-- This obligation is created by detaching a real source occurrence below;
it is not the precondition of the public release action. -/
theorem counter_value_release_refines_scan {size : Nat} (layout : Layout) (task : Fin size)
    (old : Value) (state : State size) (pending : PendingValue layout state old) :
    ∃ result, releaseValue layout task old state = some result ∧ Counted layout result ∧
      result.pool = scanReleaseValue task old state.pool := by
  cases old with
  | undef => exact ⟨state, rfl, pending_nonobject_value_is_counted layout state .undef pending (fun _ => rfl), rfl⟩
  | text value => exact ⟨state, rfl, pending_nonobject_value_is_counted layout state (.text value) pending (fun _ => rfl), rfl⟩
  | weak handle => exact ⟨state, rfl, pending_nonobject_value_is_counted layout state (.weak handle) pending (fun _ => rfl), rfl⟩
  | strong handle =>
      have current := pending.2 handle
      simp only [strong_ownership_is_a_single_occurrence, ↓reduceIte] at current
      cases released : OwnershipCounters.release layout.objects state.objects handle with
      | none =>
          have zero := (OwnershipCounters.release_fails_exactly_at_zero layout.objects state.objects handle).mp released
          have impossible : False := by omega
          exact False.elim impossible
      | some pair =>
          obtain ⟨objects, last⟩ := pair
          have laws := OwnershipCounters.successful_release_decrements_exactly_one_count layout.objects state.objects objects handle last released
          have exactObjects : ∀ query, OwnershipCounters.get layout.objects objects query = CellPool.strongCount state.pool query := by
            intro query
            have previous := pending.2 query
            rw [strong_ownership_is_a_single_occurrence] at previous
            have changed := laws.2.1 query
            omega
          cases last with
          | false =>
              have nonzero : CellPool.strongCount state.pool handle ≠ 0 := by
                intro zero
                have one : OwnershipCounters.get layout.objects state.objects handle = 1 := by omega
                have impossible := laws.2.2.mpr one
                cases impossible
              refine ⟨{ state with objects }, ?_, ⟨pending.1, exactObjects⟩, ?_⟩
              · simp only [releaseValue, released]; rfl
              · simp only [scanReleaseValue, ite_eq_right nonzero]
          | true =>
              have zero : CellPool.strongCount state.pool handle = 0 := by
                have one := laws.2.2.mp rfl
                omega
              refine ⟨{ state with objects, pool := destroy task handle state.pool }, ?_, ⟨pending.1, exactObjects⟩, ?_⟩
              · simp only [releaseValue, released]; rfl
              · simp only [scanReleaseValue, zero, ↓reduceIte]

theorem commit_snapshot_is_identity {size : Nat} (pool : Pool size) (task : Fin size) :
    CellPool.commit task (CellPool.snapshot pool task) pool = pool := by
  have tasks : (fun query => if query = task then CellPool.payload (CellPool.snapshot pool task) else pool.tasks query) = pool.tasks := by
    funext query
    by_cases same : query = task
    · subst query; simp only [↓reduceIte, CellPool.payload, CellPool.snapshot]
    · simp only [ite_eq_right same]
  unfold CellPool.commit
  rw [tasks]
  rfl

theorem commit_shared_fields {size : Nat} (pool : Pool size) (task : Fin size) (cells : CellOwners.Cells)
    (registry : WeakSlots.Registry) (events : List Event) :
    CellPool.commit task { CellPool.snapshot pool task with cells, registry, events } pool =
      { pool with cells, registry, events } := by
  have identity := commit_snapshot_is_identity pool task
  have fields := congrArg (fun current => current.tasks) identity
  cases pool
  simpa only [CellPool.commit, CellPool.payload, CellPool.snapshot] using congrArg
    (fun tasks => ({ cells, registry, tasks, events, selected := _ } : Pool size)) fields

theorem scan_value_release_is_kernel_projection {size : Nat} (pool : Pool size) (task : Fin size) (old : Value) :
    CellPool.commit task (CellOwners.releaseValue old (CellPool.snapshot pool task)) pool = scanReleaseValue task old pool := by
  cases old with
  | undef => exact commit_snapshot_is_identity pool task
  | text value => exact commit_snapshot_is_identity pool task
  | weak handle => exact commit_snapshot_is_identity pool task
  | strong handle =>
      simp only [CellOwners.releaseValue, CellPool.every_snapshot_counts_each_object_owner_once]
      by_cases zero : CellPool.strongCount pool handle = 0
      · simp only [ite_eq_left zero, scanReleaseValue, destroy]
        exact commit_shared_fields pool task _ _ _
      · simpa only [ite_eq_right zero, scanReleaseValue] using commit_snapshot_is_identity pool task

def popValue {size : Nat} (pool : Pool size) (task : Fin size) (rest : List Value) : Pool size :=
  CellPool.commit task { localContext pool task with external := rest } pool

theorem snapshot_after_value_pop {size : Nat} (pool : Pool size) (task : Fin size) (rest : List Value) :
    CellPool.snapshot (popValue pool task rest) task = { CellPool.snapshot pool task with external := rest } :=
  CellPool.snapshot_committed_task pool task { CellPool.snapshot pool task with external := rest } rfl rfl

theorem value_pop_keeps_cell_holder_counts {size : Nat} (pool : Pool size) (task : Fin size) (rest : List Value) (location : Loc) :
    holderCount (popValue pool task rest) location = holderCount pool location := by
  have roots : holderKeys (popValue pool task rest) = holderKeys pool := by
    apply CellPool.flat_map_congr_on
    intro peer member
    by_cases same : peer = task
    · subst peer; simp only [popValue, CellPool.commit, ↓reduceIte, CellPool.payload, localContext, CellPool.Task.holders]
    · simp only [popValue, CellPool.commit, ite_eq_right same]
  unfold holderCount
  rw [roots]

theorem value_pop_detaches_exactly_the_removed_occurrence {size : Nat} (pool : Pool size) (task : Fin size)
    (old : Value) (rest : List Value) (held : (pool.tasks task).external = old :: rest) (handle : Handle) :
    CellPool.strongCount pool handle = CellPool.strongCount (popValue pool task rest) handle + WeakSlots.owns handle old := by
  have before := CellPool.every_snapshot_counts_each_object_owner_once pool task handle
  have after := CellPool.every_snapshot_counts_each_object_owner_once (popValue pool task rest) task handle
  rw [snapshot_after_value_pop] at after
  rw [← before, ← after]
  simp only [CellOwners.strongCount, CellPool.snapshot, held, WeakSlots.count]
  omega

theorem commit_again_to_same_task {size : Nat} (pool : Pool size) (task : Fin size)
    (middle result : CellOwners.State) :
    CellPool.commit task result (CellPool.commit task middle pool) = CellPool.commit task result pool := by
  have tasks : (fun peer => if peer = task then CellPool.payload result else
      if peer = task then CellPool.payload middle else pool.tasks peer) =
      (fun peer => if peer = task then CellPool.payload result else pool.tasks peer) := by
    funext peer
    by_cases same : peer = task <;> simp only [same, ↓reduceIte]
  unfold CellPool.commit
  rw [tasks]

theorem scan_value_drop_is_reference_execution {size : Nat} (pool : Pool size) (task : Fin size)
    (old : Value) (rest : List Value) (held : (pool.tasks task).external = old :: rest) :
    CellPool.executeAt task .dropExternal pool = some (scanReleaseValue task old (popValue pool task rest)) := by
  rw [← scan_value_release_is_kernel_projection]
  rw [snapshot_after_value_pop]
  change CellPool.executeAt task .dropExternal pool = some
    (CellPool.commit task _ (CellPool.commit task { localContext pool task with external := rest } pool))
  rw [commit_again_to_same_task]
  simp only [CellPool.executeAt, CellOwners.execute, CellOwners.dropExternal, CellPool.snapshot, held, Option.map_some]

theorem value_drop_uses_exact_counters_and_refines_reference {size : Nat} (layout : Layout) (state : State size)
    (task : Fin size) (counted : Counted layout state) :
    (step layout task .dropValue state).map State.pool = CellPool.executeAt task .dropExternal state.pool ∧
    (∀ result, step layout task .dropValue state = some result → Counted layout result) := by
  cases held : (state.pool.tasks task).external with
  | nil =>
      simp only [step, held]
      constructor
      · simp only [CellPool.executeAt, CellOwners.execute, CellOwners.dropExternal, CellPool.snapshot, held, Option.map_none]
      · intro result impossible; cases impossible
  | cons old rest =>
      let detached := { state with pool := popValue state.pool task rest }
      have pending : PendingValue layout detached old := by
        constructor
        · intro location
          rw [value_pop_keeps_cell_holder_counts]
          exact counted.1 location
        · intro handle
          rw [← value_pop_detaches_exactly_the_removed_occurrence state.pool task old rest held handle]
          exact counted.2 handle
      obtain ⟨result, released, accurate, projected⟩ := counter_value_release_refines_scan layout task old detached pending
      have actual : step layout task .dropValue state = some result := by
        simp only [step, held]
        exact released
      constructor
      · rw [actual, Option.map_some, projected, scan_value_drop_is_reference_execution state.pool task old rest held]
      · intro next completed
        rw [actual] at completed
        cases completed
        exact accurate

theorem holder_occurrences_ignore_task_order {size : Nat} (pool : Pool size) (location : Loc)
    (first last : List (Fin size)) (permutation : first.Perm last) :
    OwnershipCounters.occurrences location (first.flatMap fun task => (pool.tasks task).holders) =
      OwnershipCounters.occurrences location (last.flatMap fun task => (pool.tasks task).holders) := by
  induction permutation with
  | nil => rfl
  | cons task permutation ih => simp only [List.flatMap_cons, occurrences_append, ih]
  | swap first second rest => simp only [List.flatMap_cons, occurrences_append]; omega
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

theorem holder_count_is_snapshot_multiplicity {size : Nat} (pool : Pool size) (task : Fin size) (location : Loc) :
    holderCount pool location = OwnershipCounters.occurrences location (CellOwners.holders (CellPool.snapshot pool task)) := by
  have permutation := CellPool.erased_member_permutation (List.finRange size) task (List.mem_finRange task)
  have counted := holder_occurrences_ignore_task_order pool location _ _ permutation
  simpa only [holderCount, holderKeys, List.flatMap_cons, CellPool.peerIDs, CellPool.peerHolders,
    CellPool.snapshot, CellOwners.holders, Task.holders, List.cons_append, List.append_assoc] using counted

def popCapture {size : Nat} (pool : Pool size) (task : Fin size) (rest : List Loc) : Pool size :=
  CellPool.commit task { localContext pool task with captured := rest } pool

theorem snapshot_after_capture_pop {size : Nat} (pool : Pool size) (task : Fin size) (rest : List Loc) :
    CellPool.snapshot (popCapture pool task rest) task = { CellPool.snapshot pool task with captured := rest } :=
  CellPool.snapshot_committed_task pool task { CellPool.snapshot pool task with captured := rest } rfl rfl

theorem capture_pop_detaches_exactly_one_holder {size : Nat} (pool : Pool size) (task : Fin size)
    (location : Loc) (rest : List Loc) (held : (pool.tasks task).captured = location :: rest) (query : Loc) :
    holderCount pool query = holderCount (popCapture pool task rest) query + if query = location then 1 else 0 := by
  rw [holder_count_is_snapshot_multiplicity pool task query, holder_count_is_snapshot_multiplicity (popCapture pool task rest) task query]
  rw [snapshot_after_capture_pop]
  simp only [CellOwners.holders, CellPool.snapshot, held, occurrences_append, OwnershipCounters.occurrences]
  omega

theorem capture_pop_does_not_copy_or_release_values {size : Nat} (pool : Pool size) (task : Fin size)
    (rest : List Loc) (handle : Handle) : CellPool.strongCount (popCapture pool task rest) handle = CellPool.strongCount pool handle := by
  rw [← CellPool.every_snapshot_counts_each_object_owner_once pool task handle,
    ← CellPool.every_snapshot_counts_each_object_owner_once (popCapture pool task rest) task handle, snapshot_after_capture_pop]
  rfl

theorem holder_count_zero_iff_snapshot_has_no_holder {size : Nat} (pool : Pool size) (task : Fin size) (location : Loc) :
    holderCount pool location = 0 ↔ location ∉ CellOwners.holders (CellPool.snapshot pool task) := by
  rw [holder_count_is_snapshot_multiplicity pool task location]
  exact OwnershipCounters.occurrences_zero_iff_absent _ _

theorem tombstoning_removes_exactly_the_old_value_owner {size : Nat} (pool : Pool size) (location : Loc)
    (old : Value) (occupied : lookup pool.cells location = some old) (handle : Handle) :
    CellPool.strongCount pool handle = CellPool.strongCount { pool with cells := pool.cells.set location none } handle + WeakSlots.owns handle old := by
  have count := CellOwners.replacing_cell_changes_only_its_value_ownership pool.cells location old none handle occupied
  simp only [CellOwners.entryOwns, Nat.add_zero, CellPool.strongCount] at count ⊢
  omega

def scanReleaseCell {size : Nat} (task : Fin size) (location : Loc) (pool : Pool size) : Option (Pool size) :=
  if holderCount pool location = 0 then do
    let old ← lookup pool.cells location
    return scanReleaseValue task old { pool with cells := pool.cells.set location none }
  else some pool

def PendingCell {size : Nat} (layout : Layout) (state : State size) (location : Loc) : Prop :=
  (∀ query, OwnershipCounters.get layout.holders state.holders query = holderCount state.pool query + if query = location then 1 else 0) ∧
  (∀ handle, OwnershipCounters.get layout.objects state.objects handle = CellPool.strongCount state.pool handle)

theorem counter_cell_release_refines_scan {size : Nat} (layout : Layout) (task : Fin size) (location : Loc)
    (state : State size) (old : Value) (occupied : lookup state.pool.cells location = some old)
    (pending : PendingCell layout state location) :
    ∃ result, releaseCell layout task location state = some result ∧ Counted layout result ∧
      some result.pool = scanReleaseCell task location state.pool := by
  have current := pending.1 location
  simp only [↓reduceIte] at current
  cases released : OwnershipCounters.release layout.holders state.holders location with
  | none =>
      have zero := (OwnershipCounters.release_fails_exactly_at_zero layout.holders state.holders location).mp released
      have impossible : False := by omega
      exact False.elim impossible
  | some pair =>
      obtain ⟨holders, last⟩ := pair
      have laws := OwnershipCounters.successful_release_decrements_exactly_one_count layout.holders state.holders holders location last released
      have exactHolders : ∀ query, OwnershipCounters.get layout.holders holders query = holderCount state.pool query := by
        intro query
        have before := pending.1 query
        have changed := laws.2.1 query
        omega
      cases last with
      | false =>
          have nonzero : holderCount state.pool location ≠ 0 := by
            intro zero
            have one : OwnershipCounters.get layout.holders state.holders location = 1 := by omega
            have impossible := laws.2.2.mpr one
            cases impossible
          refine ⟨{ state with holders }, ?_, ⟨exactHolders, pending.2⟩, ?_⟩
          · simp only [releaseCell, released]; rfl
          · simp only [scanReleaseCell, ite_eq_right nonzero]
      | true =>
          have zero : holderCount state.pool location = 0 := by
            have one := laws.2.2.mp rfl
            omega
          let detached := { state with holders, pool := { state.pool with cells := state.pool.cells.set location none } }
          have pendingValue : PendingValue layout detached old := by
            constructor
            · exact exactHolders
            · intro handle
              rw [← tombstoning_removes_exactly_the_old_value_owner state.pool location old occupied handle]
              exact pending.2 handle
          obtain ⟨result, final, counted, projected⟩ := counter_value_release_refines_scan layout task old detached pendingValue
          refine ⟨result, ?_, counted, ?_⟩
          · simp only [releaseCell, released]
            change (lookup state.pool.cells location).bind (fun value => releaseValue layout task value detached) = some result
            rw [occupied]
            exact final
          · rw [projected]
            simp only [scanReleaseCell, zero, ↓reduceIte, occupied]; rfl

theorem commit_over_shared_fields {size : Nat} (pool : Pool size) (task : Fin size) (result : CellOwners.State)
    (cells : CellOwners.Cells) : CellPool.commit task result { pool with cells } = CellPool.commit task result pool := rfl

theorem scan_cell_release_is_kernel_projection {size : Nat} (pool : Pool size) (task : Fin size)
    (location : Loc) (old : Value) (occupied : lookup pool.cells location = some old) :
    scanReleaseCell task location pool = some (CellPool.commit task (CellOwners.releaseCell location (CellPool.snapshot pool task)) pool) := by
  by_cases zero : holderCount pool location = 0
  · have noHolder := (holder_count_zero_iff_snapshot_has_no_holder pool task location).mp zero
    have absent : (CellOwners.holders (CellPool.snapshot pool task)).contains location = false := by
      cases has : (CellOwners.holders (CellPool.snapshot pool task)).contains location with
      | false => rfl
      | true => exact False.elim (noHolder (List.contains_iff_mem.mp has))
    simp only [scanReleaseCell, ite_eq_left zero, occupied]
    change some (scanReleaseValue task old { pool with cells := pool.cells.set location none }) = _
    rw [← scan_value_release_is_kernel_projection, commit_over_shared_fields]
    have found : lookup (CellPool.snapshot pool task).cells location = some old := occupied
    have cleanup : CellOwners.releaseCell location (CellPool.snapshot pool task) =
        CellOwners.releaseValue old { CellPool.snapshot pool task with cells := pool.cells.set location none } := by
      simp only [CellOwners.releaseCell, absent, Bool.false_eq_true, ↓reduceIte, found]
      rfl
    rw [cleanup]
    rfl
  · have holder : location ∈ CellOwners.holders (CellPool.snapshot pool task) := by
      by_cases present : location ∈ CellOwners.holders (CellPool.snapshot pool task)
      · exact present
      · exact False.elim (zero ((holder_count_zero_iff_snapshot_has_no_holder pool task location).mpr present))
    simp only [scanReleaseCell, ite_eq_right zero, CellOwners.releaseCell,
      List.contains_iff_mem.mpr holder, ↓reduceIte, commit_snapshot_is_identity]

theorem occupied_captured_location {size : Nat} (pool : Pool size) (task : Fin size) (location : Loc)
    (rest : List Loc) (held : (pool.tasks task).captured = location :: rest) (well : CellPool.Coherent pool) :
    ∃ value, lookup pool.cells location = some value := by
  apply (well location).mpr
  exact ⟨task, by simp [Task.holders, held]⟩

theorem scan_capture_drop_is_reference_execution {size : Nat} (pool : Pool size) (task : Fin size)
    (location : Loc) (rest : List Loc) (old : Value) (held : (pool.tasks task).captured = location :: rest)
    (occupied : lookup pool.cells location = some old) :
    CellPool.executeAt task .dropCapture pool = scanReleaseCell task location (popCapture pool task rest) := by
  rw [scan_cell_release_is_kernel_projection (popCapture pool task rest) task location old occupied,
    snapshot_after_capture_pop]
  change CellPool.executeAt task .dropCapture pool = some
    (CellPool.commit task _ (CellPool.commit task { localContext pool task with captured := rest } pool))
  rw [commit_again_to_same_task]
  simp only [CellPool.executeAt, CellOwners.execute, CellOwners.dropCapture, CellPool.snapshot, held, Option.map_some]

theorem capture_drop_uses_exact_counters_and_refines_reference {size : Nat} (layout : Layout) (state : State size)
    (task : Fin size) (counted : Counted layout state) (well : CellPool.Coherent state.pool) :
    (step layout task .dropCapture state).map State.pool = CellPool.executeAt task .dropCapture state.pool ∧
    (∀ result, step layout task .dropCapture state = some result → Counted layout result) := by
  cases held : (state.pool.tasks task).captured with
  | nil =>
      simp only [step, held]
      constructor
      · simp only [CellPool.executeAt, CellOwners.execute, CellOwners.dropCapture, CellPool.snapshot, held, Option.map_none]
      · intro result impossible; cases impossible
  | cons location rest =>
      let detached := { state with pool := popCapture state.pool task rest }
      have pending : PendingCell layout detached location := by
        constructor
        · intro query
          rw [← capture_pop_detaches_exactly_one_holder state.pool task location rest held query]
          exact counted.1 query
        · intro handle
          rw [capture_pop_does_not_copy_or_release_values]
          exact counted.2 handle
      obtain ⟨old, occupied⟩ := occupied_captured_location state.pool task location rest held well
      obtain ⟨result, released, accurate, projected⟩ := counter_cell_release_refines_scan layout task location detached old occupied pending
      have actual : step layout task .dropCapture state = some result := by
        simp only [step, held]
        exact released
      constructor
      · rw [actual, Option.map_some]
        exact projected.trans (scan_capture_drop_is_reference_execution state.pool task location rest old held occupied).symm
      · intro next completed
        rw [actual] at completed
        cases completed
        exact accurate

def Action.reference : Action → CellOwners.Action
  | .dropCapture => .dropCapture
  | .dropValue => .dropExternal

theorem supported_step_refines_reference {size : Nat} (layout : Layout) (state : State size)
    (task : Fin size) (action : Action) (counted : Counted layout state) (well : CellPool.Coherent state.pool) :
    (step layout task action state).map State.pool = CellPool.executeAt task action.reference state.pool ∧
    (∀ result, step layout task action state = some result → Counted layout result) := by
  cases action with
  | dropCapture => exact capture_drop_uses_exact_counters_and_refines_reference layout state task counted well
  | dropValue => exact value_drop_uses_exact_counters_and_refines_reference layout state task counted

def select {size : Nat} (task : Fin size) (state : State size) : State size :=
  { state with pool := CellPool.select task state.pool }

theorem selection_keeps_both_counter_roots {size : Nat} (layout : Layout) (state : State size) (task : Fin size)
    (counted : Counted layout state) : Counted layout (select task state) ∧
    (select task state).holders = state.holders ∧ (select task state).objects = state.objects := by exact ⟨counted, rfl, rfl⟩

def run {size : Nat} : Layout → List (Fin size × Action) → State size → Option (State size)
  | _, [], state => some state
  | layout, (task, action) :: rest, state => (step layout task action (select task state)).bind (run layout rest)

def referenceActions {size : Nat} (actions : List (Fin size × Action)) : List (Fin size × CellOwners.Action) :=
  actions.map fun (task, action) => (task, action.reference)

theorem finite_release_run_refines_reference_and_keeps_exact_counters {size : Nat} (layout : Layout)
    (actions : List (Fin size × Action)) (state : State size) (counted : Counted layout state)
    (well : CellPool.Coherent state.pool) :
    (run layout actions state).map State.pool = CellPool.interleave (referenceActions actions) state.pool ∧
    (∀ result, run layout actions state = some result → Counted layout result ∧ CellPool.Coherent result.pool) := by
  induction actions generalizing state with
  | nil =>
      constructor
      · rfl
      · intro result completed; cases completed; exact ⟨counted, well⟩
  | cons action rest ih =>
      obtain ⟨task, action⟩ := action
      let selected := select task state
      have oneStep := supported_step_refines_reference layout selected task action counted well
      cases completed : step layout task action selected with
      | none =>
          have failed : CellPool.executeAt task action.reference selected.pool = none := by
            simpa only [completed, Option.map_none] using oneStep.1.symm
          constructor
          · change ((step layout task action selected).bind (run layout rest)).map State.pool =
              (CellPool.executeAt task action.reference selected.pool).bind (CellPool.interleave (referenceActions rest))
            rw [completed, failed]
            rfl
          · intro result impossible
            change (step layout task action selected).bind (run layout rest) = some result at impossible
            rw [completed] at impossible
            cases impossible
      | some next =>
          have projected : CellPool.executeAt task action.reference selected.pool = some next.pool := by
            simpa only [completed, Option.map_some] using oneStep.1.symm
          have nextCounted := oneStep.2 next completed
          have nextWell := CellPool.actual_task_step_preserves_global_cell_ownership task action.reference selected.pool next.pool well projected
          have restRun := ih next nextCounted nextWell
          constructor
          · change ((step layout task action selected).bind (run layout rest)).map State.pool =
              (CellPool.executeAt task action.reference selected.pool).bind (CellPool.interleave (referenceActions rest))
            rw [completed, projected]
            exact restRun.1
          · intro result finished
            change (step layout task action selected).bind (run layout rest) = some result at finished
            rw [completed] at finished
            exact restRun.2 result finished

end PerlLocal.CounterRelease
