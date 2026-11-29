import PerlLocal.ElementOwners
import PerlLocal.ArrayScopes

/-! One admitted dense array per retained task. Shape positions and saved
cells are logical holders, independently of backing lists/radix nodes. Signed
restoration releases the cell actually displaced from the CURRENT shape. -/
namespace PerlLocal.ArrayOwners
local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal
open CounterRelease
open CellOwners (Loc)
open ElementOwners (setRoots root_change_counts_actual_occurrences root_change_keeps_content_counts
  holder_count_positive_iff_held coherent_iff_positive_counts)

structure Config where
  object : Places.ObjectId
  key : List Bool
  base : List Loc

structure Scope where
  view : MixedPaths.ArrayView := .empty
  cells : List Loc
  frames : List (ArrayLocal.Saved Loc) := []

structure State (size : Nat) where
  owned : CounterRelease.State size
  scopes : Fin size → Scope

def shape (config : Config) (scope : Scope) : List Loc :=
  (Views.get scope.view config.key).getD config.base

def roots (scope : Scope) : List Loc := scope.cells ++ scope.frames.map ArrayLocal.Saved.previous

def Aligned {size : Nat} (config : Config) (state : State size) : Prop :=
  ∀ task, (state.owned.pool.tasks task).saved = roots (state.scopes task) ∧
    shape config (state.scopes task) = (state.scopes task).cells

def Valid {size : Nat} (layout : Layout) (config : Config) (state : State size) : Prop :=
  Counted layout state.owned ∧ Aligned config state ∧ CellPool.Coherent state.owned.pool

/-- Tail reuse traverses the current dense shape, never the saved frame list.
This is a list-backed specification, not a constant-time sequence update. -/
def frameTail {size : Nat} (config : Config) (state : State size) (task : Fin size) : List Loc :=
  (state.owned.pool.tasks task).saved.drop (shape config (state.scopes task)).length

def setScope {size : Nat} (state : State size) (task : Fin size) (scope : Scope)
    (owned : CounterRelease.State size) : State size :=
  { owned, scopes := fun peer => if peer = task then scope else state.scopes peer }

def install {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (cells : List Loc) (frames : List (ArrayLocal.Saved Loc)) (tail : List Loc)
    (storage : CellOwners.Cells) : State size :=
  setScope state task { view := Views.put (state.scopes task).view config.key cells, cells, frames }
    { state.owned with pool := { setRoots state.owned.pool task (cells ++ tail) with cells := storage } }

def freshCounters {size : Nat} (layout : Layout) (before after : State size) (value : WeakSlots.Value) : State size :=
  { after with owned := { after.owned with
    holders := OwnershipCounters.acquire layout.holders before.owned.holders before.owned.pool.cells.length,
    objects := CounterAcquire.acquireValue layout value before.owned.objects } }

def prepareEntry {size : Nat} (layout : Layout) (config : Config) (state : State size) (task : Fin size)
    (selector : ArrayLocal.Selector) (index : Nat) (previous : Loc) (value : WeakSlots.Value) : State size :=
  freshCounters layout state (install config state task
    (ArrayLocal.replace (shape config (state.scopes task)) index state.owned.pool.cells.length)
    ({ selector, previous } :: (state.scopes task).frames) (previous :: frameTail config state task)
    (state.owned.pool.cells ++ [some value])) value

def preparePush {size : Nat} (layout : Layout) (config : Config) (state : State size) (task : Fin size)
    (value : WeakSlots.Value) : State size :=
  freshCounters layout state (install config state task
    (shape config (state.scopes task) ++ [state.owned.pool.cells.length])
    (state.scopes task).frames (frameTail config state task) (state.owned.pool.cells ++ [some value])) value

def prepareExit {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : ArrayLocal.Saved Loc) (rest : List (ArrayLocal.Saved Loc)) (index : Nat) : State size :=
  install config state task (ArrayLocal.replace (shape config (state.scopes task)) index frame.previous)
    rest (frameTail config state task).tail state.owned.pool.cells

def enter {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (selector : ArrayLocal.Selector)
    (value : WeakSlots.Value) (state : State size) : Option (State size) :=
  let cells := shape config (state.scopes task)
  match ArrayLocal.resolveIndex selector cells.length with
  | none => none
  | some index => match ArrayLocal.getAt cells index with
    | none => none
    | some previous => some (prepareEntry layout config state task selector index previous value)

def push {size : Nat} (layout : Layout) (config : Config) (task : Fin size)
    (value : WeakSlots.Value) (state : State size) : State size := preparePush layout config state task value

def leave {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (state : State size) : Option (State size) :=
  match (state.scopes task).frames with
  | [] => none
  | frame :: rest =>
      let cells := shape config (state.scopes task)
      match ArrayLocal.resolveIndex frame.selector cells.length with
      | none => none
      | some index => match ArrayLocal.getAt cells index with
        | none => none
        | some displaced =>
          let staged := prepareExit config state task frame rest index
          (releaseCell layout task displaced staged.owned).map fun owned => { staged with owned }

/-- Void-context shift discards one position; empty shape is unchanged.
Returned-value transfer is absent. -/
def shift {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (state : State size) : Option (State size) :=
  match shape config (state.scopes task) with
  | [] => some state
  | head :: rest =>
      let staged := install config state task rest (state.scopes task).frames
        (frameTail config state task) state.owned.pool.cells
      (releaseCell layout task head staged.owned).map fun owned => { staged with owned }

theorem frame_tail_is_saved_cells {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (aligned : Aligned config state) : frameTail config state task = (state.scopes task).frames.map ArrayLocal.Saved.previous := by
  unfold frameTail
  rw [(aligned task).1, (aligned task).2]
  simp only [roots, List.drop_left]

theorem selected_shape_is_existing_provider (config : Config) (scope : Scope) (machine : MixedPaths.Machine)
    (encoding : MixedPaths.Encoding) (key : encoding.arrays config.object = config.key)
    (base : machine.baseArrays config.object = config.base) :
    MixedPaths.shape encoding { machine with arrays := scope.view } config.object = shape config scope := by
  simp only [MixedPaths.shape, key, base, shape]

theorem prepared_exit_uses_existing_signed_restoration {size : Nat} (config : Config) (state : State size)
    (task : Fin size) (frame : ArrayLocal.Saved Loc) (rest : List (ArrayLocal.Saved Loc)) (index : Nat)
    (resolved : ArrayLocal.resolveIndex frame.selector (shape config (state.scopes task)).length = some index) :
    ArrayLocal.restore frame (shape config (state.scopes task)) =
      some (shape config ((prepareExit config state task frame rest index).scopes task)) := by
  simp only [prepareExit, install, setScope, ↓reduceIte, shape, Views.get_put_here, Option.getD_some]
  change (ArrayLocal.resolveIndex frame.selector (shape config (state.scopes task)).length).bind _ = _
  rw [resolved]
  rfl

theorem replacing_counts_exactly_the_displaced_occurrence (cells : List Loc) (index : Nat) (old fresh query : Loc)
    (selected : ArrayLocal.getAt cells index = some old) :
    OwnershipCounters.occurrences query (ArrayLocal.replace cells index fresh) + (if query = old then 1 else 0) =
      OwnershipCounters.occurrences query cells + if query = fresh then 1 else 0 := by
  induction cells generalizing index with
  | nil => cases selected
  | cons head rest ih =>
      cases index with
      | zero => cases selected; simp only [ArrayLocal.replace, OwnershipCounters.occurrences]; omega
      | succ index =>
          have remaining : ArrayLocal.getAt rest index = some old := selected
          have delta := ih index remaining
          simp only [ArrayLocal.replace, OwnershipCounters.occurrences]
          omega

theorem installing_keeps_alignment {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (cells : List Loc) (frames : List (ArrayLocal.Saved Loc)) (tail : List Loc) (storage : CellOwners.Cells)
    (aligned : Aligned config state) (correct : tail = frames.map ArrayLocal.Saved.previous) :
    Aligned config (install config state task cells frames tail storage) := by
  intro peer
  by_cases same : peer = task
  · subst peer
    simp only [install, setScope, setRoots, CellPool.commit, CellPool.payload, ↓reduceIte, roots, shape,
      Views.get_put_here, Option.getD_some, correct, and_self]
  · simp only [install, setScope, setRoots, CellPool.commit, ite_eq_right same]
    exact aligned peer

theorem fresh_counters_do_not_change_alignment {size : Nat} (layout : Layout) (config : Config)
    (before after : State size) (value : WeakSlots.Value) (aligned : Aligned config after) :
    Aligned config (freshCounters layout before after value) := aligned

theorem installed_holder_balance {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (cells : List Loc) (frames : List (ArrayLocal.Saved Loc)) (tail : List Loc) (storage : CellOwners.Cells) (query : Loc) :
    holderCount (install config state task cells frames tail storage).owned.pool query +
      OwnershipCounters.occurrences query (state.owned.pool.tasks task).saved =
      holderCount state.owned.pool query + OwnershipCounters.occurrences query (cells ++ tail) :=
  root_change_counts_actual_occurrences state.owned.pool task _ query

theorem installed_old_content_count {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (cells : List Loc) (frames : List (ArrayLocal.Saved Loc)) (tail : List Loc) (handle : WeakSlots.Handle) :
    CellPool.strongCount (install config state task cells frames tail state.owned.pool.cells).owned.pool handle =
      CellPool.strongCount state.owned.pool handle := root_change_keeps_content_counts state.owned.pool task _ handle

theorem installed_new_content_count {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (cells : List Loc) (frames : List (ArrayLocal.Saved Loc)) (tail : List Loc)
    (value : WeakSlots.Value) (handle : WeakSlots.Handle) :
    CellPool.strongCount (install config state task cells frames tail (state.owned.pool.cells ++ [some value])).owned.pool handle =
      CellPool.strongCount state.owned.pool handle + WeakSlots.owns handle value := by
  have same := root_change_keeps_content_counts state.owned.pool task (cells ++ tail) handle
  simp only [CellPool.strongCount, ElementOwners.root_change_keeps_cells] at same
  simp only [install, setScope, CellPool.strongCount, CellOwners.table_count_append, CellOwners.cellCount]
  omega

theorem entry_adds_only_fresh_holder {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (selector : ArrayLocal.Selector) (index : Nat) (previous : Loc) (value : WeakSlots.Value)
    (selected : ArrayLocal.getAt (shape config (state.scopes task)) index = some previous)
    (aligned : Aligned config state) (query : Loc) :
    holderCount (prepareEntry layout config state task selector index previous value).owned.pool query =
      holderCount state.owned.pool query + if query = state.owned.pool.cells.length then 1 else 0 := by
  have replaced := replacing_counts_exactly_the_displaced_occurrence _ index previous state.owned.pool.cells.length query selected
  have delta := installed_holder_balance config state task
    (ArrayLocal.replace (shape config (state.scopes task)) index state.owned.pool.cells.length)
    ({ selector, previous } :: (state.scopes task).frames) (previous :: frameTail config state task)
    (state.owned.pool.cells ++ [some value]) query
  rw [frame_tail_is_saved_cells config state task aligned, (aligned task).1] at delta
  simp only [roots, ← (aligned task).2, occurrences_append, OwnershipCounters.occurrences] at delta
  simp only [prepareEntry, freshCounters]
  rw [frame_tail_is_saved_cells config state task aligned]
  omega

theorem push_adds_only_fresh_holder {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (value : WeakSlots.Value) (aligned : Aligned config state) (query : Loc) :
    holderCount (preparePush layout config state task value).owned.pool query =
      holderCount state.owned.pool query + if query = state.owned.pool.cells.length then 1 else 0 := by
  have delta := installed_holder_balance config state task (shape config (state.scopes task) ++ [state.owned.pool.cells.length])
    (state.scopes task).frames (frameTail config state task) (state.owned.pool.cells ++ [some value]) query
  rw [frame_tail_is_saved_cells config state task aligned, (aligned task).1] at delta
  simp only [roots, ← (aligned task).2, occurrences_append, OwnershipCounters.occurrences, Nat.add_zero] at delta
  simp only [preparePush, freshCounters]
  rw [frame_tail_is_saved_cells config state task aligned]
  omega

theorem entry_keeps_alignment {size : Nat} (layout : Layout) (config : Config) (state : State size) (task : Fin size)
    (selector : ArrayLocal.Selector) (index : Nat) (previous : Loc) (value : WeakSlots.Value) (aligned : Aligned config state) :
    Aligned config (prepareEntry layout config state task selector index previous value) := by
  apply fresh_counters_do_not_change_alignment
  apply installing_keeps_alignment config state task _ _ _ _ aligned
  rw [frame_tail_is_saved_cells config state task aligned]
  rfl

theorem push_keeps_alignment {size : Nat} (layout : Layout) (config : Config) (state : State size) (task : Fin size)
    (value : WeakSlots.Value) (aligned : Aligned config state) :
    Aligned config (preparePush layout config state task value) := by
  apply fresh_counters_do_not_change_alignment
  apply installing_keeps_alignment config state task _ _ _ _ aligned
  exact frame_tail_is_saved_cells config state task aligned

theorem coherent_after_fresh_holder {size : Nat} (before after : CellPool.Pool size) (task : Fin size)
    (value : WeakSlots.Value) (well : CellPool.Coherent before)
    (storage : after.cells = before.cells ++ [some value])
    (counts : ∀ query, holderCount after query = holderCount before query + if query = before.cells.length then 1 else 0) :
    CellPool.Coherent after := by
  apply (coherent_iff_positive_counts after task).mpr
  intro query
  rw [storage, CellOwners.lookup_append_new_cell, counts]
  by_cases fresh : query = before.cells.length
  · simp only [ite_eq_left fresh]
    exact ⟨fun _ => by omega, fun _ => ⟨value, rfl⟩⟩
  · simp only [ite_eq_right fresh, Nat.add_zero]
    exact (coherent_iff_positive_counts before task).mp well query

theorem fresh_stage_has_exact_counters {size : Nat} (layout : Layout)
    (before staged : State size) (value : WeakSlots.Value) (counted : Counted layout before.owned)
    (holders : ∀ query, holderCount staged.owned.pool query = holderCount before.owned.pool query + if query = before.owned.pool.cells.length then 1 else 0)
    (objects : ∀ handle, CellPool.strongCount staged.owned.pool handle = CellPool.strongCount before.owned.pool handle + WeakSlots.owns handle value) :
    Counted layout (freshCounters layout before staged value).owned := by
  constructor
  · intro query
    change OwnershipCounters.get layout.holders (OwnershipCounters.acquire layout.holders before.owned.holders before.owned.pool.cells.length) query = _
    rw [OwnershipCounters.acquiring_updates_exactly_one_count, counted.1 query]
    exact (holders query).symm
  · intro handle
    change OwnershipCounters.get layout.objects (CounterAcquire.acquireValue layout value before.owned.objects) handle = _
    rw [CounterAcquire.acquired_value_updates_exactly_its_strong_ownership, counted.2 handle]
    exact (objects handle).symm

theorem entry_preparation_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (selector : ArrayLocal.Selector) (index : Nat) (previous : Loc) (value : WeakSlots.Value)
    (selected : ArrayLocal.getAt (shape config (state.scopes task)) index = some previous)
    (valid : Valid layout config state) :
    Valid layout config (prepareEntry layout config state task selector index previous value) := by
  refine ⟨?_, entry_keeps_alignment layout config state task selector index previous value valid.2.1, ?_⟩
  · apply fresh_stage_has_exact_counters layout state _ value valid.1
    · exact entry_adds_only_fresh_holder layout config state task selector index previous value selected valid.2.1
    · exact installed_new_content_count config state task _ _ _ value
  · apply coherent_after_fresh_holder state.owned.pool _ task value valid.2.2 rfl
    exact entry_adds_only_fresh_holder layout config state task selector index previous value selected valid.2.1

theorem push_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (value : WeakSlots.Value) (valid : Valid layout config state) :
    Valid layout config (push layout config task value state) := by
  refine ⟨?_, push_keeps_alignment layout config state task value valid.2.1, ?_⟩
  · apply fresh_stage_has_exact_counters layout state _ value valid.1
    · exact push_adds_only_fresh_holder layout config state task value valid.2.1
    · exact installed_new_content_count config state task _ _ _ value
  · apply coherent_after_fresh_holder state.owned.pool _ task value valid.2.2 rfl
    exact push_adds_only_fresh_holder layout config state task value valid.2.1

theorem exit_removes_current_displaced_holder {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : ArrayLocal.Saved Loc) (rest : List (ArrayLocal.Saved Loc)) (index : Nat) (outgoing : Loc)
    (frames : (state.scopes task).frames = frame :: rest)
    (selected : ArrayLocal.getAt (shape config (state.scopes task)) index = some outgoing)
    (aligned : Aligned config state) (query : Loc) :
    holderCount state.owned.pool query = holderCount (prepareExit config state task frame rest index).owned.pool query +
      if query = outgoing then 1 else 0 := by
  have replaced := replacing_counts_exactly_the_displaced_occurrence _ index outgoing frame.previous query selected
  have delta := installed_holder_balance config state task
    (ArrayLocal.replace (shape config (state.scopes task)) index frame.previous) rest
    (rest.map ArrayLocal.Saved.previous) state.owned.pool.cells query
  rw [(aligned task).1] at delta
  simp only [roots, ← (aligned task).2, frames, List.map_cons, occurrences_append, OwnershipCounters.occurrences] at delta
  simp only [prepareExit]
  rw [frame_tail_is_saved_cells config state task aligned, frames, List.map_cons, List.tail_cons]
  omega

theorem shift_removes_only_current_head {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (head : Loc) (rest : List Loc) (selected : shape config (state.scopes task) = head :: rest)
    (aligned : Aligned config state) (query : Loc) :
    holderCount state.owned.pool query =
      holderCount (install config state task rest (state.scopes task).frames (frameTail config state task) state.owned.pool.cells).owned.pool query +
        if query = head then 1 else 0 := by
  have delta := installed_holder_balance config state task rest (state.scopes task).frames
    (frameTail config state task) state.owned.pool.cells query
  rw [frame_tail_is_saved_cells config state task aligned, (aligned task).1] at delta
  simp only [roots, ← (aligned task).2, selected, occurrences_append, OwnershipCounters.occurrences] at delta
  rw [frame_tail_is_saved_cells config state task aligned]
  omega

theorem pending_topology_after_one_holder_removed {size : Nat} (before after : CellPool.Pool size)
    (task : Fin size) (outgoing : Loc) (well : CellPool.Coherent before) (cells : after.cells = before.cells)
    (delta : ∀ query, holderCount before query = holderCount after query + if query = outgoing then 1 else 0) :
    CellOwners.PendingRelease outgoing (CellPool.snapshot after task) := by
  constructor
  · intro query held
    have positive := (holder_count_positive_iff_held after task query).mpr held
    have changed := delta query
    have previous : 0 < holderCount before query := by omega
    change ∃ value, CellOwners.lookup after.cells query = some value
    rw [cells]
    exact (coherent_iff_positive_counts before task).mp well query |>.mpr previous
  · intro query occupied
    by_cases same : query = outgoing
    · exact Or.inr same
    · apply Or.inl
      apply (holder_count_positive_iff_held after task query).mp
      change (∃ value, CellOwners.lookup after.cells query = some value) at occupied
      rw [cells] at occupied
      have previous := (coherent_iff_positive_counts before task).mp well query |>.mp occupied
      have changed := delta query
      simp only [ite_eq_right same, Nat.add_zero] at changed
      rw [← changed]
      exact previous

theorem shape_cell_is_occupied {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (index : Nat) (cell : Loc) (selected : ArrayLocal.getAt (shape config (state.scopes task)) index = some cell)
    (valid : Valid layout config state) : ∃ value, CellOwners.lookup state.owned.pool.cells cell = some value := by
  apply (valid.2.2 cell).mpr
  refine ⟨task, List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl ?_)))⟩
  rw [(valid.2.1 task).1]
  apply List.mem_append_left
  rw [← (valid.2.1 task).2]
  exact ArrayScopes.get_at_returns_member _ _ _ selected

theorem changed_saved_equal_keeps_alignment {size : Nat} (config : Config) (state : State size)
    (owned : CounterRelease.State size) (aligned : Aligned config state)
    (saved : ∀ task, (owned.pool.tasks task).saved = (state.owned.pool.tasks task).saved) :
    Aligned config { state with owned } := by
  intro task; exact ⟨(saved task).trans (aligned task).1, (aligned task).2⟩

theorem finish_displaced_cell_release {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (cell : Loc) (value : WeakSlots.Value)
    (occupied : CellOwners.lookup state.owned.pool.cells cell = some value)
    (pending : PendingCell layout state.owned cell) (aligned : Aligned config state)
    (topology : CellOwners.PendingRelease cell (CellPool.snapshot state.owned.pool task)) :
    ∃ owned, releaseCell layout task cell state.owned = some owned ∧ Valid layout config { state with owned } ∧
      some owned.pool = scanReleaseCell task cell state.owned.pool := by
  obtain ⟨owned, executed, counted, saved, well, projected⟩ :=
    ElementOwners.counter_release_with_pending_topology layout state.owned task cell value occupied pending topology
  exact ⟨owned, executed, ⟨counted, changed_saved_equal_keeps_alignment config state owned aligned saved, well⟩, projected⟩

theorem exit_preparation_keeps_alignment {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : ArrayLocal.Saved Loc) (rest : List (ArrayLocal.Saved Loc)) (index : Nat)
    (frames : (state.scopes task).frames = frame :: rest) (aligned : Aligned config state) :
    Aligned config (prepareExit config state task frame rest index) := by
  apply installing_keeps_alignment config state task _ _ _ _ aligned
  rw [frame_tail_is_saved_cells config state task aligned, frames, List.map_cons, List.tail_cons]

theorem exit_releases_displaced_cell_after_current_shape_restoration {size : Nat} (layout : Layout) (config : Config)
    (state : State size) (task : Fin size) (frame : ArrayLocal.Saved Loc) (rest : List (ArrayLocal.Saved Loc))
    (index : Nat) (outgoing : Loc) (frames : (state.scopes task).frames = frame :: rest)
    (resolved : ArrayLocal.resolveIndex frame.selector (shape config (state.scopes task)).length = some index)
    (selected : ArrayLocal.getAt (shape config (state.scopes task)) index = some outgoing)
    (valid : Valid layout config state) :
    ∃ result, leave layout config task state = some result ∧ Valid layout config result ∧
      some result.owned.pool = scanReleaseCell task outgoing (prepareExit config state task frame rest index).owned.pool := by
  let staged := prepareExit config state task frame rest index
  have pending : PendingCell layout staged.owned outgoing := by
    constructor
    · intro query
      rw [← exit_removes_current_displaced_holder config state task frame rest index outgoing frames selected valid.2.1 query]
      exact valid.1.1 query
    · intro handle
      rw [show CellPool.strongCount staged.owned.pool handle = CellPool.strongCount state.owned.pool handle from
        installed_old_content_count config state task _ _ _ handle]
      exact valid.1.2 handle
  obtain ⟨value, occupied⟩ := shape_cell_is_occupied config state task index outgoing selected valid
  obtain ⟨owned, executed, well, projected⟩ := finish_displaced_cell_release layout config staged task outgoing value occupied pending
    (exit_preparation_keeps_alignment config state task frame rest index frames valid.2.1)
    (pending_topology_after_one_holder_removed state.owned.pool staged.owned.pool task outgoing valid.2.2 rfl
      (exit_removes_current_displaced_holder config state task frame rest index outgoing frames selected valid.2.1))
  refine ⟨{ staged with owned }, ?_, well, projected⟩
  simp only [leave, frames, resolved, selected]
  change (releaseCell layout task outgoing staged.owned).map _ = _
  rw [executed]
  rfl

theorem void_shift_releases_only_removed_head {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (head : Loc) (rest : List Loc) (selected : shape config (state.scopes task) = head :: rest)
    (valid : Valid layout config state) :
    ∃ result, shift layout config task state = some result ∧ Valid layout config result := by
  let staged := install config state task rest (state.scopes task).frames (frameTail config state task) state.owned.pool.cells
  have pending : PendingCell layout staged.owned head := by
    constructor
    · intro query
      rw [← shift_removes_only_current_head config state task head rest selected valid.2.1 query]
      exact valid.1.1 query
    · intro handle
      rw [show CellPool.strongCount staged.owned.pool handle = CellPool.strongCount state.owned.pool handle from
        installed_old_content_count config state task _ _ _ handle]
      exact valid.1.2 handle
  have headSelected : ArrayLocal.getAt (shape config (state.scopes task)) 0 = some head := by rw [selected]; rfl
  obtain ⟨value, occupied⟩ := shape_cell_is_occupied config state task 0 head headSelected valid
  obtain ⟨owned, executed, well, projected⟩ := finish_displaced_cell_release layout config staged task head value occupied pending
    (installing_keeps_alignment config state task _ _ _ _ valid.2.1 (frame_tail_is_saved_cells config state task valid.2.1))
    (pending_topology_after_one_holder_removed state.owned.pool staged.owned.pool task head valid.2.2 rfl
      (shift_removes_only_current_head config state task head rest selected valid.2.1))
  refine ⟨{ staged with owned }, ?_, well⟩
  simp only [shift, selected]
  change (releaseCell layout task head staged.owned).map _ = _
  rw [executed]
  rfl

def delegate {size : Nat} (layout : Layout) (task : Fin size) (action : ElementOwners.Scalar)
    (state : State size) : Option (State size) :=
  (CounterScopes.step layout task action.action state.owned).map fun owned => { state with owned }

theorem delegate_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state result : State size)
    (task : Fin size) (action : ElementOwners.Scalar) (valid : Valid layout config state)
    (executed : delegate layout task action state = some result) : Valid layout config result := by
  cases completed : CounterScopes.step layout task action.action state.owned with
  | none => simp only [delegate, completed, Option.map_none] at executed; cases executed
  | some owned =>
      simp only [delegate, completed, Option.map_some, Option.some.injEq] at executed
      subst result
      obtain ⟨counted, saved, well⟩ := ElementOwners.scalar_counter_step_preserves_ledger layout state.owned owned task action valid.1 valid.2.2 completed
      exact ⟨counted, changed_saved_equal_keeps_alignment config state owned valid.2.1 saved, well⟩

inductive Action where
  | enter (selector : ArrayLocal.Selector) (value : WeakSlots.Value)
  | push (value : WeakSlots.Value)
  | shift
  | leave
  | scalar (action : ElementOwners.Scalar)
  | output (value : String)

def step {size : Nat} (layout : Layout) (config : Config) (task : Fin size) : Action → State size → Option (State size)
  | .enter selector value, state => enter layout config task selector value state
  | .push value, state => some (push layout config task value state)
  | .shift, state => shift layout config task state
  | .leave, state => leave layout config task state
  | .scalar action, state => delegate layout task action state
  | .output value, state => some { state with owned := { state.owned with
      pool := { state.owned.pool with events := state.owned.pool.events ++ [.output value] } } }

theorem actual_array_step_preserves_valid {size : Nat} (layout : Layout) (config : Config) (state result : State size)
    (task : Fin size) (action : Action) (valid : Valid layout config state)
    (executed : step layout config task action state = some result) : Valid layout config result := by
  cases action with
  | enter selector value =>
      cases resolved : ArrayLocal.resolveIndex selector (shape config (state.scopes task)).length with
      | none => simp only [step, enter, resolved] at executed; cases executed
      | some index =>
          cases selected : ArrayLocal.getAt (shape config (state.scopes task)) index with
          | none => simp only [step, enter, resolved, selected] at executed; cases executed
          | some previous =>
              simp only [step, enter, resolved, selected, Option.some.injEq] at executed
              subst result
              exact entry_preparation_preserves_valid layout config state task selector index previous value selected valid
  | push value => cases executed; exact push_preserves_valid layout config state task value valid
  | shift =>
      cases selected : shape config (state.scopes task) with
      | nil => simp only [step, shift, selected, Option.some.injEq] at executed; subst result; exact valid
      | cons head rest =>
          obtain ⟨actual, completed, well⟩ := void_shift_releases_only_removed_head layout config state task head rest selected valid
          rw [step, completed] at executed; cases executed; exact well
  | leave =>
      cases frames : (state.scopes task).frames with
      | nil => simp only [step, leave, frames] at executed; cases executed
      | cons frame rest =>
          cases resolved : ArrayLocal.resolveIndex frame.selector (shape config (state.scopes task)).length with
          | none => simp only [step, leave, frames, resolved] at executed; cases executed
          | some index =>
              cases selected : ArrayLocal.getAt (shape config (state.scopes task)) index with
              | none => simp only [step, leave, frames, resolved, selected] at executed; cases executed
              | some outgoing =>
                  obtain ⟨actual, completed, well, projected⟩ := exit_releases_displaced_cell_after_current_shape_restoration
                    layout config state task frame rest index outgoing frames resolved selected valid
                  rw [step, completed] at executed; cases executed; exact well
  | scalar action => exact delegate_preserves_valid layout config state result task action valid executed
  | output value => cases executed; exact valid

def select {size : Nat} (task : Fin size) (state : State size) : State size :=
  { state with owned := CounterRelease.select task state.owned }

def run {size : Nat} : Layout → Config → List (Fin size × Action) → State size → Option (State size)
  | _, _, [], state => some state
  | layout, config, (task, action) :: rest, state =>
      (step layout config task action (select task state)).bind (run layout config rest)

theorem finite_array_schedules_preserve_exact_ownership_and_shapes {size : Nat} (layout : Layout) (config : Config)
    (actions : List (Fin size × Action)) (state result : State size) (valid : Valid layout config state)
    (executed : run layout config actions state = some result) : Valid layout config result := by
  induction actions generalizing state with
  | nil => cases executed; exact valid
  | cons action rest ih =>
      cases completed : step layout config action.1 action.2 (select action.1 state) with
      | none => simp only [run, completed, Option.bind_none] at executed; cases executed
      | some next =>
          simp only [run, completed, Option.bind_some] at executed
          have selectedValid : Valid layout config (select action.1 state) := valid
          exact ih next (actual_array_step_preserves_valid layout config (select action.1 state) next action.1 action.2 selectedValid completed) executed

end PerlLocal.ArrayOwners
