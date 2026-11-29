import PerlLocal.CounterScopes
import PerlLocal.HashScopes

/-! Bounded join of actual radix element views and scalar ownership. Two
admitted places per task have logical holders; immutable base metadata and
physical radix nodes do not themselves own cell contents. -/
namespace PerlLocal.ElementOwners
local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal
open CounterRelease
open WeakSlots (Handle)
open CellOwners (Loc)
open Places (Entry)

inductive Place where
  | first | second
  deriving DecidableEq, Repr

structure Config where
  keys : OwnershipCounters.Encoding Place
  base : Place → Loc

structure Frame where
  place : Place
  raw : Option Entry
  cell : Loc

structure Current where
  first : Loc
  second : Loc

def Current.get (current : Current) : Place → Loc
  | .first => current.first
  | .second => current.second

instance : CoeFun Current (fun _ => Place → Loc) := ⟨Current.get⟩

structure Scope where
  view : AggregateViews.View := .empty
  current : Current
  frames : List Frame := []

structure State (size : Nat) where
  owned : CounterRelease.State size
  scopes : Fin size → Scope

def decode (config : Config) (place : Place) (raw : Option Entry) : Option Loc :=
  match raw with
  | none => some (config.base place)
  | some (.cell cell) => some cell
  | _ => none

def resolve (config : Config) (scope : Scope) (place : Place) : Option Loc :=
  decode config place (Views.get scope.view (config.keys.key place))

/-- A frame's raw override and resolved cell form ONE logical saved holder. -/
def roots (scope : Scope) : List Loc :=
  scope.current .first :: scope.current .second :: scope.frames.map Frame.cell

/-- Identity bridge only: source evaluation and the older Datum heap are not
identified with this module's scalar contents or object lifetime model. -/
theorem admitted_place_agrees_with_existing_entry (config : Config) (scope : Scope)
    (heap : AggregateViews.Heap) (encoding : AggregateViews.Encoding) (actual : Places.Place)
    (place : Place) (cell : Loc) (key : encoding actual = config.keys.key place)
    (base : heap.entries actual = .cell (config.base place)) :
    resolve config scope place = some cell ↔
      AggregateViews.entry heap encoding scope.view actual = .cell cell := by
  simp only [resolve, AggregateViews.entry, key]
  cases raw : Views.get scope.view (config.keys.key place) with
  | none => simp only [decode, Option.getD_none, base, Option.some.injEq, Entry.cell.injEq]
  | some entry => cases entry <;> simp only [decode, Option.getD_some, Option.some.injEq, Entry.cell.injEq, reduceCtorEq]

def Aligned {size : Nat} (config : Config) (state : State size) : Prop :=
  ∀ task, (state.owned.pool.tasks task).saved = roots (state.scopes task) ∧
    (∀ place, resolve config (state.scopes task) place = some ((state.scopes task).current place)) ∧
    (∀ frame ∈ (state.scopes task).frames, decode config frame.place frame.raw = some frame.cell)

def updateCurrent (scope : Scope) (place : Place) (cell : Loc) : Current :=
  match place with
  | .first => { first := cell, second := scope.current.second }
  | .second => { first := scope.current.first, second := cell }

theorem updated_current_lookup (scope : Scope) (place query : Place) (cell : Loc) :
    updateCurrent scope place cell query = if query = place then cell else scope.current query := by
  cases place <;> cases query <;> rfl

def setRoots {size : Nat} (pool : CellPool.Pool size) (task : Fin size) (saved : List Loc) : CellPool.Pool size :=
  CellPool.commit task { localContext pool task with saved } pool

def setScope {size : Nat} (state : State size) (task : Fin size) (scope : Scope)
    (owned : CounterRelease.State size) : State size :=
  { owned, scopes := fun peer => if peer = task then scope else state.scopes peer }

/-- New current bindings are the two ledger heads. The existing frame tail is
reused; no traversal of view entries, frames or peer tasks occurs here. -/
def prepareNew {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (place : Place)
    (old : Loc) (value : WeakSlots.Value) (localizing : Bool) (state : State size) : State size :=
  let scope := state.scopes task
  let fresh := state.owned.pool.cells.length
  let current := updateCurrent scope place fresh
  let frame := { place, raw := Views.get scope.view (config.keys.key place), cell := old }
  let frames := if localizing then frame :: scope.frames else scope.frames
  let tail := (state.owned.pool.tasks task).saved.drop 2
  let saved := current .first :: current .second :: (if localizing then old :: tail else tail)
  let pool := { setRoots state.owned.pool task saved with cells := state.owned.pool.cells ++ [some value] }
  setScope state task { view := Views.put scope.view (config.keys.key place) (.cell fresh), current, frames }
    { state.owned with
      pool,
      holders := OwnershipCounters.acquire layout.holders state.owned.holders fresh,
      objects := CounterAcquire.acquireValue layout value state.owned.objects }

def prepareExit {size : Nat} (config : Config) (task : Fin size) (frame : Frame)
    (rest : List Frame) (state : State size) : State size :=
  let scope := state.scopes task
  let current := updateCurrent scope frame.place frame.cell
  let saved := current .first :: current .second :: (state.owned.pool.tasks task).saved.drop 3
  setScope state task { view := HashScopes.restoreKey scope.view (config.keys.key frame.place) frame.raw, current, frames := rest }
    { state.owned with pool := setRoots state.owned.pool task saved }

/-- Scope-only structural rebind is distinct from ordinary Perl value assignment.
The latter must write through the selected cell, preserving its identity. -/
def localize {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (place : Place)
    (value : WeakSlots.Value) (state : State size) : Option (State size) := do
  let old ← resolve config (state.scopes task) place
  return prepareNew layout config task place old value true state

def rebind {size : Nat} (layout : Layout) (config : Config) (task : Fin size) (place : Place)
    (value : WeakSlots.Value) (state : State size) : Option (State size) := do
  let old ← resolve config (state.scopes task) place
  let staged := prepareNew layout config task place old value false state
  let owned ← releaseCell layout task old staged.owned
  return { staged with owned }

def leave {size : Nat} (layout : Layout) (config : Config) (task : Fin size)
    (state : State size) : Option (State size) := match (state.scopes task).frames with
  | [] => none
  | frame :: rest => do
      let outgoing ← resolve config (state.scopes task) frame.place
      let staged := prepareExit config task frame rest state
      let owned ← releaseCell layout task outgoing staged.owned
      return { staged with owned }

theorem snapshot_after_root_change {size : Nat} (pool : CellPool.Pool size) (task : Fin size) (saved : List Loc) :
    CellPool.snapshot (setRoots pool task saved) task = { CellPool.snapshot pool task with saved } :=
  CellPool.snapshot_committed_task pool task { CellPool.snapshot pool task with saved } rfl rfl

theorem root_change_counts_actual_occurrences {size : Nat} (pool : CellPool.Pool size) (task : Fin size)
    (saved : List Loc) (query : Loc) :
    holderCount (setRoots pool task saved) query + OwnershipCounters.occurrences query (pool.tasks task).saved =
      holderCount pool query + OwnershipCounters.occurrences query saved := by
  rw [holder_count_is_snapshot_multiplicity _ task, holder_count_is_snapshot_multiplicity pool task,
    snapshot_after_root_change]
  simp only [CellOwners.holders, CellPool.snapshot, occurrences_append, OwnershipCounters.occurrences]
  omega

theorem root_change_keeps_content_counts {size : Nat} (pool : CellPool.Pool size) (task : Fin size)
    (saved : List Loc) (handle : Handle) :
    CellPool.strongCount (setRoots pool task saved) handle = CellPool.strongCount pool handle := by
  rw [← CellPool.every_snapshot_counts_each_object_owner_once pool task handle,
    ← CellPool.every_snapshot_counts_each_object_owner_once (setRoots pool task saved) task handle,
    snapshot_after_root_change]
  rfl

theorem root_change_keeps_cells {size : Nat} (pool : CellPool.Pool size) (task : Fin size) (saved : List Loc) :
    (setRoots pool task saved).cells = pool.cells := rfl

theorem saved_tail_is_exact {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (aligned : Aligned config state) :
    (state.owned.pool.tasks task).saved.drop 2 = (state.scopes task).frames.map Frame.cell := by
  rw [(aligned task).1]
  rfl

theorem new_binding_holder_delta {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (place : Place) (value : WeakSlots.Value) (localizing : Bool) (query : Loc)
    (aligned : Aligned config state) :
    holderCount (prepareNew layout config task place ((state.scopes task).current place) value localizing state).owned.pool query +
      (if localizing then 0 else if query = (state.scopes task).current place then 1 else 0) =
    holderCount state.owned.pool query + if query = state.owned.pool.cells.length then 1 else 0 := by
  have changed := root_change_counts_actual_occurrences state.owned.pool task
    ((updateCurrent (state.scopes task) place state.owned.pool.cells.length) .first ::
     (updateCurrent (state.scopes task) place state.owned.pool.cells.length) .second ::
     (if localizing then (state.scopes task).current place :: (state.owned.pool.tasks task).saved.drop 2
      else (state.owned.pool.tasks task).saved.drop 2)) query
  rw [saved_tail_is_exact config state task aligned, (aligned task).1] at changed
  change holderCount (setRoots state.owned.pool task _) query + _ = _
  rw [saved_tail_is_exact config state task aligned]
  cases place <;> cases localizing <;>
    simp only [roots, updated_current_lookup, reduceCtorEq, ↓reduceIte, OwnershipCounters.occurrences] at changed ⊢ <;> omega

theorem new_binding_content_delta {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (place : Place) (old : Loc) (value : WeakSlots.Value) (localizing : Bool) (handle : Handle) :
    CellPool.strongCount (prepareNew layout config task place old value localizing state).owned.pool handle =
      CellPool.strongCount state.owned.pool handle + WeakSlots.owns handle value := by
  have unchanged := root_change_keeps_content_counts state.owned.pool task
    ((updateCurrent (state.scopes task) place state.owned.pool.cells.length) .first ::
     (updateCurrent (state.scopes task) place state.owned.pool.cells.length) .second ::
     (if localizing then old :: (state.owned.pool.tasks task).saved.drop 2 else (state.owned.pool.tasks task).saved.drop 2)) handle
  simp only [CellPool.strongCount, root_change_keeps_cells] at unchanged
  simp only [prepareNew, setScope, CellPool.strongCount, CellOwners.table_count_append, CellOwners.cellCount]
  change _ = _
  omega

theorem put_resolves_updated_current (config : Config) (scope : Scope) (place : Place) (cell : Loc)
    (before : ∀ query, resolve config scope query = some (scope.current query)) :
    ∀ query, decode config query (Views.get (Views.put scope.view (config.keys.key place) (.cell cell)) (config.keys.key query)) =
      some (updateCurrent scope place cell query) := by
  intro query
  by_cases same : query = place
  · subst query; simp only [Views.get_put_here, decode, updated_current_lookup, ↓reduceIte]
  · have different : config.keys.key place ≠ config.keys.key query := fun equal => same (config.keys.injective equal).symm
    rw [Views.get_put_elsewhere _ _ _ _ different]
    simp only [updated_current_lookup, ite_eq_right same]
    exact before query

theorem aligned_after_scope_update {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (scope : Scope) (owned : CounterRelease.State size) (before : Aligned config state)
    (saved : (owned.pool.tasks task).saved = roots scope)
    (peers : ∀ peer, peer ≠ task → (owned.pool.tasks peer).saved = (state.owned.pool.tasks peer).saved)
    (view : ∀ place, resolve config scope place = some (scope.current place))
    (frames : ∀ frame ∈ scope.frames, decode config frame.place frame.raw = some frame.cell) :
    Aligned config (setScope state task scope owned) := by
  intro peer
  by_cases same : peer = task
  · subst peer
    simp only [setScope, ↓reduceIte]
    exact ⟨saved, view, frames⟩
  · simp only [setScope, ite_eq_right same]
    exact ⟨(peers peer same).trans (before peer).1, (before peer).2⟩

theorem new_binding_keeps_alignment {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (place : Place) (value : WeakSlots.Value) (localizing : Bool) (before : Aligned config state) :
    Aligned config (prepareNew layout config task place ((state.scopes task).current place) value localizing state) := by
  unfold prepareNew
  apply aligned_after_scope_update config state task _ _ before
  · simp only [setRoots, CellPool.commit, CellPool.payload, ↓reduceIte, roots]
    rw [saved_tail_is_exact config state task before]
    cases localizing <;> rfl
  · intro peer different
    simp only [setRoots, CellPool.commit, CellPool.payload, ite_eq_right different]
  · exact put_resolves_updated_current config (state.scopes task) place _ (before task).2.1
  · intro frame member
    cases localizing with
    | false => exact (before task).2.2 frame member
    | true =>
        rcases List.mem_cons.mp member with same | prior
        · subst frame; exact (before task).2.1 place
        · exact (before task).2.2 frame prior

theorem localization_keeps_exact_counters {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (place : Place) (value : WeakSlots.Value)
    (counted : Counted layout state.owned) (aligned : Aligned config state) :
    Counted layout (prepareNew layout config task place ((state.scopes task).current place) value true state).owned := by
  constructor
  · intro query
    have changed := new_binding_holder_delta layout config state task place value true query aligned
    simp only [↓reduceIte, Nat.add_zero] at changed
    change OwnershipCounters.get layout.holders (OwnershipCounters.acquire layout.holders state.owned.holders state.owned.pool.cells.length) query = _
    rw [OwnershipCounters.acquiring_updates_exactly_one_count, counted.1 query]
    exact changed.symm
  · intro handle
    change OwnershipCounters.get layout.objects (CounterAcquire.acquireValue layout value state.owned.objects) handle = _
    rw [CounterAcquire.acquired_value_updates_exactly_its_strong_ownership, counted.2 handle]
    exact (new_binding_content_delta layout config state task place _ value true handle).symm

theorem exit_holder_delta {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : Frame) (rest : List Frame) (frames : (state.scopes task).frames = frame :: rest)
    (query : Loc) (aligned : Aligned config state) :
    holderCount state.owned.pool query = holderCount (prepareExit config task frame rest state).owned.pool query +
      if query = (state.scopes task).current frame.place then 1 else 0 := by
  have saved : (state.owned.pool.tasks task).saved =
      (state.scopes task).current .first :: (state.scopes task).current .second :: frame.cell :: rest.map Frame.cell := by
    rw [(aligned task).1, roots, frames, List.map_cons]
  have changed := root_change_counts_actual_occurrences state.owned.pool task
    (updateCurrent (state.scopes task) frame.place frame.cell .first ::
     updateCurrent (state.scopes task) frame.place frame.cell .second :: rest.map Frame.cell) query
  rw [saved] at changed
  change _ = holderCount (setRoots state.owned.pool task _) query + _
  rw [saved]
  cases place : frame.place <;>
    simp only [place, updated_current_lookup, reduceCtorEq, ↓reduceIte, OwnershipCounters.occurrences,
      List.drop_succ_cons, List.drop_zero] at changed ⊢ <;> omega

theorem exit_keeps_content_counts {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : Frame) (rest : List Frame) (handle : Handle) :
    CellPool.strongCount (prepareExit config task frame rest state).owned.pool handle = CellPool.strongCount state.owned.pool handle :=
  root_change_keeps_content_counts state.owned.pool task _ handle

theorem exit_keeps_alignment {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : Frame) (rest : List Frame) (frames : (state.scopes task).frames = frame :: rest)
    (before : Aligned config state) : Aligned config (prepareExit config task frame rest state) := by
  unfold prepareExit
  apply aligned_after_scope_update config state task _ _ before
  · simp only [setRoots, CellPool.commit, CellPool.payload, ↓reduceIte, roots]
    rw [(before task).1, roots, frames, List.map_cons]
    rfl
  · intro peer different
    simp only [setRoots, CellPool.commit, ite_eq_right different]
  · intro place
    by_cases same : place = frame.place
    · subst place
      simp only [resolve, HashScopes.restored_override_is_exact, updated_current_lookup, ↓reduceIte]
      exact (before task).2.2 frame (frames ▸ List.mem_cons_self)
    · have different : config.keys.key frame.place ≠ config.keys.key place := fun equal => same (config.keys.injective equal).symm
      simp only [resolve, HashScopes.restoring_keeps_other_override _ _ _ _ different,
        updated_current_lookup, ite_eq_right same]
      exact (before task).2.1 place
  · intro prior member
    exact (before task).2.2 prior (frames ▸ List.mem_cons_of_mem frame member)

theorem holder_count_positive_iff_held {size : Nat} (pool : CellPool.Pool size) (task : Fin size) (query : Loc) :
    0 < holderCount pool query ↔ query ∈ CellOwners.holders (CellPool.snapshot pool task) := by
  constructor
  · intro positive
    by_cases held : query ∈ CellOwners.holders (CellPool.snapshot pool task)
    · exact held
    · have zero := (holder_count_zero_iff_snapshot_has_no_holder pool task query).mpr held
      exact False.elim ((Nat.ne_of_gt positive) zero)
  · intro held
    apply Nat.pos_of_ne_zero
    intro zero
    exact (holder_count_zero_iff_snapshot_has_no_holder pool task query).mp zero held

theorem coherent_iff_positive_counts {size : Nat} (pool : CellPool.Pool size) (task : Fin size) :
    CellPool.Coherent pool ↔ ∀ query, (∃ value, CellOwners.lookup pool.cells query = some value) ↔ 0 < holderCount pool query := by
  constructor
  · intro well query
    exact (well query).trans ((CellPool.snapshot_holders_are_exactly_global_holders pool task query).symm.trans
      (holder_count_positive_iff_held pool task query).symm)
  · intro counts query
    exact (counts query).trans ((holder_count_positive_iff_held pool task query).trans
      (CellPool.snapshot_holders_are_exactly_global_holders pool task query))

theorem localization_preserves_cell_coherence {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (place : Place) (value : WeakSlots.Value)
    (aligned : Aligned config state) (well : CellPool.Coherent state.owned.pool) :
    CellPool.Coherent (prepareNew layout config task place ((state.scopes task).current place) value true state).owned.pool := by
  apply (coherent_iff_positive_counts _ task).mpr
  intro query
  have changed := new_binding_holder_delta layout config state task place value true query aligned
  simp only [↓reduceIte, Nat.add_zero] at changed
  change (∃ item, CellOwners.lookup (state.owned.pool.cells ++ [some value]) query = some item) ↔ _
  rw [CellOwners.lookup_append_new_cell]
  by_cases fresh : query = state.owned.pool.cells.length
  · simp only [fresh, ↓reduceIte] at changed ⊢
    exact ⟨fun _ => by omega, fun _ => ⟨value, rfl⟩⟩
  · rw [ite_eq_right fresh]
    simp only [ite_eq_right fresh, Nat.add_zero] at changed
    rw [changed]
    exact (coherent_iff_positive_counts state.owned.pool task).mp well query

theorem kernel_value_release_keeps_saved (value : WeakSlots.Value) (state : CellOwners.State) :
    (CellOwners.releaseValue value state).saved = state.saved := by
  cases value with
  | undef => rfl
  | text value => rfl
  | weak handle => rfl
  | strong handle => simp only [CellOwners.releaseValue]; split <;> rfl

theorem kernel_cell_release_keeps_saved (location : Loc) (state : CellOwners.State) :
    (CellOwners.releaseCell location state).saved = state.saved := by
  unfold CellOwners.releaseCell
  split
  · rfl
  · cases found : CellOwners.lookup state.cells location with
    | none => rfl
    | some value =>
        exact kernel_value_release_keeps_saved value { state with cells := state.cells.set location none }

theorem changed_saved_equal_preserves_alignment {size : Nat} (config : Config) (state : State size)
    (owned : CounterRelease.State size) (aligned : Aligned config state)
    (saved : ∀ task, (owned.pool.tasks task).saved = (state.owned.pool.tasks task).saved) :
    Aligned config { state with owned } := by
  intro task
  exact ⟨(saved task).trans (aligned task).1, (aligned task).2⟩

theorem counter_release_with_pending_topology {size : Nat} (layout : Layout)
    (state : CounterRelease.State size) (task : Fin size) (location : Loc) (value : WeakSlots.Value)
    (occupied : CellOwners.lookup state.pool.cells location = some value)
    (pending : PendingCell layout state location)
    (topology : CellOwners.PendingRelease location (CellPool.snapshot state.pool task)) :
    ∃ owned, releaseCell layout task location state = some owned ∧ Counted layout owned ∧
      (∀ peer, (owned.pool.tasks peer).saved = (state.pool.tasks peer).saved) ∧ CellPool.Coherent owned.pool ∧
      some owned.pool = scanReleaseCell task location state.pool := by
  obtain ⟨owned, executed, counted, projected⟩ := counter_cell_release_refines_scan layout task location state value occupied pending
  have kernel := scan_cell_release_is_kernel_projection state.pool task location value occupied
  have equal : owned.pool = CellPool.commit task (CellOwners.releaseCell location (CellPool.snapshot state.pool task)) state.pool :=
    Option.some.inj (projected.trans kernel)
  have saved : ∀ peer, (owned.pool.tasks peer).saved = (state.pool.tasks peer).saved := by
    intro peer
    rw [equal]
    by_cases same : peer = task
    · subst peer
      simp only [CellPool.commit, ↓reduceIte, CellPool.payload, kernel_cell_release_keeps_saved, CellPool.snapshot]
    · simp only [CellPool.commit, ite_eq_right same]
  have well : CellPool.Coherent owned.pool := by
    rw [equal]
    apply CellPool.committing_preserves_topology_from_cell_holders
    · exact CellOwners.releasing_last_cell_holder_restores_coherence location _ topology
    · exact (CellOwners.releasing_cell_keeps_peer_summaries location _).1
  exact ⟨owned, executed, counted, saved, well, projected⟩

theorem finishing_cell_release_preserves_invariants {size : Nat} (layout : Layout) (config : Config)
    (state : State size) (task : Fin size) (location : Loc) (value : WeakSlots.Value)
    (occupied : CellOwners.lookup state.owned.pool.cells location = some value)
    (pending : PendingCell layout state.owned location) (aligned : Aligned config state)
    (topology : CellOwners.PendingRelease location (CellPool.snapshot state.owned.pool task)) :
    ∃ owned, releaseCell layout task location state.owned = some owned ∧ Counted layout owned ∧
      Aligned config { state with owned } ∧ CellPool.Coherent owned.pool ∧
      some owned.pool = scanReleaseCell task location state.owned.pool := by
  obtain ⟨owned, executed, counted, saved, well, projected⟩ :=
    counter_release_with_pending_topology layout state.owned task location value occupied pending topology
  exact ⟨owned, executed, counted, changed_saved_equal_preserves_alignment config state owned aligned saved, well, projected⟩

theorem current_cell_is_occupied {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (place : Place) (aligned : Aligned config state) (well : CellPool.Coherent state.owned.pool) :
    ∃ value, CellOwners.lookup state.owned.pool.cells ((state.scopes task).current place) = some value := by
  apply (well _).mpr
  refine ⟨task, List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl ?_)))⟩
  rw [(aligned task).1]
  cases place
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

theorem exit_has_pending_topology {size : Nat} (config : Config) (state : State size) (task : Fin size)
    (frame : Frame) (rest : List Frame) (frames : (state.scopes task).frames = frame :: rest)
    (aligned : Aligned config state) (well : CellPool.Coherent state.owned.pool) :
    CellOwners.PendingRelease ((state.scopes task).current frame.place)
      (CellPool.snapshot (prepareExit config task frame rest state).owned.pool task) := by
  constructor
  · intro query held
    have positive := (holder_count_positive_iff_held _ task query).mpr held
    have delta := exit_holder_delta config state task frame rest frames query aligned
    have previous : 0 < holderCount state.owned.pool query := by omega
    exact (coherent_iff_positive_counts state.owned.pool task).mp well query |>.mpr previous
  · intro query occupied
    by_cases outgoing : query = (state.scopes task).current frame.place
    · exact Or.inr outgoing
    · apply Or.inl
      apply (holder_count_positive_iff_held _ task query).mp
      have previous := (coherent_iff_positive_counts state.owned.pool task).mp well query |>.mp occupied
      have delta := exit_holder_delta config state task frame rest frames query aligned
      simp only [ite_eq_right outgoing, Nat.add_zero] at delta
      rw [← delta]
      exact previous

theorem exit_restores_and_releases_exactly_one_holder {size : Nat} (layout : Layout) (config : Config)
    (state : State size) (task : Fin size) (frame : Frame) (rest : List Frame)
    (frames : (state.scopes task).frames = frame :: rest) (counted : Counted layout state.owned)
    (aligned : Aligned config state) (well : CellPool.Coherent state.owned.pool) :
    ∃ result, leave layout config task state = some result ∧ Counted layout result.owned ∧
      Aligned config result ∧ CellPool.Coherent result.owned.pool ∧
      some result.owned.pool = scanReleaseCell task ((state.scopes task).current frame.place)
        (prepareExit config task frame rest state).owned.pool := by
  let staged := prepareExit config task frame rest state
  have pending : PendingCell layout staged.owned ((state.scopes task).current frame.place) := by
    constructor
    · intro query
      rw [← exit_holder_delta config state task frame rest frames query aligned]
      exact counted.1 query
    · intro handle
      rw [exit_keeps_content_counts]
      exact counted.2 handle
  obtain ⟨value, occupied⟩ := current_cell_is_occupied config state task frame.place aligned well
  obtain ⟨owned, executed, accurate, alignedResult, wellResult, projected⟩ :=
    finishing_cell_release_preserves_invariants layout config staged task _ value occupied pending
      (exit_keeps_alignment config state task frame rest frames aligned)
      (exit_has_pending_topology config state task frame rest frames aligned well)
  refine ⟨{ staged with owned }, ?_, accurate, alignedResult, wellResult, projected⟩
  simp only [leave, frames, (aligned task).2.1 frame.place]
  change (releaseCell layout task ((state.scopes task).current frame.place) staged.owned).bind _ = _
  rw [executed]
  rfl

theorem rebind_has_pending_topology {size : Nat} (layout : Layout) (config : Config) (state : State size)
    (task : Fin size) (place : Place) (value : WeakSlots.Value)
    (aligned : Aligned config state) (well : CellPool.Coherent state.owned.pool) :
    CellOwners.PendingRelease ((state.scopes task).current place)
      (CellPool.snapshot (prepareNew layout config task place ((state.scopes task).current place) value false state).owned.pool task) := by
  constructor
  · intro query held
    have positive := (holder_count_positive_iff_held _ task query).mpr held
    have delta := new_binding_holder_delta layout config state task place value false query aligned
    change ∃ item, CellOwners.lookup (state.owned.pool.cells ++ [some value]) query = some item
    rw [CellOwners.lookup_append_new_cell]
    by_cases fresh : query = state.owned.pool.cells.length
    · rw [ite_eq_left fresh]; exact ⟨value, rfl⟩
    · rw [ite_eq_right fresh]
      simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right fresh, Nat.add_zero] at delta
      apply (coherent_iff_positive_counts state.owned.pool task).mp well query |>.mpr
      omega
  · intro query occupied
    by_cases outgoing : query = (state.scopes task).current place
    · exact Or.inr outgoing
    · apply Or.inl
      apply (holder_count_positive_iff_held _ task query).mp
      have delta := new_binding_holder_delta layout config state task place value false query aligned
      simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right outgoing, Nat.add_zero] at delta
      change (∃ item, CellOwners.lookup (state.owned.pool.cells ++ [some value]) query = some item) at occupied
      rw [CellOwners.lookup_append_new_cell] at occupied
      by_cases fresh : query = state.owned.pool.cells.length
      · simp only [ite_eq_left fresh] at delta
        omega
      · rw [ite_eq_right fresh] at occupied
        have previous := (coherent_iff_positive_counts state.owned.pool task).mp well query |>.mp occupied
        simp only [ite_eq_right fresh, Nat.add_zero] at delta
        rw [delta]
        exact previous

theorem rebind_installs_then_releases_old_binding {size : Nat} (layout : Layout) (config : Config)
    (state : State size) (task : Fin size) (place : Place) (value : WeakSlots.Value)
    (counted : Counted layout state.owned) (aligned : Aligned config state) (well : CellPool.Coherent state.owned.pool) :
    ∃ result, rebind layout config task place value state = some result ∧ Counted layout result.owned ∧
      Aligned config result ∧ CellPool.Coherent result.owned.pool ∧
      some result.owned.pool = scanReleaseCell task ((state.scopes task).current place)
        (prepareNew layout config task place ((state.scopes task).current place) value false state).owned.pool := by
  let staged := prepareNew layout config task place ((state.scopes task).current place) value false state
  have pending : PendingCell layout staged.owned ((state.scopes task).current place) := by
    constructor
    · intro query
      change OwnershipCounters.get layout.holders (OwnershipCounters.acquire layout.holders state.owned.holders state.owned.pool.cells.length) query = _
      rw [OwnershipCounters.acquiring_updates_exactly_one_count, counted.1 query]
      exact (new_binding_holder_delta layout config state task place value false query aligned).symm
    · intro handle
      change OwnershipCounters.get layout.objects (CounterAcquire.acquireValue layout value state.owned.objects) handle = _
      rw [CounterAcquire.acquired_value_updates_exactly_its_strong_ownership, counted.2 handle]
      exact (new_binding_content_delta layout config state task place _ value false handle).symm
  obtain ⟨old, occupied⟩ := current_cell_is_occupied config state task place aligned well
  have oldAfter : CellOwners.lookup staged.owned.pool.cells ((state.scopes task).current place) = some old := by
    change CellOwners.lookup (state.owned.pool.cells ++ [some value]) ((state.scopes task).current place) = _
    rw [CellOwners.lookup_append_new_cell]
    have inside := CellOwners.occupied_location_is_within_table _ _ _ occupied
    have different : (state.scopes task).current place ≠ state.owned.pool.cells.length := Nat.ne_of_lt inside
    rw [ite_eq_right different]
    exact occupied
  obtain ⟨owned, executed, accurate, alignedResult, wellResult, projected⟩ :=
    finishing_cell_release_preserves_invariants layout config staged task _ old oldAfter pending
      (new_binding_keeps_alignment layout config state task place value false aligned)
      (rebind_has_pending_topology layout config state task place value aligned well)
  refine ⟨{ staged with owned }, ?_, accurate, alignedResult, wellResult, projected⟩
  simp only [rebind, (aligned task).2.1 place]
  change (releaseCell layout task ((state.scopes task).current place) staged.owned).bind _ = _
  rw [executed]
  rfl

theorem localization_moves_old_binding_and_adds_fresh_cell {size : Nat} (layout : Layout) (config : Config)
    (state : State size) (task : Fin size) (place : Place) (value : WeakSlots.Value)
    (counted : Counted layout state.owned) (aligned : Aligned config state) (well : CellPool.Coherent state.owned.pool) :
    ∃ result, localize layout config task place value state = some result ∧ Counted layout result.owned ∧
      Aligned config result ∧ CellPool.Coherent result.owned.pool := by
  refine ⟨prepareNew layout config task place ((state.scopes task).current place) value true state, ?_,
    localization_keeps_exact_counters layout config state task place value counted aligned,
    new_binding_keeps_alignment layout config state task place value true aligned,
    localization_preserves_cell_coherence layout config state task place value aligned well⟩
  simp only [localize, (aligned task).2.1 place]
  rfl

theorem exit_restores_only_the_saved_raw_entry {size : Nat} (config : Config) (state : State size)
    (task : Fin size) (frame : Frame) (rest : List Frame) :
    Views.get ((prepareExit config task frame rest state).scopes task).view (config.keys.key frame.place) = frame.raw := by
  simp only [prepareExit, setScope, ↓reduceIte, HashScopes.restored_override_is_exact]

theorem exit_keeps_unrelated_current_override {size : Nat} (config : Config) (state : State size)
    (task : Fin size) (frame : Frame) (rest : List Frame) (other : Place) (different : frame.place ≠ other) :
    Views.get ((prepareExit config task frame rest state).scopes task).view (config.keys.key other) =
      Views.get (state.scopes task).view (config.keys.key other) := by
  have keys : config.keys.key frame.place ≠ config.keys.key other := fun equal => different (config.keys.injective equal)
  simp only [prepareExit, setScope, ↓reduceIte, HashScopes.restoring_keeps_other_override _ _ _ _ keys]

/-- These commands preserve the adapter-owned saved ledger. Raw scalar entry
and leave are deliberately unavailable, including on an empty element stack. -/
inductive Scalar where
  | capture (cell : Loc)
  | copyValue (cell : Loc)
  | write (cell : Loc) (value : WeakSlots.Value)
  | dropCapture
  | dropValue

def Scalar.action : Scalar → CellOwners.Action
  | .capture cell => .capture cell
  | .copyValue cell => .copyValue cell
  | .write cell value => .write cell value
  | .dropCapture => .dropCapture
  | .dropValue => .dropExternal

def delegate {size : Nat} (layout : Layout) (task : Fin size) (action : Scalar) (state : State size) : Option (State size) :=
  (CounterScopes.step layout task action.action state.owned).map fun owned => { state with owned }

theorem scalar_kernel_keeps_saved (action : Scalar) (before after : CellOwners.State)
    (executed : CellOwners.execute action.action before = some after) : after.saved = before.saved := by
  cases action with
  | capture cell =>
      cases found : CellOwners.lookup before.cells cell with
      | none => simp only [Scalar.action, CellOwners.execute, CellOwners.captureCell, found] at executed; cases executed
      | some value => simp only [Scalar.action, CellOwners.execute, CellOwners.captureCell, found, Option.some.injEq] at executed; subst after; rfl
  | copyValue cell =>
      cases found : CellOwners.lookup before.cells cell with
      | none => simp only [Scalar.action, CellOwners.execute, CellOwners.copyCellValue, found] at executed; cases executed
      | some value => simp only [Scalar.action, CellOwners.execute, CellOwners.copyCellValue, found, Option.some.injEq] at executed; subst after; rfl
  | write cell value =>
      cases found : CellOwners.lookup before.cells cell with
      | none => simp only [Scalar.action, CellOwners.execute, CellOwners.writeCell, found] at executed; cases executed
      | some old =>
          simp only [Scalar.action, CellOwners.execute, CellOwners.writeCell, found, Option.some.injEq] at executed
          subst after; exact kernel_value_release_keeps_saved old _
  | dropCapture =>
      cases captured : before.captured with
      | nil => simp only [Scalar.action, CellOwners.execute, CellOwners.dropCapture, captured] at executed; cases executed
      | cons cell rest =>
          simp only [Scalar.action, CellOwners.execute, CellOwners.dropCapture, captured, Option.some.injEq] at executed
          subst after; exact kernel_cell_release_keeps_saved cell _
  | dropValue =>
      cases external : before.external with
      | nil => simp only [Scalar.action, CellOwners.execute, CellOwners.dropExternal, external] at executed; cases executed
      | cons value rest =>
          simp only [Scalar.action, CellOwners.execute, CellOwners.dropExternal, external, Option.some.injEq] at executed
          subst after; exact kernel_value_release_keeps_saved value _

def Valid {size : Nat} (layout : Layout) (config : Config) (state : State size) : Prop :=
  Counted layout state.owned ∧ Aligned config state ∧ CellPool.Coherent state.owned.pool

theorem scalar_counter_step_preserves_ledger {size : Nat} (layout : Layout)
    (state owned : CounterRelease.State size) (task : Fin size) (action : Scalar)
    (counted : Counted layout state) (well : CellPool.Coherent state.pool)
    (completed : CounterScopes.step layout task action.action state = some owned) :
    Counted layout owned ∧ (∀ peer, (owned.pool.tasks peer).saved = (state.pool.tasks peer).saved) ∧ CellPool.Coherent owned.pool := by
  have refined := CounterScopes.every_scalar_step_refines_reference layout state task action.action counted well
  have projected : CellPool.executeAt task action.action state.pool = some owned.pool := by
    have same := refined.1; rw [completed, Option.map_some] at same; exact same.symm
  have saved : ∀ peer, (owned.pool.tasks peer).saved = (state.pool.tasks peer).saved := by
    intro peer
    cases kernel : CellOwners.execute action.action (CellPool.snapshot state.pool task) with
    | none => simp only [CellPool.executeAt, kernel, Option.map_none] at projected; cases projected
    | some next =>
        simp only [CellPool.executeAt, kernel, Option.map_some, Option.some.injEq] at projected
        rw [← projected]
        by_cases same : peer = task
        · subst peer
          simp only [CellPool.commit, CellPool.payload, ↓reduceIte]
          exact scalar_kernel_keeps_saved action _ next kernel
        · simp only [CellPool.commit, ite_eq_right same]
  exact ⟨refined.2 owned completed, saved,
    CellPool.actual_task_step_preserves_global_cell_ownership task action.action state.pool owned.pool well projected⟩

theorem delegate_keeps_all_invariants {size : Nat} (layout : Layout) (config : Config) (state result : State size)
    (task : Fin size) (action : Scalar) (valid : Valid layout config state)
    (executed : delegate layout task action state = some result) : Valid layout config result := by
  cases completed : CounterScopes.step layout task action.action state.owned with
  | none => simp only [delegate, completed, Option.map_none] at executed; cases executed
  | some owned =>
      simp only [delegate, completed, Option.map_some, Option.some.injEq] at executed
      subst result
      obtain ⟨counted, saved, well⟩ := scalar_counter_step_preserves_ledger layout state.owned owned task action valid.1 valid.2.2 completed
      exact ⟨counted, changed_saved_equal_preserves_alignment config state owned valid.2.1 saved, well⟩

inductive Action where
  | localize (place : Place) (value : WeakSlots.Value)
  | rebind (place : Place) (value : WeakSlots.Value)
  | leave
  | scalar (action : Scalar)

def step {size : Nat} (layout : Layout) (config : Config) (task : Fin size) : Action → State size → Option (State size)
  | .localize place value, state => localize layout config task place value state
  | .rebind place value, state => rebind layout config task place value state
  | .leave, state => leave layout config task state
  | .scalar action, state => delegate layout task action state

theorem actual_element_step_keeps_all_invariants {size : Nat} (layout : Layout) (config : Config)
    (state result : State size) (task : Fin size) (action : Action) (valid : Valid layout config state)
    (executed : step layout config task action state = some result) : Valid layout config result := by
  cases action with
  | localize place value =>
      obtain ⟨actual, completed, counted, aligned, well⟩ :=
        localization_moves_old_binding_and_adds_fresh_cell layout config state task place value valid.1 valid.2.1 valid.2.2
      rw [step, completed] at executed; cases executed; exact ⟨counted, aligned, well⟩
  | rebind place value =>
      obtain ⟨actual, completed, counted, aligned, well, projected⟩ :=
        rebind_installs_then_releases_old_binding layout config state task place value valid.1 valid.2.1 valid.2.2
      rw [step, completed] at executed; cases executed; exact ⟨counted, aligned, well⟩
  | leave =>
      cases frames : (state.scopes task).frames with
      | nil => simp only [step, leave, frames] at executed; cases executed
      | cons frame rest =>
          obtain ⟨actual, completed, counted, aligned, well, projected⟩ :=
            exit_restores_and_releases_exactly_one_holder layout config state task frame rest frames valid.1 valid.2.1 valid.2.2
          rw [step, completed] at executed; cases executed; exact ⟨counted, aligned, well⟩
  | scalar action => exact delegate_keeps_all_invariants layout config state result task action valid executed

def select {size : Nat} (task : Fin size) (state : State size) : State size :=
  { state with owned := CounterRelease.select task state.owned }

def run {size : Nat} : Layout → Config → List (Fin size × Action) → State size → Option (State size)
  | _, _, [], state => some state
  | layout, config, (task, action) :: rest, state =>
      (step layout config task action (select task state)).bind (run layout config rest)

theorem arbitrary_element_schedules_keep_view_alignment_and_exact_ownership {size : Nat} (layout : Layout)
    (config : Config) (actions : List (Fin size × Action)) (state result : State size)
    (valid : Valid layout config state) (executed : run layout config actions state = some result) :
    Valid layout config result := by
  induction actions generalizing state with
  | nil => cases executed; exact valid
  | cons action rest ih =>
      cases completed : step layout config action.1 action.2 (select action.1 state) with
      | none => simp only [run, completed, Option.bind_none] at executed; cases executed
      | some next =>
          simp only [run, completed, Option.bind_some] at executed
          have selectedValid : Valid layout config (select action.1 state) := valid
          exact ih next (actual_element_step_keeps_all_invariants layout config (select action.1 state) next action.1 action.2 selectedValid completed) executed

end PerlLocal.ElementOwners
