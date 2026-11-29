import PerlLocal.MixedLifetimeLaws
import PerlLocal.CellArenaLaws

/-! Incremental preservation for the joined executor. Finite task/owner folds
are proof inventories; native commands retain their maintained point counters. -/
namespace PerlLocal.MixedLifetimePreservation
open MixedLifetime

local instance finEquality {size : Nat} : BEq (Fin size) := ⟨fun left right => decide (left = right)⟩
local instance finEqualityReflexive {size : Nat} : ReflBEq (Fin size) where
  rfl := by intro identity; exact decide_eq_true rfl
local instance finEqualityLawful {size : Nat} : LawfulBEq (Fin size) where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right same; exact of_decide_eq_true same

theorem finite_measure_update {size : Nat} (before : Fin size → α) (focus : Fin size)
    (value : α) (measure : α → Nat) :
    ViewLifetime.total (fun peer => measure (if peer = focus then value else before peer)) + measure (before focus) =
      ViewLifetime.total (fun peer => measure (before peer)) + measure value := by
  have order := CellPool.erased_member_permutation (List.finRange size) focus (List.mem_finRange focus)
  have afterOrder := ViewLifetime.permuted_nat_sums_are_equal _ _
    (order.map (fun peer => measure (if peer = focus then value else before peer)))
  have beforeOrder := ViewLifetime.permuted_nat_sums_are_equal _ _ (order.map (fun peer => measure (before peer)))
  have peers : ((List.finRange size).erase focus).map (fun peer => measure (if peer = focus then value else before peer)) =
      ((List.finRange size).erase focus).map (fun peer => measure (before peer)) := by
    apply List.map_congr_left
    intro peer member
    have different := (CellPool.member_peer_ids focus peer).mp member
    simp only [ite_eq_right different]
  unfold ViewLifetime.total
  rw [afterOrder, beforeOrder]
  simp only [List.map_cons, List.sum_cons, ↓reduceIte]
  rw [peers]
  omega

theorem flattened_roots_are_the_sum_of_task_occurrences {size : Nat} (ids : List (Fin size))
    (tasks : Fin size → MixedLifetime.Task) (cell : Nat) :
    OwnershipCounters.occurrences cell (ids.flatMap fun who => (tasks who).roots) =
      (ids.map fun who => OwnershipCounters.occurrences cell (tasks who).roots).sum := by
  induction ids with
  | nil => rfl
  | cons who rest ih => simp only [List.flatMap_cons, CounterRelease.occurrences_append,
      List.map_cons, List.sum_cons, ih]

theorem task_update_holder_balance {size : Nat} (state : State size) (value : MixedLifetime.Task) (cell : Nat) :
    holders (setTask state value) cell + OwnershipCounters.occurrences cell (state.tasks state.selected).roots =
      holders state cell + OwnershipCounters.occurrences cell value.roots := by
  have delta := finite_measure_update state.tasks state.selected value
    (fun task => OwnershipCounters.occurrences cell task.roots)
  unfold holders roots
  simp only [CounterRelease.occurrences_append, flattened_roots_are_the_sum_of_task_occurrences]
  change _ + _ + _ = _ + _ + _
  unfold ViewLifetime.total at delta
  change _ + _ = _ + _ at delta
  dsimp only [setTask]
  omega

theorem task_update_object_balance {size : Nat} (cfg : Config) (state : State size) (value : MixedLifetime.Task) :
    owners cfg (setTask state value) +
      ((state.tasks state.selected).frameOwners + WeakSlots.count cfg.target (state.tasks state.selected).copies) =
    owners cfg state + (value.frameOwners + WeakSlots.count cfg.target value.copies) := by
  have delta := finite_measure_update state.tasks state.selected value
    (fun task => task.frameOwners + WeakSlots.count cfg.target task.copies)
  unfold owners
  dsimp only [setTask]
  omega

def prepareHash (state : State size) (fresh : Nat) : MixedLifetime.Task := {
  state.tasks state.selected with
  binding := fresh
  pending := .hash (state.tasks state.selected).binding :: (state.tasks state.selected).pending }

theorem hash_entry_moves_old_cell_without_a_referent_copy {size : Nat}
    (state : State size) (fresh cell : Nat) :
    holders (setTask state (prepareHash state fresh)) cell = holders state cell + if cell = fresh then 1 else 0 := by
  have balance := task_update_holder_balance state (prepareHash state fresh) cell
  have rootDelta : OwnershipCounters.occurrences cell (prepareHash state fresh).roots =
      OwnershipCounters.occurrences cell (state.tasks state.selected).roots + if cell = fresh then 1 else 0 := by
    simp only [MixedLifetime.Task.roots, prepareHash, List.map_cons, MixedLifetime.Frame.cell,
      CounterRelease.occurrences_append, OwnershipCounters.occurrences]
    omega
  rw [rootDelta] at balance
  omega

theorem hash_frame_adds_no_independent_target_hold {size : Nat} (cfg : Config)
    (state : State size) (fresh : Nat) : owners cfg (setTask state (prepareHash state fresh)) = owners cfg state := by
  have balance := task_update_object_balance cfg state (prepareHash state fresh)
  have frames : (prepareHash state fresh).frameOwners = (state.tasks state.selected).frameOwners := by
    simp only [MixedLifetime.Task.frameOwners, prepareHash, List.map_cons, List.sum_cons,
      MixedLifetime.Frame.arrayHold, Nat.zero_add]
  rw [frames] at balance
  change owners cfg (setTask state (prepareHash state fresh)) + _ = owners cfg state +
    ((state.tasks state.selected).frameOwners + WeakSlots.count cfg.target (state.tasks state.selected).copies) at balance
  omega

def acquiredObjects (value : WeakSlots.Value) (counter : OwnershipCounters.Table) : OwnershipCounters.Table :=
  match value with
  | .strong _ => OwnershipCounters.acquire TargetLifetime.encoding counter ()
  | _ => counter

theorem acquisition_changes_only_the_target_counter {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : acquireValue cfg value state = some after) :
    after = { state with objects := acquiredObjects value state.objects } := by
  cases value <;> simp only [acquireValue] at completed
  all_goals first
  | cases completed <;> rfl
  | (split at completed <;> first | (cases completed <;> rfl) | cases completed)

theorem fresh_cell_is_the_only_storage_publication {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : fresh cfg value state = some after) :
    after = { state with
      cells := state.cells ++ [some value]
      holders := OwnershipCounters.acquire cfg.keys state.holders state.cells.length
      objects := acquiredObjects value state.objects } := by
  unfold fresh at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨acquired, executed, same⟩
  cases same
  rw [acquisition_changes_only_the_target_counter cfg state acquired value executed]

theorem observing_parent_preserves_validity {size : Nat} (cfg : Config)
    (state after : State size) (valid : Valid cfg state)
    (completed : observeParent state = some after) : Valid cfg after := by
  unfold observeParent at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨value, _, completed⟩
  cases value <;> simp only at completed
  all_goals first
  | cases completed
  | (split at completed
     · cases completed
       exact ⟨valid.counted, valid.occupied, valid.objects, valid.live, valid.canonical,
         valid.depths, valid.views, valid.frameTargets, valid.admitted, valid.children, valid.separated⟩
     · cases completed)

theorem selecting_preserves_validity {size : Nat} (cfg : Config) (state : State size)
    (who : Fin size) (valid : Valid cfg state) : Valid cfg (select who state) := by
  exact ⟨valid.counted, valid.occupied, valid.objects, valid.live, valid.canonical,
    valid.depths, valid.views, valid.frameTargets, valid.admitted, valid.children, valid.separated⟩

theorem capturing_parent_preserves_full_ownership {size : Nat} (cfg : Config)
    (state after : State size) (valid : Valid cfg state)
    (completed : captureParent cfg state = some after) : Valid cfg after := by
  unfold captureParent at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨value, loaded, same⟩
  cases same
  let old := state.tasks state.selected
  let next : MixedLifetime.Task := { old with captured := old.binding :: old.captured }
  let result : State size := { setTask state next with
    holders := OwnershipCounters.acquire cfg.keys state.holders old.binding }
  change Valid cfg result
  have rootDelta : ∀ cell, holders result cell = holders state cell + if cell = old.binding then 1 else 0 := by
    intro cell
    have balance := task_update_holder_balance state next cell
    have changed : OwnershipCounters.occurrences cell next.roots =
        OwnershipCounters.occurrences cell old.roots + if cell = old.binding then 1 else 0 := by
      simp only [next, MixedLifetime.Task.roots, CounterRelease.occurrences_append,
        OwnershipCounters.occurrences]
      omega
    change holders result cell + OwnershipCounters.occurrences cell old.roots = _ at balance
    rw [changed] at balance
    omega
  have objectSame : owners cfg result = owners cfg state := by
    have balance := task_update_object_balance cfg state next
    change owners cfg result + _ = _ at balance
    change owners cfg result + (old.frameOwners + WeakSlots.count cfg.target old.copies) =
      owners cfg state + (old.frameOwners + WeakSlots.count cfg.target old.copies) at balance
    omega
  have pendingSame : ∀ who, (result.tasks who).pending = (state.tasks who).pending := by
    intro who
    by_cases same : who = state.selected
    · subst who; simp only [result, setTask, ↓reduceIte, next, old]
    · simp only [result, setTask, ite_eq_right same]
  have viewSame : ∀ who, (result.tasks who).view = (state.tasks who).view := by
    intro who
    by_cases same : who = state.selected
    · subst who; simp only [result, setTask, ↓reduceIte, next, old]
    · simp only [result, setTask, ite_eq_right same]
  have depthSame : ∀ who, (result.tasks who).arrayDepth = (state.tasks who).arrayDepth := by
    intro who
    by_cases same : who = state.selected
    · subst who; simp only [result, setTask, ↓reduceIte, next, old]
    · simp only [result, setTask, ite_eq_right same]
  have childrenSame : childCells result = childCells state := by
    unfold childCells
    change state.canonical.getD [] ++ _ = state.canonical.getD [] ++ _
    congr 1
    apply congrArg (fun f => (List.finRange size).flatMap f)
    funext who
    rw [viewSame, pendingSame]
  have parentSubset : ∀ cell, cell ∈ parentCells result → cell ∈ parentCells state := by
    intro cell member
    simp only [parentCells, List.mem_flatMap] at member ⊢
    rcases member with ⟨who, present, member⟩
    refine ⟨who, present, ?_⟩
    by_cases selected : who = state.selected
    · subst who
      simp only [result, setTask, ↓reduceIte] at member
      change cell ∈ next.binding :: (next.pending.filterMap _ ++ next.captured) at member
      change cell ∈ old.binding :: (old.pending.filterMap _ ++ old.captured)
      simp only [next, List.mem_cons, List.mem_append] at member ⊢
      rcases member with binding | middle | binding | tail
      · exact Or.inl binding
      · exact Or.inr (Or.inl middle)
      · exact Or.inl binding
      · exact Or.inr (Or.inr tail)
    · simpa only [result, setTask, ite_eq_right selected] using member
  change CellOwners.lookup state.cells old.binding = some value at loaded
  have oldPositive : 0 < OwnershipCounters.get cfg.keys state.holders old.binding := by
    have observedCell : (CellOwners.lookup state.cells old.binding).isSome = true := by rw [loaded]; rfl
    exact of_decide_eq_true ((valid.occupied old.binding).symm.trans observedCell)
  refine ⟨?_, ?_, ?_, ?_, valid.canonical, ?_, ?_, ?_, valid.admitted, ?_, ?_⟩
  · intro cell
    change OwnershipCounters.get cfg.keys (OwnershipCounters.acquire cfg.keys state.holders old.binding) cell = holders result cell
    rw [OwnershipCounters.acquiring_updates_exactly_one_count, valid.counted, rootDelta]
  · intro cell
    change (CellOwners.lookup state.cells cell).isSome =
      decide (0 < OwnershipCounters.get cfg.keys (OwnershipCounters.acquire cfg.keys state.holders old.binding) cell)
    rw [OwnershipCounters.acquiring_updates_exactly_one_count]
    by_cases same : cell = old.binding
    · subst cell
      rw [valid.occupied]
      simp only [↓reduceIte, decide_eq_true oldPositive, decide_eq_true (show 0 < OwnershipCounters.get cfg.keys state.holders old.binding + 1 by omega)]
    · rw [ite_eq_right same, Nat.add_zero]
      exact valid.occupied cell
  · change OwnershipCounters.get TargetLifetime.encoding state.objects () = owners cfg result
    rw [objectSame]; exact valid.objects
  · change state.registry cfg.target = decide (0 < owners cfg result)
    rw [objectSame]; exact valid.live
  · intro who
    change (result.tasks who).arrayDepth = (result.tasks who).frameOwners
    rw [depthSame]
    simpa only [MixedLifetime.Task.frameOwners, pendingSame] using valid.depths who
  · intro who
    change (result.tasks who).view.isSome = decide (0 < (result.tasks who).arrayDepth)
    rw [viewSame, depthSame]; exact valid.views who
  · intro who frame member
    change frame ∈ (result.tasks who).pending at member
    rw [pendingSame] at member
    exact valid.frameTargets who frame member
  · change (childCells result).all (fun cell => noStrongPayload (CellOwners.lookup state.cells cell)) = true
    rw [childrenSame]; exact valid.children
  · change (parentCells result).all (fun parent => (childCells result).all (fun child => decide (parent ≠ child))) = true
    rw [childrenSame]
    apply List.all_eq_true.mpr
    intro parent member
    exact List.all_eq_true.mp valid.separated parent (parentSubset parent member)


theorem acquired_counter_matches_incoming_strong_occurrence {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : acquireValue cfg value state = some after) :
    OwnershipCounters.get TargetLifetime.encoding after.objects () =
      OwnershipCounters.get TargetLifetime.encoding state.objects () + WeakSlots.owns cfg.target value := by
  cases value with
  | undef => cases completed; rfl
  | text text => cases completed; rfl
  | weak target => cases completed
  | strong target =>
      simp only [acquireValue] at completed
      split at completed
      · rename_i allowed
        cases completed
        rw [allowed.1]
        simp only [OwnershipCounters.acquiring_updates_exactly_one_count, WeakSlots.owns, ↓reduceIte]
      · cases completed

theorem fresh_counter_matches_its_actual_payload {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : fresh cfg value state = some after) :
    OwnershipCounters.get TargetLifetime.encoding after.objects () =
      OwnershipCounters.get TargetLifetime.encoding state.objects () + WeakSlots.owns cfg.target value := by
  unfold fresh at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨acquired, executed, same⟩
  cases same
  exact acquired_counter_matches_incoming_strong_occurrence cfg state acquired value executed

theorem entering_hash_has_one_actual_allocation {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : enterHash cfg value state = some after) :
    after = { setTask state (prepareHash state state.cells.length) with
      cells := state.cells ++ [some value]
      holders := OwnershipCounters.acquire cfg.keys state.holders state.cells.length
      objects := acquiredObjects value state.objects } := by
  unfold enterHash at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨old, _, allocated, executed, same⟩
  cases same
  rw [fresh_cell_is_the_only_storage_publication cfg state allocated value executed]
  rfl

theorem hash_entry_adds_only_the_new_payload_owner {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : enterHash cfg value state = some after) :
    owners cfg after = owners cfg state + WeakSlots.owns cfg.target value := by
  have result := entering_hash_has_one_actual_allocation cfg state after value completed
  rw [result]
  have unchanged := hash_frame_adds_no_independent_target_hold cfg state state.cells.length
  have extraSame : ViewLifetime.total (fun who =>
      ((setTask state (prepareHash state state.cells.length)).tasks who).frameOwners +
        WeakSlots.count cfg.target ((setTask state (prepareHash state state.cells.length)).tasks who).copies) =
      ViewLifetime.total (fun who => (state.tasks who).frameOwners + WeakSlots.count cfg.target (state.tasks who).copies) := by
    change CellOwners.cellCount cfg.target state.cells + _ = CellOwners.cellCount cfg.target state.cells + _ at unchanged
    omega
  unfold owners
  change CellOwners.cellCount cfg.target (state.cells ++ [some value]) + _ = _
  rw [CellOwners.table_count_append]
  simp only [CellOwners.cellCount]
  rw [extraSame]
  omega

theorem hash_entry_keeps_the_object_counter_exact {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (counted : OwnershipCounters.get TargetLifetime.encoding state.objects () = owners cfg state)
    (completed : enterHash cfg value state = some after) :
    OwnershipCounters.get TargetLifetime.encoding after.objects () = owners cfg after := by
  have inventory := hash_entry_adds_only_the_new_payload_owner cfg state after value completed
  unfold enterHash at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨old, _, allocated, executed, same⟩
  cases same
  have delta := fresh_counter_matches_its_actual_payload cfg state allocated value executed
  change OwnershipCounters.get TargetLifetime.encoding allocated.objects () = _
  rw [delta, counted]
  exact inventory.symm

theorem hash_entry_keeps_every_cell_holder_count_exact {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (counted : ∀ cell, OwnershipCounters.get cfg.keys state.holders cell = holders state cell)
    (completed : enterHash cfg value state = some after) :
    ∀ cell, OwnershipCounters.get cfg.keys after.holders cell = holders after cell := by
  have result := entering_hash_has_one_actual_allocation cfg state after value completed
  rw [result]
  intro cell
  change OwnershipCounters.get cfg.keys (OwnershipCounters.acquire cfg.keys state.holders state.cells.length) cell =
    holders (setTask state (prepareHash state state.cells.length)) cell
  rw [OwnershipCounters.acquiring_updates_exactly_one_count, counted,
    hash_entry_moves_old_cell_without_a_referent_copy]


theorem acquisition_requires_a_live_matching_target {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : acquireValue cfg value state = some after) :
    match value with
    | .strong target => target = cfg.target ∧ state.registry target = true
    | _ => True := by
  cases value <;> simp only [acquireValue] at completed
  all_goals first
  | trivial
  | (split at completed
     · assumption
     · cases completed)

theorem updated_task_keeps_a_field {size : Nat} (state : State size) (next : MixedLifetime.Task)
    (field : MixedLifetime.Task → α) (same : field next = field (state.tasks state.selected)) (who : Fin size) :
    field ((setTask state next).tasks who) = field (state.tasks who) := by
  by_cases selected : who = state.selected
  · subst who
    simp only [setTask, ↓reduceIte]
    exact same
  · simp only [setTask, ite_eq_right selected]

theorem hash_entry_keeps_child_role_inventory {size : Nat} (state : State size) (fresh : Nat) :
    childCells (setTask state (prepareHash state fresh)) = childCells state := by
  unfold childCells
  congr 1
  apply congrArg (fun f => (List.finRange size).flatMap f)
  funext who
  have field := updated_task_keeps_a_field state (prepareHash state fresh)
    (fun task => task.view.getD [] ++ task.pending.filterMap (fun frame =>
      match frame with | .hash _ => none | .array _ _ previous => some previous))
    (by simp only [prepareHash, List.filterMap_cons]) who
  exact field

theorem hash_entry_adds_no_parent_capability_except_fresh {size : Nat} (state : State size)
    (fresh cell : Nat) (member : cell ∈ parentCells (setTask state (prepareHash state fresh))) :
    cell = fresh ∨ cell ∈ parentCells state := by
  simp only [parentCells, List.mem_flatMap] at member
  rcases member with ⟨who, present, member⟩
  by_cases selected : who = state.selected
  · subst who
    simp only [setTask, ↓reduceIte] at member
    let old := state.tasks state.selected
    let prior := old.pending.filterMap (fun frame => match frame with
      | .hash previous => some previous | .array _ _ _ => none)
    change cell ∈ fresh :: old.binding :: (prior ++ old.captured) at member
    simp only [List.mem_cons, List.mem_append] at member
    rcases member with new | old | rest | alias
    · exact Or.inl new
    · exact Or.inr (List.mem_flatMap.mpr ⟨state.selected, present, List.mem_cons.mpr (Or.inl old)⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨state.selected, present,
        List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl rest)))⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨state.selected, present,
        List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr alias)))⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨who, present,
      by simpa only [setTask, ite_eq_right selected] using member⟩)

theorem admitted_child_has_an_occupied_payload {size : Nat} (cfg : Config)
    (state : State size) (valid : Valid cfg state) (cell : Nat) (member : cell ∈ childCells state) :
    ∃ value, CellOwners.lookup state.cells cell = some value := by
  have plain := List.all_eq_true.mp valid.children cell member
  cases occupied : CellOwners.lookup state.cells cell with
  | none => simp only [occupied, noStrongPayload, Bool.false_eq_true] at plain
  | some value => exact ⟨value, rfl⟩

theorem fresh_location_is_not_an_old_child {size : Nat} (cfg : Config)
    (state : State size) (valid : Valid cfg state) : state.cells.length ∉ childCells state := by
  intro member
  rcases admitted_child_has_an_occupied_payload cfg state valid state.cells.length member with ⟨value, occupied⟩
  have inside := CellOwners.occupied_location_is_within_table state.cells state.cells.length value occupied
  exact Nat.lt_irrefl _ inside


theorem hash_entry_requires_live_strong_rhs {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : enterHash cfg value state = some after) :
    match value with
    | .strong target => target = cfg.target ∧ state.registry target = true
    | _ => True := by
  unfold enterHash at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨old, _, allocated, freshened, _⟩
  unfold fresh at freshened
  simp only [Bind.bind, Option.bind_eq_some_iff] at freshened
  rcases freshened with ⟨acquired, executed, _⟩
  have permitted := acquisition_requires_a_live_matching_target cfg state acquired value executed
  cases value <;> exact permitted

theorem hash_entry_preserves_full_ownership {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value) (valid : Valid cfg state)
    (completed : enterHash cfg value state = some after) : Valid cfg after := by
  have counters := hash_entry_keeps_every_cell_holder_count_exact cfg state after value valid.counted completed
  have objects := hash_entry_keeps_the_object_counter_exact cfg state after value valid.objects completed
  have inventory := hash_entry_adds_only_the_new_payload_owner cfg state after value completed
  have permitted := hash_entry_requires_live_strong_rhs cfg state after value completed
  have resultEq := entering_hash_has_one_actual_allocation cfg state after value completed
  subst after
  let next := prepareHash state state.cells.length
  let result : State size := { setTask state next with
    cells := state.cells ++ [some value]
    holders := OwnershipCounters.acquire cfg.keys state.holders state.cells.length
    objects := acquiredObjects value state.objects }
  change Valid cfg result
  change owners cfg result = owners cfg state + WeakSlots.owns cfg.target value at inventory
  have childrenSame : childCells result = childCells state := hash_entry_keeps_child_role_inventory state _
  have depthSame := updated_task_keeps_a_field state next (·.arrayDepth) rfl
  have viewSame := updated_task_keeps_a_field state next (·.view) rfl
  have frameOwnersSame := updated_task_keeps_a_field state next (·.frameOwners)
    (by simp only [next, prepareHash, MixedLifetime.Task.frameOwners, List.map_cons, List.sum_cons,
      MixedLifetime.Frame.arrayHold, Nat.zero_add])
  have absent : CellOwners.lookup state.cells state.cells.length = none := by
    simp only [CellOwners.lookup, List.getElem?_eq_none (Nat.le_refl _), Option.join_none]
  have zero : OwnershipCounters.get cfg.keys state.holders state.cells.length = 0 := by
    have notPositive : ¬ 0 < OwnershipCounters.get cfg.keys state.holders state.cells.length :=
      of_decide_eq_false ((valid.occupied state.cells.length).symm.trans (by rw [absent]; rfl))
    omega
  refine ⟨counters, ?_, objects, ?_, valid.canonical, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cell
    change (CellOwners.lookup (state.cells ++ [some value]) cell).isSome =
      decide (0 < OwnershipCounters.get cfg.keys (OwnershipCounters.acquire cfg.keys state.holders state.cells.length) cell)
    rw [CellOwners.lookup_append_new_cell, OwnershipCounters.acquiring_updates_exactly_one_count]
    by_cases same : cell = state.cells.length
    · subst cell; rw [ite_eq_left rfl, ite_eq_left rfl, zero]; rfl
    · rw [ite_eq_right same, ite_eq_right same, Nat.add_zero]; exact valid.occupied cell
  · change state.registry cfg.target = decide (0 < owners cfg result)
    cases value with
    | undef | text _ | weak _ =>
        simp only [WeakSlots.owns, Nat.add_zero] at inventory
        rw [inventory]; exact valid.live
    | strong target =>
        have live : state.registry cfg.target = true := by rw [← permitted.1]; exact permitted.2
        have positive : 0 < owners cfg state := of_decide_eq_true (valid.live.symm.trans live)
        have afterPositive : 0 < owners cfg result := by rw [inventory]; omega
        exact live.trans (decide_eq_true afterPositive).symm
  · intro who
    change ((setTask state next).tasks who).arrayDepth = ((setTask state next).tasks who).frameOwners
    rw [depthSame who, frameOwnersSame who]; exact valid.depths who
  · intro who
    change ((setTask state next).tasks who).view.isSome = decide (0 < ((setTask state next).tasks who).arrayDepth)
    rw [viewSame who, depthSame who]; exact valid.views who
  · intro who frame member
    change frame ∈ ((setTask state next).tasks who).pending at member
    by_cases selected : who = state.selected
    · subst who
      simp only [setTask, ↓reduceIte] at member
      change frame ∈ .hash (state.tasks state.selected).binding :: (state.tasks state.selected).pending at member
      rcases List.mem_cons.mp member with same | member
      · subst frame; trivial
      · exact valid.frameTargets state.selected frame member
    · simp only [setTask, ite_eq_right selected] at member
      exact valid.frameTargets who frame member
  · change (state.cells ++ [some value]).all _ = true
    rw [List.all_append, valid.admitted]
    cases value with
    | strong target => simp only [List.all_cons, List.all_nil, permitted.1, decide_true, Bool.and_self]
    | undef | text _ | weak _ => rfl
  · change (childCells result).all (fun cell => noStrongPayload (CellOwners.lookup (state.cells ++ [some value]) cell)) = true
    rw [childrenSame]
    apply List.all_eq_true.mpr
    intro child member
    have different : child ≠ state.cells.length := by
      intro same
      subst child
      exact fresh_location_is_not_an_old_child cfg state valid member
    rw [CellOwners.lookup_append_new_cell, ite_eq_right different]
    exact List.all_eq_true.mp valid.children child member
  · change (parentCells result).all (fun parent => (childCells result).all (fun child => decide (parent ≠ child))) = true
    rw [childrenSame]
    apply List.all_eq_true.mpr
    intro parent member
    change parent ∈ parentCells (setTask state (prepareHash state state.cells.length)) at member
    rcases hash_entry_adds_no_parent_capability_except_fresh state state.cells.length parent member with same | previous
    · subst parent
      apply List.all_eq_true.mpr
      intro child childMember
      apply decide_eq_true
      intro same
      rw [← same] at childMember
      exact fresh_location_is_not_an_old_child cfg state valid childMember
    · exact List.all_eq_true.mp valid.separated parent previous


theorem actual_detachment_keeps_occupancy_and_exact_delta {size : Nat} (cfg : Config)
    (state after : State size) (cell : Nat) (old : Option WeakSlots.Value)
    (valid : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (completed : detach cfg cell state = some (after, old)) :
    CellArenaLaws.Coherent cfg.keys after.cells after.holders ∧
    (∀ query, OwnershipCounters.get cfg.keys after.holders query +
      (if query = cell then 1 else 0) = OwnershipCounters.get cfg.keys state.holders query) ∧
    (∀ target, CellOwners.cellCount target state.cells = CellOwners.cellCount target after.cells +
      CellArenaLaws.detachedOwner target old) := by
  unfold detach at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨result, executed, same⟩
  cases same
  refine ⟨CellArenaLaws.successful_release_preserves_occupancy cfg.keys state.holders state.cells cell result valid executed,
    HolderDetach.successful_detachment_decrements_only_its_cell cfg.keys state.holders cell state.cells CellOwners.lookup
      (fun storage location => storage.set location none) result executed,
    ?_⟩
  intro target
  have native := CellArenaLaws.detached_payload_accounts_for_the_only_removed_owner cfg.keys state.holders state.cells cell result target executed
  exact native

theorem plain_release_preserves_occupancy_and_referent_owners {size : Nat} (cfg : Config)
    (state after : State size) (cell : Nat)
    (valid : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (completed : releasePlainCell cfg cell state = some after) :
    CellArenaLaws.Coherent cfg.keys after.cells after.holders ∧
    (∀ query, OwnershipCounters.get cfg.keys after.holders query +
      (if query = cell then 1 else 0) = OwnershipCounters.get cfg.keys state.holders query) ∧
    (∀ target, CellOwners.cellCount target after.cells = CellOwners.cellCount target state.cells) := by
  unfold releasePlainCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨next, old⟩, executed, completed⟩
  have safe := actual_detachment_keeps_occupancy_and_exact_delta cfg state next cell old valid executed
  cases old with
  | none =>
      cases completed
      exact ⟨safe.1, safe.2.1, fun target => by simpa only [CellArenaLaws.detachedOwner, Nat.add_zero] using (safe.2.2 target).symm⟩
  | some value =>
      cases value with
      | strong target => cases completed
      | undef | text _ | weak _ =>
          cases completed
          refine ⟨safe.1, safe.2.1, ?_⟩
          intro target
          simpa only [CellArenaLaws.detachedOwner, WeakSlots.owns, Nat.add_zero] using (safe.2.2 target).symm

theorem plain_batch_preserves_occupancy_counts_and_owners {size : Nat} (cfg : Config)
    (cells : List Nat) (state after : State size)
    (valid : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (completed : releasePlainMany cfg cells state = some after) :
    CellArenaLaws.Coherent cfg.keys after.cells after.holders ∧
    (∀ query, OwnershipCounters.get cfg.keys after.holders query + OwnershipCounters.occurrences query cells =
      OwnershipCounters.get cfg.keys state.holders query) ∧
    (∀ target, CellOwners.cellCount target after.cells = CellOwners.cellCount target state.cells) := by
  induction cells generalizing state with
  | nil => cases completed; exact ⟨valid, fun _ => Nat.add_zero _, fun _ => rfl⟩
  | cons cell rest ih =>
      simp only [releasePlainMany, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, released, completed⟩
      have first := plain_release_preserves_occupancy_and_referent_owners cfg state next cell valid released
      have tail := ih next first.1 completed
      refine ⟨tail.1, ?_, fun target => (tail.2.2 target).trans (first.2.2 target)⟩
      intro query
      have one := first.2.1 query
      have later := tail.2.1 query
      simp only [OwnershipCounters.occurrences]
      omega


end PerlLocal.MixedLifetimePreservation
