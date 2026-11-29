import PerlLocal.MixedLifetimeWrites

/-! Array entry transfers a positional holder to a saved frame. First privateCells
admission attaches the actual source inventory, not a new referent copy. -/
namespace PerlLocal.MixedLifetimeArrayEntry
open MixedLifetime MixedLifetimePreservation MixedLifetimeRelease MixedLifetimeScopes

local instance natEquality : BEq Nat := ⟨fun left right => decide (left = right)⟩
local instance natEqualityReflexive : ReflBEq Nat where
  rfl := by intro value; exact decide_eq_true rfl
local instance natEqualityLawful : LawfulBEq Nat where
  rfl := by intro value; exact decide_eq_true rfl
  eq_of_beq := by intro left right same; exact of_decide_eq_true same

def prepare (cfg : Config) (state : State size) (cells : List Nat) (index previous : Nat)
    (selector : ArrayLocal.Selector) : MixedLifetime.Task := {
  state.tasks state.selected with
  view := some (ArrayLocal.replace cells index state.cells.length)
  pending := .array cfg.target selector previous :: (state.tasks state.selected).pending
  arrayDepth := (state.tasks state.selected).arrayDepth + 1 }

theorem attach_changes_only_holder_table {size : Nat} (cfg : Config)
    (cells : List Nat) (state : State size) :
    ∃ table, attach cfg cells state = { state with holders := table } := by
  induction cells generalizing state with
  | nil => exact ⟨state.holders, rfl⟩
  | cons cell rest ih =>
      rcases ih { state with holders := OwnershipCounters.acquire cfg.keys state.holders cell } with ⟨table, same⟩
      exact ⟨table, same⟩

theorem attaching_counts_actual_positions {size : Nat} (cfg : Config)
    (cells : List Nat) (state : State size) (query : Nat) :
    OwnershipCounters.get cfg.keys (attach cfg cells state).holders query =
      OwnershipCounters.get cfg.keys state.holders query + OwnershipCounters.occurrences query cells := by
  induction cells generalizing state with
  | nil => exact (Nat.add_zero _).symm
  | cons cell rest ih =>
      simp only [attach, ih, OwnershipCounters.acquiring_updates_exactly_one_count, OwnershipCounters.occurrences]
      omega

theorem source_shape_is_an_existing_child_inventory {size : Nat} (state : State size)
    (cells : List Nat) (source : shape state state.selected = some cells)
    (cell : Nat) (member : cell ∈ cells) : cell ∈ childCells state := by
  unfold shape at source
  cases view : (state.tasks state.selected).view with
  | none =>
      rw [view] at source
      unfold childCells
      apply List.mem_append.mpr
      exact Or.inl (by change state.canonical = some cells at source; rw [source]; exact member)
  | some privateCells =>
      rw [view] at source
      cases source
      unfold childCells
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨state.selected, List.mem_finRange _, List.mem_append.mpr (Or.inl (by rw [view]; exact member))⟩))

theorem entry_transfers_displaced_position_into_saved_frame {size : Nat} (cfg : Config)
    (state : State size) (cells : List Nat) (index previous query : Nat) (selector : ArrayLocal.Selector)
    (source : shape state state.selected = some cells)
    (loaded : ArrayLocal.getAt cells index = some previous) :
    holders (setTask state (prepare cfg state cells index previous selector)) query = holders state query +
      (if (state.tasks state.selected).view.isSome then 0 else OwnershipCounters.occurrences query cells) +
      if query = state.cells.length then 1 else 0 := by
  have balance := task_update_holder_balance state (prepare cfg state cells index previous selector) query
  have replaced := ArrayOwners.replacing_counts_exactly_the_displaced_occurrence cells index previous state.cells.length query loaded
  have delta : OwnershipCounters.occurrences query (prepare cfg state cells index previous selector).roots +
      OwnershipCounters.occurrences query ((state.tasks state.selected).view.getD []) =
      OwnershipCounters.occurrences query (state.tasks state.selected).roots +
        OwnershipCounters.occurrences query cells + if query = state.cells.length then 1 else 0 := by
    simp only [MixedLifetime.Task.roots, prepare, Option.getD_some, List.map_cons,
      MixedLifetime.Frame.cell, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
    omega
  cases view : (state.tasks state.selected).view with
  | none =>
      simp only [view, Option.getD_none, OwnershipCounters.occurrences, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at delta ⊢
      omega
  | some privateCells =>
      have same : cells = privateCells := by simpa only [shape, view, Option.some.injEq] using source.symm
      subst cells
      simp only [view, Option.getD_some, Option.isSome_some, ↓reduceIte] at delta ⊢
      omega

theorem array_frame_adds_exactly_one_target_owner {size : Nat} (cfg : Config)
    (state : State size) (cells : List Nat) (index previous : Nat) (selector : ArrayLocal.Selector) :
    owners cfg (setTask state (prepare cfg state cells index previous selector)) = owners cfg state + 1 := by
  have balance := task_update_object_balance cfg state (prepare cfg state cells index previous selector)
  have frames : (prepare cfg state cells index previous selector).frameOwners = (state.tasks state.selected).frameOwners + 1 := by
    simp only [prepare, MixedLifetime.Task.frameOwners, List.map_cons, List.sum_cons, MixedLifetime.Frame.arrayHold]; omega
  rw [frames] at balance
  change owners cfg (setTask state (prepare cfg state cells index previous selector)) + _ = owners cfg state + ((state.tasks state.selected).frameOwners + 1 + WeakSlots.count cfg.target (state.tasks state.selected).copies) at balance
  omega


def admitted {size : Nat} (cfg : Config) (state : State size) (cells : List Nat) : State size :=
  if (state.tasks state.selected).view.isSome then state else attach cfg cells state

def installed {size : Nat} (cfg : Config) (state : State size) (cells : List Nat)
    (index previous : Nat) (selector : ArrayLocal.Selector) (text : String) : State size :=
  { setTask state (prepare cfg state cells index previous selector) with
    cells := state.cells ++ [some (.text text)]
    holders := OwnershipCounters.acquire cfg.keys (admitted cfg state cells).holders state.cells.length
    objects := OwnershipCounters.acquire TargetLifetime.encoding state.objects () }

theorem admission_changes_only_holder_table {size : Nat} (cfg : Config)
    (state : State size) (cells : List Nat) :
    ∃ table, admitted cfg state cells = { state with holders := table } := by
  unfold admitted
  split
  · exact ⟨state.holders, rfl⟩
  · exact attach_changes_only_holder_table cfg cells state

theorem actual_entry_has_one_frame_and_one_fresh_cell {size : Nat} (cfg : Config)
    (state after : State size) (selector : ArrayLocal.Selector) (text : String)
    (completed : enterArray cfg selector text state = some after) :
    ∃ cells index previous, shape state state.selected = some cells ∧
      ArrayLocal.getAt cells index = some previous ∧
      after = installed cfg state cells index previous selector text ∧ state.registry cfg.target = true ∧
      ArrayLocal.resolveIndex selector cells.length = some index := by
  unfold enterArray at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨value, _, completed⟩
  cases value <;> simp only at completed
  all_goals first
  | cases completed
  | skip
  split at completed
  · rename_i allowed
    simp only [Option.bind_eq_some_iff] at completed
    rcases completed with ⟨cells, source, index, resolved, previous, loaded, acquired, acquisition, allocated, freshened, same⟩
    cases same
    rw [allowed.1] at acquisition
    have acquiredEq := acquisition_changes_only_the_target_counter cfg (admitted cfg state cells) acquired (.strong cfg.target) acquisition
    rw [fresh_cell_is_the_only_storage_publication cfg acquired allocated (.text text) freshened, acquiredEq]
    rcases admission_changes_only_holder_table cfg state cells with ⟨table, tableEq⟩
    refine ⟨cells, index, previous, source, loaded, ?_, ?_, resolved⟩
    · unfold installed
      rw [tableEq, allowed.1]
      rfl
    · rw [← allowed.1]; exact allowed.2
  · cases completed

theorem admission_has_exact_holder_delta {size : Nat} (cfg : Config)
    (state : State size) (cells : List Nat) (query : Nat) :
    OwnershipCounters.get cfg.keys (admitted cfg state cells).holders query =
      OwnershipCounters.get cfg.keys state.holders query +
        if (state.tasks state.selected).view.isSome then 0 else OwnershipCounters.occurrences query cells := by
  unfold admitted
  split
  · exact (Nat.add_zero _).symm
  · exact attaching_counts_actual_positions cfg cells state query

theorem admitted_source_keeps_occupancy {size : Nat} (cfg : Config) (state : State size)
    (cells : List Nat) (valid : Valid cfg state) (source : shape state state.selected = some cells) :
    CellArenaLaws.Coherent cfg.keys state.cells (admitted cfg state cells).holders := by
  intro query
  rw [admission_has_exact_holder_delta]
  by_cases hasView : (state.tasks state.selected).view.isSome = true
  · rw [ite_eq_left hasView, Nat.add_zero]; exact valid.occupied query
  · rw [ite_eq_right hasView]
    by_cases member : query ∈ cells
    · rcases admitted_child_has_an_occupied_payload cfg state valid query
        (source_shape_is_an_existing_child_inventory state cells source query member) with ⟨value, loaded⟩
      have positive : 0 < OwnershipCounters.get cfg.keys state.holders query :=
        of_decide_eq_true ((valid.occupied query).symm.trans (by rw [loaded]; rfl))
      rw [loaded]
      have afterPositive : 0 < OwnershipCounters.get cfg.keys state.holders query + OwnershipCounters.occurrences query cells := by omega
      exact (decide_eq_true afterPositive).symm
    · rw [(OwnershipCounters.occurrences_zero_iff_absent query cells).mpr member, Nat.add_zero]
      exact valid.occupied query


theorem replacement_has_only_old_or_new_members (cells : List Nat) (index fresh cell : Nat)
    (member : cell ∈ ArrayLocal.replace cells index fresh) : cell = fresh ∨ cell ∈ cells := by
  induction cells generalizing index with
  | nil => cases member
  | cons head rest ih =>
      cases index with
      | zero =>
          rcases List.mem_cons.mp member with same | old
          · exact Or.inl same
          · exact Or.inr (List.mem_cons_of_mem _ old)
      | succ index =>
          rcases List.mem_cons.mp member with same | tail
          · exact Or.inr (List.mem_cons.mpr (Or.inl same))
          · rcases ih index tail with same | old
            · exact Or.inl same
            · exact Or.inr (List.mem_cons_of_mem _ old)

theorem entry_keeps_parent_capabilities {size : Nat} (cfg : Config) (state : State size)
    (cells : List Nat) (index previous : Nat) (selector : ArrayLocal.Selector) :
    parentCells (setTask state (prepare cfg state cells index previous selector)) = parentCells state := by
  unfold parentCells
  apply congrArg (fun f => (List.finRange size).flatMap f)
  funext who
  exact updated_task_keeps_a_field state (prepare cfg state cells index previous selector)
    (fun task => task.binding :: (task.pending.filterMap (fun frame => match frame with
      | .hash previous => some previous | .array _ _ _ => none) ++ task.captured))
    (by simp only [prepare, List.filterMap_cons]) who

theorem entry_adds_no_child_capability_except_fresh {size : Nat} (cfg : Config) (state : State size)
    (cells : List Nat) (index previous : Nat) (selector : ArrayLocal.Selector)
    (source : shape state state.selected = some cells) (loaded : ArrayLocal.getAt cells index = some previous)
    (cell : Nat) (member : cell ∈ childCells (setTask state (prepare cfg state cells index previous selector))) :
    cell = state.cells.length ∨ cell ∈ childCells state := by
  simp only [childCells, List.mem_append, List.mem_flatMap] at member
  rcases member with canonical | ⟨who, present, member⟩
  · exact Or.inr (List.mem_append.mpr (Or.inl canonical))
  · by_cases selected : who = state.selected
    · subst who
      simp only [setTask, ↓reduceIte, prepare, Option.getD_some, List.filterMap_cons, List.mem_cons] at member
      rcases member with position | saved | rest
      · rcases replacement_has_only_old_or_new_members cells index state.cells.length cell position with new | old
        · exact Or.inl new
        · exact Or.inr (source_shape_is_an_existing_child_inventory state cells source cell old)
      · subst cell
        exact Or.inr (source_shape_is_an_existing_child_inventory state cells source previous
          (MixedLifetimeWrites.loaded_register_is_an_actual_member cells index previous loaded))
      · exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨state.selected, present, List.mem_append.mpr (Or.inr rest)⟩)))
    · simp only [setTask, ite_eq_right selected] at member
      exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨who, present, List.mem_append.mpr member⟩)))

theorem hash_saved_cell_is_a_real_frame_root (frames : List MixedLifetime.Frame) (cell : Nat)
    (member : cell ∈ frames.filterMap (fun frame => match frame with
      | .hash previous => some previous | .array _ _ _ => none)) : cell ∈ frames.map MixedLifetime.Frame.cell := by
  induction frames with
  | nil => cases member
  | cons frame rest ih =>
      cases frame with
      | hash previous =>
          rcases List.mem_cons.mp member with same | tail
          · subst cell; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih tail)
      | array target selector previous => exact List.mem_cons_of_mem _ (ih member)

theorem parent_role_is_a_retained_cell_root {size : Nat} (state : State size) (cell : Nat)
    (member : cell ∈ parentCells state) : cell ∈ roots state := by
  simp only [parentCells, List.mem_flatMap, List.mem_cons, List.mem_append] at member
  rcases member with ⟨who, present, member⟩
  unfold roots
  apply List.mem_append.mpr
  refine Or.inr (List.mem_flatMap.mpr ⟨who, present, ?_⟩)
  simp only [MixedLifetime.Task.roots, List.mem_cons, List.mem_append]
  rcases member with binding | saved | captured
  · exact Or.inl binding
  · exact Or.inr (Or.inl (Or.inr (hash_saved_cell_is_a_real_frame_root _ cell saved)))
  · exact Or.inr (Or.inr captured)

theorem fresh_location_is_not_an_old_parent {size : Nat} (cfg : Config)
    (state : State size) (valid : Valid cfg state) : state.cells.length ∉ parentCells state := by
  intro member
  have boundary : Boundary cfg state := ⟨valid.counted, valid.occupied, valid.objects, valid.live, valid.canonical⟩
  rcases retained_root_has_an_actual_payload cfg state boundary state.cells.length
    (parent_role_is_a_retained_cell_root state _ member) with ⟨value, loaded⟩
  have bound := CellOwners.occupied_location_is_within_table state.cells state.cells.length value loaded
  exact Nat.lt_irrefl _ bound


theorem array_entry_preserves_full_ownership {size : Nat} (cfg : Config)
    (state after : State size) (selector : ArrayLocal.Selector) (text : String)
    (valid : Valid cfg state) (completed : enterArray cfg selector text state = some after) : Valid cfg after := by
  rcases actual_entry_has_one_frame_and_one_fresh_cell cfg state after selector text completed with
    ⟨cells, index, previous, source, loaded, resultEq, alive, _⟩
  subst after
  let next := prepare cfg state cells index previous selector
  let result := installed cfg state cells index previous selector text
  change Valid cfg result
  have rootDelta := fun query => entry_transfers_displaced_position_into_saved_frame cfg state cells index previous query selector source loaded
  have ownDelta : owners cfg result = owners cfg state + 1 := by
    have changed := array_frame_adds_exactly_one_target_owner cfg state cells index previous selector
    have plain : CellOwners.cellCount cfg.target (state.cells ++ [some (.text text)]) = CellOwners.cellCount cfg.target state.cells := by
      rw [CellOwners.table_count_append]; simp only [CellOwners.cellCount, WeakSlots.owns, Nat.add_zero]
    change CellOwners.cellCount cfg.target (state.cells ++ [some (.text text)]) + ViewLifetime.total (fun who => ((setTask state next).tasks who).frameOwners + WeakSlots.count cfg.target ((setTask state next).tasks who).copies) = owners cfg state + 1
    rw [plain]
    exact changed
  have admittedMemory := admitted_source_keeps_occupancy cfg state cells valid source
  have absent : CellOwners.lookup state.cells state.cells.length = none := by
    simp only [CellOwners.lookup, List.getElem?_eq_none (Nat.le_refl _), Option.join_none]
  have zero : OwnershipCounters.get cfg.keys (admitted cfg state cells).holders state.cells.length = 0 := by
    have notPositive : ¬ 0 < OwnershipCounters.get cfg.keys (admitted cfg state cells).holders state.cells.length :=
      of_decide_eq_false ((admittedMemory state.cells.length).symm.trans (by rw [absent]; rfl))
    omega
  have parentSame : parentCells result = parentCells state := entry_keeps_parent_capabilities cfg state cells index previous selector
  have positive : 0 < owners cfg result := by rw [ownDelta]; omega
  refine ⟨?_, ?_, ?_, ?_, valid.canonical, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro query
    change OwnershipCounters.get cfg.keys (OwnershipCounters.acquire cfg.keys (admitted cfg state cells).holders state.cells.length) query =
      holders (setTask state next) query
    rw [OwnershipCounters.acquiring_updates_exactly_one_count, admission_has_exact_holder_delta, valid.counted]
    exact (rootDelta query).symm
  · intro query
    change (CellOwners.lookup (state.cells ++ [some (.text text)]) query).isSome =
      decide (0 < OwnershipCounters.get cfg.keys (OwnershipCounters.acquire cfg.keys (admitted cfg state cells).holders state.cells.length) query)
    rw [CellOwners.lookup_append_new_cell, OwnershipCounters.acquiring_updates_exactly_one_count]
    by_cases same : query = state.cells.length
    · subst query; rw [ite_eq_left rfl, ite_eq_left rfl, zero]; rfl
    · rw [ite_eq_right same, ite_eq_right same, Nat.add_zero]; exact admittedMemory query
  · change OwnershipCounters.get TargetLifetime.encoding (OwnershipCounters.acquire TargetLifetime.encoding state.objects ()) () = _
    rw [OwnershipCounters.acquiring_updates_exactly_one_count, valid.objects, ownDelta]
    simp only [↓reduceIte]
  · change state.registry cfg.target = decide (0 < owners cfg result)
    exact alive.trans (decide_eq_true positive).symm
  · intro who
    change ((setTask state next).tasks who).arrayDepth = ((setTask state next).tasks who).frameOwners
    by_cases selected : who = state.selected
    · subst who
      simp only [setTask, ↓reduceIte, next, prepare, MixedLifetime.Task.frameOwners, List.map_cons,
        List.sum_cons, MixedLifetime.Frame.arrayHold]
      have depth := valid.depths state.selected
      unfold MixedLifetime.Task.frameOwners at depth
      omega
    · simp only [setTask, ite_eq_right selected]; exact valid.depths who
  · intro who
    change ((setTask state next).tasks who).view.isSome = decide (0 < ((setTask state next).tasks who).arrayDepth)
    by_cases selected : who = state.selected
    · subst who
      simp only [setTask, ↓reduceIte, next, prepare, Option.isSome_some]
      exact (decide_eq_true (by omega)).symm
    · simp only [setTask, ite_eq_right selected]; exact valid.views who
  · intro who frame member
    change frame ∈ ((setTask state next).tasks who).pending at member
    by_cases selected : who = state.selected
    · subst who
      simp only [setTask, ↓reduceIte, next, prepare] at member
      rcases List.mem_cons.mp member with same | old
      · subst frame; rfl
      · exact valid.frameTargets state.selected frame old
    · simp only [setTask, ite_eq_right selected] at member
      exact valid.frameTargets who frame member
  · change (state.cells ++ [some (WeakSlots.Value.text text)]).all _ = true
    rw [List.all_append, valid.admitted]; rfl
  · apply List.all_eq_true.mpr
    intro child member
    rcases entry_adds_no_child_capability_except_fresh cfg state cells index previous selector source loaded child member with new | old
    · subst child
      change noStrongPayload (CellOwners.lookup (state.cells ++ [some (.text text)]) state.cells.length) = true
      rw [CellOwners.lookup_append_new_cell, ite_eq_left rfl]; rfl
    · have different : child ≠ state.cells.length := by
        intro same; subst child; exact fresh_location_is_not_an_old_child cfg state valid old
      change noStrongPayload (CellOwners.lookup (state.cells ++ [some (.text text)]) child) = true
      rw [CellOwners.lookup_append_new_cell, ite_eq_right different]
      exact List.all_eq_true.mp valid.children child old
  · apply List.all_eq_true.mpr
    intro parent member
    rw [parentSame] at member
    apply List.all_eq_true.mpr
    intro child childMember
    rcases entry_adds_no_child_capability_except_fresh cfg state cells index previous selector source loaded child childMember with new | old
    · subst child
      apply decide_eq_true
      intro same; subst parent; exact fresh_location_is_not_an_old_parent cfg state valid member
    · exact List.all_eq_true.mp (List.all_eq_true.mp valid.separated parent member) child old

end PerlLocal.MixedLifetimeArrayEntry
