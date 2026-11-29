import PerlLocal.MixedLifetimeRelease

/-! Scope adapters for the joined ownership boundary. No separate cleanup
stack or copied saved payload is introduced by these proof projections. -/
namespace PerlLocal.MixedLifetimeScopes
open MixedLifetime
open MixedLifetimePreservation
open MixedLifetimeRelease

def prepareHashExit {size : Nat} (state : State size) (previous : Nat) (rest : List MixedLifetime.Frame) : State size :=
  setTask state { state.tasks state.selected with binding := previous, pending := rest }

theorem hash_pop_transfers_the_saved_holder {size : Nat} (state : State size)
    (previous : Nat) (rest : List MixedLifetime.Frame)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest) (query : Nat) :
    holders (prepareHashExit state previous rest) query +
      (if query = (state.tasks state.selected).binding then 1 else 0) = holders state query := by
  let next : MixedLifetime.Task := { state.tasks state.selected with binding := previous, pending := rest }
  have balance := task_update_holder_balance state next query
  have gap : OwnershipCounters.occurrences query (state.tasks state.selected).roots =
      OwnershipCounters.occurrences query next.roots + if query = (state.tasks state.selected).binding then 1 else 0 := by
    simp only [MixedLifetime.Task.roots, next, pending, List.map_cons, MixedLifetime.Frame.cell,
      CounterRelease.occurrences_append, OwnershipCounters.occurrences]
    omega
  rw [gap] at balance
  change holders (setTask state next) query + _ = holders state query
  omega

theorem hash_pop_removes_no_independent_object_hold {size : Nat} (cfg : Config)
    (state : State size) (previous : Nat) (rest : List MixedLifetime.Frame)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest) :
    owners cfg (prepareHashExit state previous rest) = owners cfg state := by
  let next : MixedLifetime.Task := { state.tasks state.selected with binding := previous, pending := rest }
  have balance := task_update_object_balance cfg state next
  have same : next.frameOwners + WeakSlots.count cfg.target next.copies =
      (state.tasks state.selected).frameOwners + WeakSlots.count cfg.target (state.tasks state.selected).copies := by
    simp only [next, MixedLifetime.Task.frameOwners, pending, List.map_cons, List.sum_cons,
      MixedLifetime.Frame.arrayHold, Nat.zero_add]
  rw [same] at balance
  change owners cfg (setTask state next) = owners cfg state
  omega

theorem hash_pop_restores_ownership_boundary {size : Nat} (cfg : Config)
    (state after : State size) (previous : Nat) (rest : List MixedLifetime.Frame)
    (valid : Valid cfg state)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest)
    (completed : MixedLifetime.leave cfg state = some after) :
    Boundary cfg after ∧ after.tasks = (prepareHashExit state previous rest).tasks ∧
      after.selected = state.selected := by
  let staged := prepareHashExit state previous rest
  have native : releaseCell cfg (state.tasks state.selected).binding staged = some after := by
    simpa only [MixedLifetime.leave, pending, staged, prepareHashExit] using completed
  have unchanged := hash_pop_removes_no_independent_object_hold cfg state previous rest pending
  have counted : ∀ query, OwnershipCounters.get cfg.keys staged.holders query = holders staged query +
      if query = (state.tasks state.selected).binding then 1 else 0 := by
    intro query
    exact (valid.counted query).trans (hash_pop_transfers_the_saved_holder state previous rest pending query).symm
  have objectCount : OwnershipCounters.get TargetLifetime.encoding staged.objects () = owners cfg staged := by
    change OwnershipCounters.get TargetLifetime.encoding state.objects () = _
    rw [unchanged]; exact valid.objects
  have live : staged.registry cfg.target = decide (0 < owners cfg staged) := by
    change state.registry cfg.target = decide (0 < owners cfg staged)
    rw [unchanged]; exact valid.live
  exact pending_cell_release_restores_boundary cfg staged after (state.tasks state.selected).binding
    valid.occupied counted objectCount live valid.canonical native

def arraySavedCells (frames : List MixedLifetime.Frame) : List Nat :=
  frames.filterMap (fun frame => match frame with | .hash _ => none | .array _ _ previous => some previous)

theorem array_saved_cell_is_a_real_frame_root (frames : List MixedLifetime.Frame) (cell : Nat)
    (member : cell ∈ arraySavedCells frames) : cell ∈ frames.map MixedLifetime.Frame.cell := by
  induction frames with
  | nil => cases member
  | cons frame rest ih =>
      cases frame with
      | hash previous =>
          change cell ∈ arraySavedCells rest at member
          exact List.mem_cons_of_mem _ (ih member)
      | array target selector previous =>
          change cell ∈ previous :: arraySavedCells rest at member
          rcases List.mem_cons.mp member with same | member
          · subst cell; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih member)

theorem child_role_is_a_retained_cell_root {size : Nat} (state : State size) (cell : Nat)
    (member : cell ∈ childCells state) : cell ∈ roots state := by
  simp only [childCells, List.mem_append, List.mem_flatMap] at member
  simp only [roots, List.mem_append, List.mem_flatMap]
  rcases member with canonical | ⟨who, present, selected⟩
  · exact Or.inl canonical
  · refine Or.inr ⟨who, present, ?_⟩
    simp only [MixedLifetime.Task.roots, List.mem_cons, List.mem_append]
    rcases selected with current | saved
    · exact Or.inr (Or.inl (Or.inl current))
    · exact Or.inr (Or.inl (Or.inr (array_saved_cell_is_a_real_frame_root _ cell saved)))

theorem retained_root_has_an_actual_payload {size : Nat} (cfg : Config)
    (state : State size) (valid : Boundary cfg state) (cell : Nat) (member : cell ∈ roots state) :
    ∃ value, CellOwners.lookup state.cells cell = some value := by
  have nonzero : OwnershipCounters.occurrences cell (roots state) ≠ 0 := by
    intro zero
    exact (OwnershipCounters.occurrences_zero_iff_absent cell (roots state)).mp zero member
  have positive : 0 < OwnershipCounters.get cfg.keys state.holders cell := by
    rw [valid.counted]
    change 0 < OwnershipCounters.occurrences cell (roots state)
    omega
  have someValue := (valid.occupied cell).trans (decide_eq_true positive)
  cases loaded : CellOwners.lookup state.cells cell with
  | none => rw [loaded] at someValue; cases someValue
  | some value => exact ⟨value, rfl⟩

def Domain {size : Nat} (cfg : Config) (state : State size) : Prop :=
  state.cells.all (fun entry => match entry with
    | some (.strong target) => decide (target = cfg.target) | _ => true) = true ∧
  (childCells state).all (fun cell => noStrongPayload (CellOwners.lookup state.cells cell)) = true ∧
  (parentCells state).all (fun parent => (childCells state).all (fun child => decide (parent ≠ child))) = true

theorem cleanup_preserves_domain {size : Nat} (cfg : Config)
    (before after : State size) (valid : Domain cfg before) (boundary : Boundary cfg after)
    (subheap : CellArenaLaws.Subheap before.cells after.cells)
    (parents : ∀ cell, cell ∈ parentCells after → cell ∈ parentCells before)
    (children : ∀ cell, cell ∈ childCells after → cell ∈ childCells before) :
    after.cells.all (fun entry => match entry with
      | some (.strong target) => decide (target = cfg.target) | _ => true) = true ∧
    (childCells after).all (fun cell => noStrongPayload (CellOwners.lookup after.cells cell)) = true ∧
    (parentCells after).all (fun parent => (childCells after).all (fun child => decide (parent ≠ child))) = true := by
  refine ⟨CellArenaLaws.erasure_preserves_all_scalar_admission before.cells after.cells _ rfl valid.1 subheap, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro child member
    rcases retained_root_has_an_actual_payload cfg after boundary child
      (child_role_is_a_retained_cell_root after child member) with ⟨value, loaded⟩
    have old := subheap child value loaded
    have plain := List.all_eq_true.mp valid.2.1 child (children child member)
    rw [loaded]
    rw [old] at plain
    exact plain
  · apply List.all_eq_true.mpr
    intro parent member
    have prior := List.all_eq_true.mp valid.2.2 parent (parents parent member)
    apply List.all_eq_true.mpr
    intro child member
    exact List.all_eq_true.mp prior child (children child member)


theorem cleanup_preserves_scalar_domain_and_capabilities {size : Nat} (cfg : Config)
    (before after : State size) (valid : Valid cfg before) (boundary : Boundary cfg after)
    (subheap : CellArenaLaws.Subheap before.cells after.cells)
    (parents : ∀ cell, cell ∈ parentCells after → cell ∈ parentCells before)
    (children : ∀ cell, cell ∈ childCells after → cell ∈ childCells before) :
    after.cells.all (fun entry => match entry with
      | some (.strong target) => decide (target = cfg.target) | _ => true) = true ∧
    (childCells after).all (fun cell => noStrongPayload (CellOwners.lookup after.cells cell)) = true ∧
    (parentCells after).all (fun parent => (childCells after).all (fun child => decide (parent ≠ child))) = true := by
  exact cleanup_preserves_domain cfg before after ⟨valid.admitted, valid.children, valid.separated⟩ boundary subheap parents children

theorem retired_canonical_inventory_has_no_new_child_capability {size : Nat}
    (before after : State size) (tasks : after.tasks = before.tasks)
    (canonical : after.canonical = before.canonical ∨ after.canonical = none)
    (cell : Nat) (member : cell ∈ childCells after) : cell ∈ childCells before := by
  cases canonical with
  | inl same =>
      unfold childCells at member ⊢
      rw [tasks, same] at member
      exact member
  | inr retired =>
      unfold childCells at member ⊢
      rw [tasks, retired] at member
      simp only [Option.getD_none, List.nil_append] at member
      exact List.mem_append.mpr (Or.inr member)

theorem hash_pop_keeps_array_child_inventory {size : Nat} (state : State size)
    (previous : Nat) (rest : List MixedLifetime.Frame)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest) :
    childCells (prepareHashExit state previous rest) = childCells state := by
  let next : MixedLifetime.Task := { state.tasks state.selected with binding := previous, pending := rest }
  have field := updated_task_keeps_a_field state next
    (fun task => task.view.getD [] ++ arraySavedCells task.pending)
    (by simp only [next, arraySavedCells, pending, List.filterMap_cons])
  unfold childCells
  change state.canonical.getD [] ++ _ = state.canonical.getD [] ++ _
  congr 1
  apply congrArg (fun f => (List.finRange size).flatMap f)
  funext who
  exact field who

theorem hash_pop_adds_no_parent_capability {size : Nat} (state : State size)
    (previous : Nat) (rest : List MixedLifetime.Frame)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest)
    (cell : Nat) (member : cell ∈ parentCells (prepareHashExit state previous rest)) : cell ∈ parentCells state := by
  simp only [parentCells, List.mem_flatMap] at member ⊢
  rcases member with ⟨who, present, member⟩
  refine ⟨who, present, ?_⟩
  by_cases selected : who = state.selected
  · subst who
    simp only [prepareHashExit, setTask, ↓reduceIte] at member
    rw [pending]
    exact List.mem_cons_of_mem _ member
  · simpa only [prepareHashExit, setTask, ite_eq_right selected] using member

theorem hash_pop_preserves_full_ownership {size : Nat} (cfg : Config)
    (state after : State size) (previous : Nat) (rest : List MixedLifetime.Frame)
    (valid : Valid cfg state)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest)
    (completed : MixedLifetime.leave cfg state = some after) : Valid cfg after := by
  have core := hash_pop_restores_ownership_boundary cfg state after previous rest valid pending completed
  let staged := prepareHashExit state previous rest
  let next : MixedLifetime.Task := { state.tasks state.selected with binding := previous, pending := rest }
  have native : releaseCell cfg (state.tasks state.selected).binding staged = some after := by
    simpa only [MixedLifetime.leave, pending, staged, prepareHashExit] using completed
  have subheap := cell_release_is_a_subheap cfg staged after (state.tasks state.selected).binding native
  have parents : ∀ cell, cell ∈ parentCells after → cell ∈ parentCells state := by
    intro cell member
    have same : parentCells after = parentCells staged := by unfold parentCells; rw [core.2.1]
    rw [same] at member
    exact hash_pop_adds_no_parent_capability state previous rest pending cell member
  have children : ∀ cell, cell ∈ childCells after → cell ∈ childCells state := by
    intro cell member
    have inherited := retired_canonical_inventory_has_no_new_child_capability staged after core.2.1
      (cell_release_only_retires_canonical_inventory cfg staged after (state.tasks state.selected).binding native) cell member
    rw [hash_pop_keeps_array_child_inventory state previous rest pending] at inherited
    exact inherited
  have domain := cleanup_preserves_scalar_domain_and_capabilities cfg state after valid core.1 subheap parents children
  have depth := updated_task_keeps_a_field state next (·.arrayDepth) rfl
  have view := updated_task_keeps_a_field state next (·.view) rfl
  have frames := updated_task_keeps_a_field state next (·.frameOwners)
    (by simp only [next, MixedLifetime.Task.frameOwners, pending, List.map_cons, List.sum_cons,
      MixedLifetime.Frame.arrayHold, Nat.zero_add])
  refine ⟨core.1.counted, core.1.occupied, core.1.objects, core.1.live, core.1.canonical,
    ?_, ?_, ?_, domain.1, domain.2.1, domain.2.2⟩
  · intro who
    rw [core.2.1]
    change ((setTask state next).tasks who).arrayDepth = ((setTask state next).tasks who).frameOwners
    rw [depth who, frames who]; exact valid.depths who
  · intro who
    rw [core.2.1]
    change ((setTask state next).tasks who).view.isSome = decide (0 < ((setTask state next).tasks who).arrayDepth)
    rw [view who, depth who]; exact valid.views who
  · intro who frame member
    rw [core.2.1] at member
    change frame ∈ ((setTask state next).tasks who).pending at member
    by_cases selected : who = state.selected
    · subst who
      simp only [setTask, ↓reduceIte] at member
      change frame ∈ rest at member
      exact valid.frameTargets state.selected frame (by rw [pending]; exact List.mem_cons_of_mem _ member)
    · simp only [setTask, ite_eq_right selected] at member
      exact valid.frameTargets who frame member


end PerlLocal.MixedLifetimeScopes
