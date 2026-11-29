import PerlLocal.MixedLifetimeArrayEntry

/-! Public array cleanup restores the actual saved cell before consuming the
frame's owner. A restored private view remains present through final release. -/
namespace PerlLocal.MixedLifetimeArrayExit
open MixedLifetime MixedLifetimePreservation MixedLifetimeRelease MixedLifetimeScopes
open MixedLifetimeArrayEntry

def restoredTask (state : State size) (cells : List Nat) (index previous : Nat)
    (rest : List MixedLifetime.Frame) : MixedLifetime.Task := {
  state.tasks state.selected with
  view := some (ArrayLocal.replace cells index previous)
  pending := rest, arrayDepth := (state.tasks state.selected).arrayDepth - 1 }

theorem restoration_transfers_saved_cell_and_leaves_one_outgoing_debt {size : Nat}
    (state : State size) (cells : List Nat) (index outgoing previous : Nat)
    (target : WeakSlots.Handle) (selector : ArrayLocal.Selector) (rest : List MixedLifetime.Frame)
    (view : (state.tasks state.selected).view = some cells)
    (pending : (state.tasks state.selected).pending = .array target selector previous :: rest)
    (loaded : ArrayLocal.getAt cells index = some outgoing) (query : Nat) :
    holders (setTask state (restoredTask state cells index previous rest)) query +
      (if query = outgoing then 1 else 0) = holders state query := by
  have balance := task_update_holder_balance state (restoredTask state cells index previous rest) query
  have replaced := ArrayOwners.replacing_counts_exactly_the_displaced_occurrence cells index outgoing previous query loaded
  have delta : OwnershipCounters.occurrences query (restoredTask state cells index previous rest).roots +
      (if query = outgoing then 1 else 0) = OwnershipCounters.occurrences query (state.tasks state.selected).roots := by
    simp only [restoredTask, MixedLifetime.Task.roots, view, Option.getD_some, pending,
      List.map_cons, MixedLifetime.Frame.cell, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
    omega
  omega

theorem popping_array_frame_removes_exactly_one_object_hold {size : Nat} (cfg : Config)
    (state : State size) (cells : List Nat) (index previous : Nat)
    (target : WeakSlots.Handle) (selector : ArrayLocal.Selector) (rest : List MixedLifetime.Frame)
    (pending : (state.tasks state.selected).pending = .array target selector previous :: rest) :
    owners cfg (setTask state (restoredTask state cells index previous rest)) + 1 = owners cfg state := by
  have balance := task_update_object_balance cfg state (restoredTask state cells index previous rest)
  have frameGap : (state.tasks state.selected).frameOwners =
      (restoredTask state cells index previous rest).frameOwners + 1 := by
    simp only [MixedLifetime.Task.frameOwners, pending, restoredTask, List.map_cons, List.sum_cons,
      MixedLifetime.Frame.arrayHold]; omega
  rw [frameGap] at balance
  change owners cfg (setTask state (restoredTask state cells index previous rest)) + _ =
    owners cfg state + ((restoredTask state cells index previous rest).frameOwners + WeakSlots.count cfg.target (state.tasks state.selected).copies) at balance
  omega

theorem prepared_exit_restores_counted_cells_and_one_pending_owner {size : Nat} (cfg : Config)
    (state released : State size) (previous : Nat) (selector : ArrayLocal.Selector)
    (rest : List MixedLifetime.Frame) (restored : List Nat) (retire : Bool)
    (valid : Valid cfg state)
    (pending : (state.tasks state.selected).pending = .array cfg.target selector previous :: rest)
    (completed : prepareArrayExit cfg selector previous rest state = some (released, restored, retire)) :
    CellArenaLaws.Coherent cfg.keys released.cells released.holders ∧
    (∀ query, OwnershipCounters.get cfg.keys released.holders query = holders released query) ∧
    OwnershipCounters.get TargetLifetime.encoding released.objects () = owners cfg released + 1 ∧
    released.registry cfg.target = true ∧ released.canonical.isSome = true ∧
    released.selected = state.selected ∧
    (released.tasks released.selected).view = some restored ∧
    retire = decide ((state.tasks state.selected).arrayDepth = 1) := by
  unfold prepareArrayExit at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨cells, view, index, _, outgoing, loaded, afterPlain, detached, same⟩
  cases same
  let staged := setTask state (restoredTask state cells index previous rest)
  have safe := plain_release_preserves_occupancy_and_referent_owners cfg staged released outgoing valid.occupied detached
  have control := MixedLifetimeLaws.plain_release_keeps_control cfg outgoing staged released detached
  have gap := popping_array_frame_removes_exactly_one_object_hold cfg state cells index previous cfg.target selector rest pending
  have sameOwners : owners cfg released = owners cfg staged := by
    unfold owners
    rw [safe.2.2 cfg.target, control.1]
  have counted : ∀ query, OwnershipCounters.get cfg.keys released.holders query = holders released query := by
    intro query
    have delta := safe.2.1 query
    have rootGap := restoration_transfers_saved_cell_and_leaves_one_outgoing_debt state cells index outgoing previous cfg.target selector rest view pending loaded query
    have rootsSame := task_and_canonical_fields_determine_holder_inventory staged released control.1 control.2.2.2.1 query
    change OwnershipCounters.get cfg.keys released.holders query + _ = OwnershipCounters.get cfg.keys state.holders query at delta
    rw [valid.counted] at delta
    change holders staged query + (if query = outgoing then 1 else 0) = holders state query at rootGap
    omega
  have objectDebt : OwnershipCounters.get TargetLifetime.encoding released.objects () = owners cfg released + 1 := by
    rw [control.2.1, sameOwners]
    change OwnershipCounters.get TargetLifetime.encoding state.objects () = _
    rw [valid.objects]; exact gap.symm
  have positive : 0 < owners cfg state := by omega
  have alive : released.registry cfg.target = true := by
    rw [control.2.2.1]
    exact valid.live.trans (decide_eq_true positive)
  refine ⟨safe.1, counted, objectDebt, alive, ?_, control.2.2.2.2.1, ?_, rfl⟩
  · rw [control.2.2.2.1]
    exact valid.canonical.trans (valid.live.trans (decide_eq_true positive))
  · rw [control.1, control.2.2.2.2.1]
    simp only [staged, setTask, ↓reduceIte, restoredTask]


def finishedTask (state : State size) (cells : List Nat) (index previous : Nat)
    (rest : List MixedLifetime.Frame) (retire : Bool) : MixedLifetime.Task :=
  { restoredTask state cells index previous rest with
    view := if retire then none else some (ArrayLocal.replace cells index previous) }

theorem array_pop_keeps_parent_capabilities {size : Nat} (state : State size)
    (cells : List Nat) (index previous : Nat) (target : WeakSlots.Handle)
    (selector : ArrayLocal.Selector) (rest : List MixedLifetime.Frame) (retire : Bool)
    (pending : (state.tasks state.selected).pending = .array target selector previous :: rest) :
    parentCells (setTask state (finishedTask state cells index previous rest retire)) = parentCells state := by
  unfold parentCells
  apply congrArg (fun f => (List.finRange size).flatMap f)
  funext who
  exact updated_task_keeps_a_field state (finishedTask state cells index previous rest retire)
    (fun task => task.binding :: (task.pending.filterMap (fun frame => match frame with
      | .hash previous => some previous | .array _ _ _ => none) ++ task.captured))
    (by simp only [finishedTask, restoredTask, pending, List.filterMap_cons]) who

theorem array_pop_has_no_new_child_capability {size : Nat} (state : State size)
    (cells : List Nat) (index previous : Nat) (target : WeakSlots.Handle)
    (selector : ArrayLocal.Selector) (rest : List MixedLifetime.Frame) (retire : Bool)
    (view : (state.tasks state.selected).view = some cells)
    (pending : (state.tasks state.selected).pending = .array target selector previous :: rest)
    (cell : Nat) (member : cell ∈ childCells (setTask state (finishedTask state cells index previous rest retire))) :
    cell ∈ childCells state := by
  have oldPosition : ∀ cell, cell ∈ cells → cell ∈ childCells state := by
    intro cell member
    exact source_shape_is_an_existing_child_inventory state cells (by simp only [shape, view]) cell member
  have oldSaved : ∀ cell, cell ∈ previous :: arraySavedCells rest → cell ∈ childCells state := by
    intro cell member
    unfold childCells
    apply List.mem_append.mpr
    refine Or.inr (List.mem_flatMap.mpr ⟨state.selected, List.mem_finRange _, List.mem_append.mpr (Or.inr ?_)⟩)
    rw [pending]
    exact member
  simp only [childCells, List.mem_append, List.mem_flatMap] at member
  rcases member with canonical | ⟨who, present, member⟩
  · exact List.mem_append.mpr (Or.inl canonical)
  · by_cases selected : who = state.selected
    · subst who
      simp only [setTask, ↓reduceIte, finishedTask, restoredTask] at member
      rcases member with position | saved
      · cases retire with
        | true => cases position
        | false =>
            rcases replacement_has_only_old_or_new_members cells index previous cell position with restored | prior
            · exact oldSaved cell (List.mem_cons.mpr (Or.inl restored))
            · exact oldPosition cell prior
      · exact oldSaved cell (List.mem_cons_of_mem _ saved)
    · simp only [setTask, ite_eq_right selected] at member
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨who, present, List.mem_append.mpr member⟩))

theorem finished_array_metadata_restores_full_validity {size : Nat} (cfg : Config)
    (state after : State size) (cells : List Nat) (index previous : Nat)
    (selector : ArrayLocal.Selector) (rest : List MixedLifetime.Frame) (retire : Bool)
    (valid : Valid cfg state) (boundary : Boundary cfg after)
    (view : (state.tasks state.selected).view = some cells)
    (pending : (state.tasks state.selected).pending = .array cfg.target selector previous :: rest)
    (retiring : retire = decide ((state.tasks state.selected).arrayDepth = 1))
    (tasks : after.tasks = (setTask state (finishedTask state cells index previous rest retire)).tasks)
    (canonical : after.canonical = state.canonical ∨ after.canonical = none)
    (subheap : CellArenaLaws.Subheap state.cells after.cells) : Valid cfg after := by
  let next := finishedTask state cells index previous rest retire
  let staged := setTask state next
  have parents : ∀ cell, cell ∈ parentCells after → cell ∈ parentCells state := by
    intro cell member
    have same : parentCells after = parentCells staged := by unfold parentCells; rw [tasks]
    rw [same, array_pop_keeps_parent_capabilities state cells index previous cfg.target selector rest retire pending] at member
    exact member
  have children : ∀ cell, cell ∈ childCells after → cell ∈ childCells state := by
    intro cell member
    have inherited := retired_canonical_inventory_has_no_new_child_capability staged after tasks canonical cell member
    exact array_pop_has_no_new_child_capability state cells index previous cfg.target selector rest retire view pending cell inherited
  have domain := cleanup_preserves_scalar_domain_and_capabilities cfg state after valid boundary subheap parents children
  have depthGap : (state.tasks state.selected).arrayDepth = (rest.map MixedLifetime.Frame.arrayHold).sum + 1 := by
    have depth := valid.depths state.selected
    simpa only [MixedLifetime.Task.frameOwners, pending, List.map_cons, List.sum_cons,
      MixedLifetime.Frame.arrayHold, Nat.add_comm] using depth
  refine ⟨boundary.counted, boundary.occupied, boundary.objects, boundary.live, boundary.canonical,
    ?_, ?_, ?_, domain.1, domain.2.1, domain.2.2⟩
  · intro who
    rw [tasks]
    by_cases selected : who = state.selected
    · subst who
      simp only [setTask, ↓reduceIte, finishedTask, restoredTask, MixedLifetime.Task.frameOwners]
      omega
    · simp only [setTask, ite_eq_right selected]; exact valid.depths who
  · intro who
    rw [tasks]
    by_cases selected : who = state.selected
    · subst who
      simp only [setTask, ↓reduceIte, finishedTask, restoredTask, retiring]
      by_cases one : (state.tasks state.selected).arrayDepth = 1
      · simp only [one, decide_true, ↓reduceIte]; rfl
      · simp only [decide_eq_false one, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
        exact (decide_eq_true (by omega)).symm
    · simp only [setTask, ite_eq_right selected]; exact valid.views who
  · intro who frame member
    rw [tasks] at member
    by_cases selected : who = state.selected
    · subst who
      simp only [setTask, ↓reduceIte, finishedTask, restoredTask] at member
      exact valid.frameTargets state.selected frame (by rw [pending]; exact List.mem_cons_of_mem _ member)
    · simp only [setTask, ite_eq_right selected] at member
      exact valid.frameTargets who frame member


theorem array_pop_preserves_full_ownership {size : Nat} (cfg : Config)
    (state after : State size) (previous : Nat) (selector : ArrayLocal.Selector)
    (rest : List MixedLifetime.Frame) (valid : Valid cfg state)
    (pending : (state.tasks state.selected).pending = .array cfg.target selector previous :: rest)
    (completed : MixedLifetime.leave cfg state = some after) : Valid cfg after := by
  simp only [MixedLifetime.leave, pending, Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨released, restored, retire⟩, prepared, releasedTarget, targetRelease, completed⟩
  have facts := prepared_exit_restores_counted_cells_and_one_pending_owner cfg state released previous selector rest restored retire valid pending prepared
  have core := pending_target_release_restores_ownership_boundary cfg released releasedTarget
    facts.1 facts.2.1 facts.2.2.1 facts.2.2.2.1 facts.2.2.2.2.1 targetRelease
  have targetView : (releasedTarget.tasks releasedTarget.selected).view = some restored := by
    rw [core.2.1, core.2.2]; exact facts.2.2.2.2.2.2.1
  have subheapTarget := value_release_is_a_subheap cfg released releasedTarget (.strong cfg.target) targetRelease
  have canonicalTarget := value_release_only_retires_canonical_inventory cfg released releasedTarget (.strong cfg.target) targetRelease
  have preparedNative := prepared
  unfold prepareArrayExit at preparedNative
  simp only [Bind.bind, Option.bind_eq_some_iff] at preparedNative
  rcases preparedNative with ⟨cells, view, index, _, outgoing, loaded, afterPlain, plainRelease, same⟩
  cases same
  let staged := setTask state (restoredTask state cells index previous rest)
  have control := MixedLifetimeLaws.plain_release_keeps_control cfg outgoing staged released plainRelease
  have subheapPlain := plain_release_is_a_subheap cfg staged released outgoing plainRelease
  have targetTasks : releasedTarget.tasks = staged.tasks := core.2.1.trans control.1
  have targetSelected : releasedTarget.selected = state.selected := core.2.2.trans control.2.2.2.2.1
  have canonical : releasedTarget.canonical = state.canonical ∨ releasedTarget.canonical = none := by
    rw [control.2.2.2.1] at canonicalTarget
    exact canonicalTarget
  have subheap : CellArenaLaws.Subheap state.cells releasedTarget.cells := by
    intro cell value loaded
    exact subheapPlain cell value (subheapTarget cell value loaded)
  split at completed
  · rename_i retiring
    have retired := selected_inventory_retirement_restores_boundary cfg releasedTarget after _ core.1 targetView completed
    let detachedView := setTask releasedTarget { releasedTarget.tasks releasedTarget.selected with view := none }
    have batchControl := MixedLifetimeLaws.plain_batch_keeps_control cfg _ detachedView after completed
    have batchSubheap := plain_batch_is_a_subheap cfg _ detachedView after completed
    have tasks : after.tasks = (setTask state (finishedTask state cells index previous rest true)).tasks := by
      rw [batchControl.1]
      funext who
      dsimp only [detachedView, setTask]
      rw [targetSelected, targetTasks]
      by_cases selected : who = state.selected
      · subst who
        simp only [staged, setTask, ↓reduceIte, finishedTask, restoredTask]
      · simp only [ite_eq_right selected, staged, setTask]
    have canonicalAfter : after.canonical = state.canonical ∨ after.canonical = none := by
      rw [batchControl.2.2.2.1]
      exact canonical
    have finalSubheap : CellArenaLaws.Subheap state.cells after.cells := by
      intro cell value loaded
      exact subheap cell value (batchSubheap cell value loaded)
    apply finished_array_metadata_restores_full_validity cfg state after cells index previous selector rest true valid retired.1 view pending
      (by exact (of_decide_eq_true retiring).symm ▸ rfl) tasks canonicalAfter finalSubheap
  · cases completed
    have notRetiring : decide ((state.tasks state.selected).arrayDepth = 1) = false := by
      rename_i notRetiring
      exact Bool.eq_false_iff.mpr notRetiring
    apply finished_array_metadata_restores_full_validity cfg state after cells index previous selector rest false valid core.1 view pending
      notRetiring.symm targetTasks canonical subheap

end PerlLocal.MixedLifetimeArrayExit
