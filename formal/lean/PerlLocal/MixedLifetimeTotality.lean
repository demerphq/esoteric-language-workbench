import PerlLocal.MixedLifetimeSelectors

/-! Total cleanup for the bounded reachable kernel. Unsupported source forms
and structural resizing are not converted into success by this theorem. -/
namespace PerlLocal.MixedLifetimeTotality
open MixedLifetime MixedLifetimePreservation MixedLifetimeRelease MixedLifetimeScopes
open MixedLifetimeArrayEntry MixedLifetimeArrayExit MixedLifetimeSelectors

theorem in_range_array_selection_is_total (cells : List Nat) (index : Nat) (inside : index < cells.length) :
    ∃ cell, ArrayLocal.getAt cells index = some cell := by
  induction cells generalizing index with
  | nil =>
      have impossible : False := by simp only [List.length_nil] at inside; omega
      exact False.elim impossible
  | cons head rest ih =>
      cases index with
      | zero => exact ⟨head, rfl⟩
      | succ index => exact ih index (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using inside)

theorem current_root_has_a_payload {size : Nat} (cfg : Config) (state : State size)
    (memory : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (counted : ∀ query, OwnershipCounters.get cfg.keys state.holders query = holders state query)
    (cell : Nat) (member : cell ∈ roots state) : ∃ value, CellOwners.lookup state.cells cell = some value := by
  have nonzero : OwnershipCounters.occurrences cell (roots state) ≠ 0 := by
    intro zero
    exact (OwnershipCounters.occurrences_zero_iff_absent cell (roots state)).mp zero member
  have positive : 0 < OwnershipCounters.get cfg.keys state.holders cell := by
    rw [counted]
    change 0 < OwnershipCounters.occurrences cell (roots state)
    omega
  have occupied := (memory cell).trans (decide_eq_true positive)
  cases loaded : CellOwners.lookup state.cells cell with
  | none => rw [loaded] at occupied; cases occupied
  | some value => exact ⟨value, rfl⟩

theorem retained_canonical_inventory_stays_plain {size : Nat} (cfg : Config)
    (before after : State size) (valid : Valid cfg before)
    (memory : CellArenaLaws.Coherent cfg.keys after.cells after.holders)
    (counted : ∀ query, OwnershipCounters.get cfg.keys after.holders query = holders after query)
    (canonical : after.canonical = before.canonical)
    (subheap : CellArenaLaws.Subheap before.cells after.cells)
    (cells : List Nat) (source : after.canonical = some cells) :
    ∀ cell, cell ∈ cells → noStrongPayload (CellOwners.lookup after.cells cell) = true := by
  intro cell member
  have root : cell ∈ roots after := by
    unfold roots
    exact List.mem_append.mpr (Or.inl (by rw [source]; exact member))
  rcases current_root_has_a_payload cfg after memory counted cell root with ⟨value, loaded⟩
  have old := subheap cell value loaded
  have child : cell ∈ childCells before := by
    unfold childCells
    apply List.mem_append.mpr
    exact Or.inl (by rw [← canonical, source]; exact member)
  have plain := List.all_eq_true.mp valid.children cell child
  rw [old] at plain
  rw [loaded]; exact plain

theorem safe_array_head_can_prepare_exit {size : Nat} (cfg : Config)
    (state : State size) (target : WeakSlots.Handle) (selector : ArrayLocal.Selector)
    (previous : Nat) (rest : List MixedLifetime.Frame) (valid : Valid cfg state) (safe : Safe state)
    (pending : (state.tasks state.selected).pending = .array target selector previous :: rest) :
    ∃ released restored retire, prepareArrayExit cfg selector previous rest state = some (released, restored, retire) := by
  rcases safe state.selected target selector previous (by rw [pending]; exact List.mem_cons_self) with
    ⟨cells, index, view, resolved⟩
  rcases in_range_array_selection_is_total cells index
    (ArrayLocal.resolved_index_is_in_range selector cells.length index resolved) with ⟨outgoing, loaded⟩
  have member := MixedLifetimeWrites.loaded_register_is_an_actual_member cells index outgoing loaded
  have child := source_shape_is_an_existing_child_inventory state cells (by simp only [shape, view]) outgoing member
  have plain := List.all_eq_true.mp valid.children outgoing child
  have positive : 0 < OwnershipCounters.get cfg.keys state.holders outgoing := by
    rcases admitted_child_has_an_occupied_payload cfg state valid outgoing child with ⟨value, read⟩
    exact of_decide_eq_true ((valid.occupied outgoing).symm.trans (by rw [read]; rfl))
  let staged := setTask state (restoredTask state cells index previous rest)
  rcases plain_cell_release_is_total_when_held cfg staged outgoing valid.occupied positive plain with ⟨released, native⟩
  refine ⟨released, ArrayLocal.replace cells index previous, decide ((state.tasks state.selected).arrayDepth = 1), ?_⟩
  simp only [prepareArrayExit, view, resolved, loaded, Bind.bind, Option.bind_some]
  simp only [staged, restoredTask] at native
  rw [native]; rfl


theorem array_pop_is_total_for_safe_selectors {size : Nat} (cfg : Config)
    (state : State size) (selector : ArrayLocal.Selector) (previous : Nat)
    (rest : List MixedLifetime.Frame) (valid : Valid cfg state) (safe : Safe state)
    (pending : (state.tasks state.selected).pending = .array cfg.target selector previous :: rest) :
    ∃ after, MixedLifetime.leave cfg state = some after := by
  rcases safe_array_head_can_prepare_exit cfg state cfg.target selector previous rest valid safe pending with
    ⟨released, restored, retire, prepared⟩
  have facts := prepared_exit_restores_counted_cells_and_one_pending_owner cfg state released previous selector rest restored retire valid pending prepared
  have preparedCopy := prepared
  unfold prepareArrayExit at preparedCopy
  simp only [Bind.bind, Option.bind_eq_some_iff] at preparedCopy
  rcases preparedCopy with ⟨cells, view, index, _, outgoing, _, afterPlain, plainRelease, same⟩
  cases same
  let staged := setTask state (restoredTask state cells index previous rest)
  have plainControl := MixedLifetimeLaws.plain_release_keeps_control cfg outgoing staged released plainRelease
  have subheap := plain_release_is_a_subheap cfg staged released outgoing plainRelease
  have canonical : released.canonical = state.canonical := plainControl.2.2.2.1
  rcases source : released.canonical with _ | canonicalCells
  · rw [source] at facts; cases facts.2.2.2.2.1
  · have canonicalPlain := retained_canonical_inventory_stays_plain cfg state released valid facts.1 facts.2.1 canonical subheap canonicalCells source
    rcases pending_target_release_is_total cfg released canonicalCells source facts.1 facts.2.1 facts.2.2.1 canonicalPlain with
      ⟨releasedTarget, targetRelease⟩
    have core := pending_target_release_restores_ownership_boundary cfg released releasedTarget facts.1 facts.2.1 facts.2.2.1 facts.2.2.2.1 facts.2.2.2.2.1 targetRelease
    by_cases retiring : (state.tasks state.selected).arrayDepth = 1
    · let detachedView := setTask releasedTarget { releasedTarget.tasks releasedTarget.selected with view := none }
      have selected : (releasedTarget.tasks releasedTarget.selected).view = some (ArrayLocal.replace cells index previous) := by
        rw [core.2.1, core.2.2, plainControl.1, plainControl.2.2.2.2.1]
        simp only [staged, setTask, ↓reduceIte, restoredTask]
      have counts : ∀ query, OwnershipCounters.get cfg.keys detachedView.holders query =
          holders detachedView query + OwnershipCounters.occurrences query (ArrayLocal.replace cells index previous) := by
        intro query
        exact (core.1.counted query).trans
          (retiring_selected_inventory_has_exact_root_delta releasedTarget _ selected query).symm
      have childPlain : ∀ cell, cell ∈ ArrayLocal.replace cells index previous →
          noStrongPayload (CellOwners.lookup detachedView.cells cell) = true := by
        intro cell member
        have root : cell ∈ roots releasedTarget := by
          unfold roots
          exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
            ⟨releasedTarget.selected, List.mem_finRange _, List.mem_cons_of_mem _ (List.mem_append.mpr
              (Or.inl (List.mem_append.mpr (Or.inl (by rw [selected]; exact member)))))⟩))
        rcases current_root_has_a_payload cfg releasedTarget core.1.occupied core.1.counted cell root with ⟨value, loaded⟩
        have releasedOld := value_release_is_a_subheap cfg released releasedTarget (.strong cfg.target) targetRelease cell value loaded
        have old := subheap cell value releasedOld
        change CellOwners.lookup state.cells cell = some value at old
        have child : cell ∈ childCells state := by
          rcases replacement_has_only_old_or_new_members cells index previous cell member with saved | prior
          · subst cell
            unfold childCells
            apply List.mem_append.mpr
            refine Or.inr (List.mem_flatMap.mpr ⟨state.selected, List.mem_finRange _, List.mem_append.mpr (Or.inr ?_)⟩)
            rw [pending]; exact List.mem_cons_self
          · exact source_shape_is_an_existing_child_inventory state cells (by simp only [shape, view]) cell prior
        have plain := List.all_eq_true.mp valid.children cell child
        rw [old] at plain
        change noStrongPayload (CellOwners.lookup releasedTarget.cells cell) = true
        rw [loaded]; exact plain
      rcases plain_batch_is_total_for_its_actual_inventory cfg (ArrayLocal.replace cells index previous)
        (fun query => holders detachedView query) detachedView core.1.occupied counts childPlain with ⟨after, completed⟩
      refine ⟨after, ?_⟩
      simp only [MixedLifetime.leave, pending, Bind.bind, prepared, Option.bind_some, targetRelease,
        decide_eq_true retiring, ↓reduceIte]
      exact completed
    · refine ⟨releasedTarget, ?_⟩
      simp only [MixedLifetime.leave, pending, Bind.bind, prepared, Option.bind_some, targetRelease,
        decide_eq_false retiring, Bool.false_eq_true, ↓reduceIte]


theorem hash_pop_is_total {size : Nat} (cfg : Config) (state : State size)
    (previous : Nat) (rest : List MixedLifetime.Frame) (valid : Valid cfg state)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest) :
    ∃ after, MixedLifetime.leave cfg state = some after := by
  let staged := prepareHashExit state previous rest
  let outgoing := (state.tasks state.selected).binding
  have root : outgoing ∈ roots state := by
    unfold roots
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨state.selected, List.mem_finRange _, List.mem_cons_self⟩))
  rcases current_root_has_a_payload cfg state valid.occupied valid.counted outgoing root with ⟨value, loaded⟩
  have positive : 0 < OwnershipCounters.get cfg.keys state.holders outgoing :=
    of_decide_eq_true ((valid.occupied outgoing).symm.trans (by rw [loaded]; rfl))
  rcases CellArenaLaws.positive_holder_release_is_total cfg.keys state.holders state.cells outgoing valid.occupied positive with
    ⟨result, kernel⟩
  let detachedState : State size := { staged with cells := result.storage, holders := result.holders }
  have native : detach cfg outgoing staged = some (detachedState, result.detached) := by
    change (CellArenaLaws.kernel cfg.keys state.holders outgoing state.cells).map _ = _
    rw [kernel]; rfl
  have control := MixedLifetimeLaws.scalar_detachment_keeps_control cfg outgoing staged detachedState result.detached native
  have safe := actual_detachment_keeps_occupancy_and_exact_delta cfg staged detachedState outgoing result.detached valid.occupied native
  have counted : ∀ query, OwnershipCounters.get cfg.keys detachedState.holders query = holders detachedState query := by
    intro query
    have gap := hash_pop_transfers_the_saved_holder state previous rest pending query
    have delta := safe.2.1 query
    have rootsSame := task_and_canonical_fields_determine_holder_inventory staged detachedState control.1 control.2.2.2.1 query
    have before := valid.counted query
    change OwnershipCounters.get cfg.keys detachedState.holders query + (if query = outgoing then 1 else 0) =
      OwnershipCounters.get cfg.keys state.holders query at delta
    change holders staged query + (if query = outgoing then 1 else 0) = holders state query at gap
    omega
  have nativeLeave : MixedLifetime.leave cfg state = (match result.detached with
      | none => some detachedState | some old => releaseValue cfg old detachedState) := by
    simp only [MixedLifetime.leave, pending]
    change releaseCell cfg outgoing staged = _
    simp only [releaseCell, Bind.bind, native, Option.bind_some]
    rfl
  cases old : result.detached with
  | none => exact ⟨detachedState, by rw [nativeLeave, old]⟩
  | some oldValue =>
      cases oldValue with
      | undef | text _ | weak _ => exact ⟨detachedState, by rw [nativeLeave, old]; rfl⟩
      | strong target =>
          have stored : CellOwners.lookup state.cells outgoing = some (.strong target) := by
            have casesOfStorage := HolderDetach.successful_detachment_storage_cases cfg.keys state.holders outgoing state.cells CellOwners.lookup
              (fun cells cell => cells.set cell none) result kernel
            rcases casesOfStorage with nonfinal | ⟨actual, actualEq, read, _⟩
            · rw [old] at nonfinal; cases nonfinal.1
            · rw [old] at actualEq
              cases actualEq; exact read
          have permitted := CellArenaLaws.all_cells_implies_payload_lookup state.cells _ valid.admitted outgoing (.strong target) stored
          change decide (target = cfg.target) = true at permitted
          have correct := of_decide_eq_true permitted
          subst target
          have ownerGap : owners cfg staged = owners cfg detachedState + 1 := by
            have balance := safe.2.2 cfg.target
            rw [old] at balance
            simp only [CellArenaLaws.detachedOwner, WeakSlots.owns, ↓reduceIte] at balance
            unfold owners
            rw [control.1]
            omega
          have objects : OwnershipCounters.get TargetLifetime.encoding detachedState.objects () = owners cfg detachedState + 1 := by
            rw [control.2.1]
            change OwnershipCounters.get TargetLifetime.encoding state.objects () = _
            rw [valid.objects, ← hash_pop_removes_no_independent_object_hold cfg state previous rest pending]
            exact ownerGap
          have beforePositive : 0 < owners cfg state := by
            have unchanged := hash_pop_removes_no_independent_object_hold cfg state previous rest pending
            change owners cfg staged = owners cfg state at unchanged
            omega
          have canonicalSome : detachedState.canonical.isSome = true := by
            rw [control.2.2.2.1]
            exact valid.canonical.trans (valid.live.trans (decide_eq_true beforePositive))
          cases source : detachedState.canonical with
          | none => rw [source] at canonicalSome; cases canonicalSome
          | some cells =>
              have subheap : CellArenaLaws.Subheap state.cells detachedState.cells := native_detachment_is_a_subheap cfg staged detachedState outgoing result.detached native
              have plain := retained_canonical_inventory_stays_plain cfg state detachedState valid safe.1 counted control.2.2.2.1 subheap cells source
              rcases pending_target_release_is_total cfg detachedState cells source safe.1 counted objects plain with ⟨after, completed⟩
              exact ⟨after, by rw [nativeLeave, old]; exact completed⟩

theorem every_nonempty_safe_stack_can_pop {size : Nat} (cfg : Config)
    (state : State size) (valid : Valid cfg state) (safe : Safe state)
    (nonempty : (state.tasks state.selected).pending ≠ []) : ∃ after, MixedLifetime.leave cfg state = some after := by
  cases pending : (state.tasks state.selected).pending with
  | nil => exact False.elim (nonempty pending)
  | cons frame rest =>
      cases frame with
      | hash previous => exact hash_pop_is_total cfg state previous rest valid pending
      | array target selector previous =>
          have correct := valid.frameTargets state.selected (.array target selector previous)
            (by rw [pending]; exact List.mem_cons_self)
          change target = cfg.target at correct
          subst target
          exact array_pop_is_total_for_safe_selectors cfg state selector previous rest valid safe pending


theorem successful_pop_keeps_selected_task {size : Nat} (cfg : Config)
    (state after : State size) (completed : MixedLifetime.leave cfg state = some after) : after.selected = state.selected := by
  cases pending : (state.tasks state.selected).pending with
  | nil => simp only [MixedLifetime.leave, pending] at completed; cases completed
  | cons frame rest =>
      cases frame with
      | hash previous =>
          simp only [MixedLifetime.leave, pending, releaseCell, Bind.bind, Option.bind_eq_some_iff] at completed
          rcases completed with ⟨⟨detachedState, old⟩, native, completed⟩
          have control := MixedLifetimeLaws.scalar_detachment_keeps_control cfg _ _ detachedState old native
          cases old with
          | none => cases completed; exact control.2.2.2.2.1
          | some value => exact (value_release_keeps_task_map_and_selector cfg detachedState after value completed).2.trans control.2.2.2.2.1
      | array target selector previous =>
          simp only [MixedLifetime.leave, pending, Bind.bind, Option.bind_eq_some_iff] at completed
          rcases completed with ⟨⟨released, restored, retire⟩, prepared, releasedTarget, targetRelease, completed⟩
          have targetControl := value_release_keeps_task_map_and_selector cfg released releasedTarget (.strong target) targetRelease
          unfold prepareArrayExit at prepared
          simp only [Bind.bind, Option.bind_eq_some_iff] at prepared
          rcases prepared with ⟨cells, _, index, _, outgoing, _, afterPlain, plainRelease, same⟩
          cases same
          have plainControl := MixedLifetimeLaws.plain_release_keeps_control cfg outgoing _ released plainRelease
          have selected : releasedTarget.selected = state.selected := targetControl.2.trans plainControl.2.2.2.2.1
          split at completed
          · exact (MixedLifetimeLaws.plain_batch_keeps_control cfg _ _ after completed).2.2.2.2.1.trans selected
          · cases completed; exact selected

theorem successful_pop_decrements_pending_length {size : Nat} (cfg : Config)
    (state after : State size) (valid : Valid cfg state)
    (completed : MixedLifetime.leave cfg state = some after) :
    (after.tasks after.selected).pending.length + 1 = (state.tasks state.selected).pending.length := by
  have selected := successful_pop_keeps_selected_task cfg state after completed
  cases pending : (state.tasks state.selected).pending with
  | nil => simp only [MixedLifetime.leave, pending] at completed; cases completed
  | cons frame rest =>
      cases frame with
      | hash previous =>
          have core := hash_pop_restores_ownership_boundary cfg state after previous rest valid pending completed
          rw [core.2.1, selected]
          simp only [prepareHashExit, setTask, ↓reduceIte, List.length_cons]
      | array target selector previous =>
          rcases actual_array_pop_has_finished_task_map cfg state after target selector previous rest pending completed with
            ⟨cells, index, _, tasks⟩
          rw [tasks, selected]
          simp only [setTask, ↓reduceIte, finishedTask, restoredTask, List.length_cons]

theorem finite_safe_stack_unwinds_completely {size : Nat} (cfg : Config) (fuel : Nat)
    (state : State size) (valid : Valid cfg state) (safe : Safe state)
    (length : (state.tasks state.selected).pending.length = fuel) :
    ∃ after, MixedLifetimeSchedules.run cfg (List.replicate fuel (.leave : MixedLifetimeSchedules.Action size)) state = some after ∧
      Valid cfg after ∧ Safe after ∧ (after.tasks after.selected).pending = [] ∧ after.selected = state.selected := by
  induction fuel generalizing state with
  | zero =>
      have empty : (state.tasks state.selected).pending = [] := List.length_eq_zero_iff.mp length
      exact ⟨state, rfl, valid, safe, empty, rfl⟩
  | succ fuel ih =>
      have nonempty : (state.tasks state.selected).pending ≠ [] := by intro empty; rw [empty] at length; cases length
      rcases every_nonempty_safe_stack_can_pop cfg state valid safe nonempty with ⟨next, executed⟩
      have nextValid := MixedLifetimeSchedules.every_successful_command_preserves_full_ownership cfg .leave state next valid executed
      have nextSafe := every_successful_command_preserves_selector_safety cfg .leave state next valid safe executed
      have gap := successful_pop_decrements_pending_length cfg state next valid executed
      have remaining : (next.tasks next.selected).pending.length = fuel := by omega
      rcases ih next nextValid nextSafe remaining with ⟨after, completed, afterValid, afterSafe, empty, selected⟩
      refine ⟨after, ?_, afterValid, afterSafe, empty, selected.trans (successful_pop_keeps_selected_task cfg state next executed)⟩
      simp only [List.replicate_succ, MixedLifetimeSchedules.run, MixedLifetimeSchedules.step, executed, Option.bind_some, completed]


theorem empty_stacks_have_safe_selectors {size : Nat} (state : State size)
    (empty : ∀ who, (state.tasks who).pending = []) : Safe state := by
  intro who target selector previous member
  rw [empty who] at member
  cases member

theorem completed_program_from_empty_stacks_can_always_unwind_selected_task {size : Nat}
    (cfg : Config) (actions : List (MixedLifetimeSchedules.Action size)) (state middle : State size)
    (valid : Valid cfg state) (empty : ∀ who, (state.tasks who).pending = [])
    (completed : MixedLifetimeSchedules.run cfg actions state = some middle) :
    ∃ after, MixedLifetimeSchedules.run cfg
      (List.replicate (middle.tasks middle.selected).pending.length .leave) middle = some after ∧
      Valid cfg after ∧ Safe after ∧ (after.tasks after.selected).pending = [] ∧ after.selected = middle.selected := by
  have admitted := finite_schedules_preserve_reachable_selectors cfg actions state middle valid
    (empty_stacks_have_safe_selectors state empty) completed
  exact finite_safe_stack_unwinds_completely cfg _ middle admitted.1 admitted.2 rfl

def malformed : State 1 := bootstrap MixedLifetimeExamples.config
  [some (.text "parent"), some (.text "child")] [1]
  (fun _ => {
    binding := 0, view := some [1], arrayDepth := 1
    pending := [.array MixedLifetimeExamples.config.target (.fromStart 9) 1] }) 0

theorem ownership_alone_does_not_guarantee_executable_selectors :
    Valid MixedLifetimeExamples.config malformed ∧ ¬ Safe malformed ∧
      MixedLifetime.leave MixedLifetimeExamples.config malformed = none := by
  have counts := MixedLifetimeLaws.canonical_inventory_certificate MixedLifetimeExamples.config malformed (by rfl)
  refine ⟨?_, ?_, rfl⟩
  · refine ⟨counts, ?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · intro cell
      rw [counts]
      rcases cell with _ | (_ | cell) <;> rfl
    · intro who
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who; rfl
    · intro who
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who; rfl
    · intro who frame member
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who
      have same : frame = .array MixedLifetimeExamples.config.target (.fromStart 9) 1 := List.mem_singleton.mp member
      subst frame; rfl
  · intro safe
    rcases safe 0 MixedLifetimeExamples.config.target (.fromStart 9) 1 (by exact List.mem_cons_self) with
      ⟨cells, index, view, resolved⟩
    have same : cells = [1] := Option.some.inj view.symm
    subst cells
    cases resolved

end PerlLocal.MixedLifetimeTotality
