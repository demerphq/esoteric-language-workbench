import PerlLocal.MixedLifetimeSchedules

/-! Selector provenance is separate from ownership. Valid alone does not
promise an executable pending selector; reachable fixed-shape states do. -/
namespace PerlLocal.MixedLifetimeSelectors
open MixedLifetime MixedLifetimePreservation MixedLifetimeRelease MixedLifetimeScopes
open MixedLifetimeArrayEntry MixedLifetimeArrayExit MixedLifetimeSchedules

def TaskSafe (task : MixedLifetime.Task) : Prop :=
  ∀ target selector previous, .array target selector previous ∈ task.pending →
    ∃ cells index, task.view = some cells ∧ ArrayLocal.resolveIndex selector cells.length = some index

def Safe (state : State size) : Prop := ∀ who, TaskSafe (state.tasks who)

theorem replacing_one_safe_task_keeps_all_selectors_safe {size : Nat}
    (state : State size) (next : MixedLifetime.Task) (safe : Safe state) (nextSafe : TaskSafe next) :
    Safe (setTask state next) := by
  intro who
  by_cases selected : who = state.selected
  · subst who; simpa only [setTask, ↓reduceIte] using nextSafe
  · simpa only [setTask, ite_eq_right selected] using safe who

theorem view_and_pending_determine_selector_safety (before after : MixedLifetime.Task)
    (view : after.view = before.view) (pending : after.pending = before.pending)
    (safe : TaskSafe before) : TaskSafe after := by
  intro target selector previous member
  rw [pending] at member
  rcases safe target selector previous member with ⟨cells, index, loaded, resolved⟩
  exact ⟨cells, index, view.trans loaded, resolved⟩

theorem value_release_keeps_task_map_and_selector {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : releaseValue cfg value state = some after) :
    after.tasks = state.tasks ∧ after.selected = state.selected := by
  cases value with
  | undef | text _ | weak _ => cases completed; exact ⟨rfl, rfl⟩
  | strong target =>
      simp only [releaseValue] at completed
      split at completed
      · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
        rcases completed with ⟨⟨counter, last⟩, _, completed⟩
        cases last with
        | false => cases completed; exact ⟨rfl, rfl⟩
        | true =>
            simp only [↓reduceIte, Option.bind_eq_some_iff] at completed
            rcases completed with ⟨cells, _, completed⟩
            have control := MixedLifetimeLaws.plain_batch_keeps_control cfg cells _ after completed
            exact ⟨control.1, control.2.2.2.2.1⟩
      · cases completed

theorem array_entry_preserves_selector_safety {size : Nat} (cfg : Config)
    (state after : State size) (selector : ArrayLocal.Selector) (text : String)
    (safe : Safe state) (completed : enterArray cfg selector text state = some after) : Safe after := by
  rcases actual_entry_has_one_frame_and_one_fresh_cell cfg state after selector text completed with
    ⟨cells, index, previous, source, loaded, resultEq, _, resolved⟩
  subst after
  change Safe (setTask state (prepare cfg state cells index previous selector))
  apply replacing_one_safe_task_keeps_all_selectors_safe state _ safe
  intro target savedSelector savedCell member
  simp only [prepare] at member
  rcases List.mem_cons.mp member with same | old
  · cases same
    exact ⟨ArrayLocal.replace cells index state.cells.length, index, rfl,
      by rw [ArrayLocal.replace_keeps_length]; exact resolved⟩
  · rcases safe state.selected target savedSelector savedCell old with ⟨oldCells, oldIndex, oldView, oldResolved⟩
    have same : oldCells = cells := by simpa only [shape, oldView, Option.some.injEq] using source
    subst oldCells
    exact ⟨ArrayLocal.replace cells index state.cells.length, oldIndex, rfl,
      by rw [ArrayLocal.replace_keeps_length]; exact oldResolved⟩

theorem hash_entry_preserves_selector_safety {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value) (safe : Safe state)
    (completed : enterHash cfg value state = some after) : Safe after := by
  rw [entering_hash_has_one_actual_allocation cfg state after value completed]
  change Safe (setTask state (prepareHash state state.cells.length))
  apply replacing_one_safe_task_keeps_all_selectors_safe state _ safe
  intro target selector previous member
  change .array target selector previous ∈ .hash (state.tasks state.selected).binding :: (state.tasks state.selected).pending at member
  have old := (List.mem_cons.mp member).resolve_left (by intro impossible; cases impossible)
  exact safe state.selected target selector previous old

theorem hash_pop_preserves_selector_safety {size : Nat} (cfg : Config)
    (state after : State size) (previous : Nat) (rest : List MixedLifetime.Frame)
    (valid : Valid cfg state) (safe : Safe state)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest)
    (completed : MixedLifetime.leave cfg state = some after) : Safe after := by
  have core := hash_pop_restores_ownership_boundary cfg state after previous rest valid pending completed
  change ∀ who, TaskSafe (after.tasks who)
  rw [core.2.1]
  apply replacing_one_safe_task_keeps_all_selectors_safe state _ safe
  intro target selector previous member
  exact safe state.selected target selector previous (by rw [pending]; exact List.mem_cons_of_mem _ member)


theorem array_frame_member_has_positive_hold (frames : List MixedLifetime.Frame)
    (target : WeakSlots.Handle) (selector : ArrayLocal.Selector) (previous : Nat)
    (member : .array target selector previous ∈ frames) : 0 < (frames.map MixedLifetime.Frame.arrayHold).sum := by
  induction frames with
  | nil => cases member
  | cons frame rest ih =>
      rcases List.mem_cons.mp member with same | tail
      · subst frame
        simp only [List.map_cons, List.sum_cons, MixedLifetime.Frame.arrayHold]; omega
      · have positive := ih tail
        simp only [List.map_cons, List.sum_cons]; omega

theorem actual_array_pop_has_finished_task_map {size : Nat} (cfg : Config)
    (state after : State size) (target : WeakSlots.Handle) (selector : ArrayLocal.Selector)
    (previous : Nat) (rest : List MixedLifetime.Frame)
    (pending : (state.tasks state.selected).pending = .array target selector previous :: rest)
    (completed : MixedLifetime.leave cfg state = some after) :
    ∃ cells index, (state.tasks state.selected).view = some cells ∧
      after.tasks = (setTask state (finishedTask state cells index previous rest
        (decide ((state.tasks state.selected).arrayDepth = 1)))).tasks := by
  simp only [MixedLifetime.leave, pending, Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨released, restored, retire⟩, prepared, releasedTarget, targetRelease, completed⟩
  have targetControl := value_release_keeps_task_map_and_selector cfg released releasedTarget (.strong target) targetRelease
  unfold prepareArrayExit at prepared
  simp only [Bind.bind, Option.bind_eq_some_iff] at prepared
  rcases prepared with ⟨cells, view, index, _, outgoing, _, afterPlain, plainRelease, same⟩
  cases same
  let staged := setTask state (restoredTask state cells index previous rest)
  have plainControl := MixedLifetimeLaws.plain_release_keeps_control cfg outgoing staged released plainRelease
  have targetTasks : releasedTarget.tasks = staged.tasks := targetControl.1.trans plainControl.1
  have targetSelected : releasedTarget.selected = state.selected := targetControl.2.trans plainControl.2.2.2.2.1
  refine ⟨cells, index, view, ?_⟩
  split at completed
  · rename_i retiring
    change decide ((state.tasks state.selected).arrayDepth = 1) = true at retiring
    have batchControl := MixedLifetimeLaws.plain_batch_keeps_control cfg _ _ after completed
    rw [batchControl.1]
    funext who
    dsimp only [setTask]
    rw [targetSelected, targetTasks]
    by_cases selected : who = state.selected
    · subst who
      simp only [staged, setTask, ↓reduceIte, finishedTask, restoredTask, retiring]
    · simp only [ite_eq_right selected, staged, setTask]
  · cases completed
    rw [targetTasks]
    have retiredFalse : decide ((state.tasks state.selected).arrayDepth = 1) = false := by
      rename_i notRetiring
      exact Bool.eq_false_iff.mpr notRetiring
    simp only [staged, finishedTask, restoredTask, retiredFalse, Bool.false_eq_true, ↓reduceIte]

theorem array_pop_preserves_selector_safety {size : Nat} (cfg : Config)
    (state after : State size) (target : WeakSlots.Handle) (selector : ArrayLocal.Selector)
    (previous : Nat) (rest : List MixedLifetime.Frame) (valid : Valid cfg state) (safe : Safe state)
    (pending : (state.tasks state.selected).pending = .array target selector previous :: rest)
    (completed : MixedLifetime.leave cfg state = some after) : Safe after := by
  rcases actual_array_pop_has_finished_task_map cfg state after target selector previous rest pending completed with
    ⟨cells, index, view, tasks⟩
  change ∀ who, TaskSafe (after.tasks who)
  rw [tasks]
  apply replacing_one_safe_task_keeps_all_selectors_safe state _ safe
  intro savedTarget savedSelector savedCell member
  change .array savedTarget savedSelector savedCell ∈ rest at member
  have prior : .array savedTarget savedSelector savedCell ∈ (state.tasks state.selected).pending := by
    rw [pending]; exact List.mem_cons_of_mem _ member
  rcases safe state.selected savedTarget savedSelector savedCell prior with ⟨oldCells, oldIndex, oldView, resolved⟩
  have same : oldCells = cells := Option.some.inj (oldView.symm.trans view)
  subst oldCells
  have remains := array_frame_member_has_positive_hold rest savedTarget savedSelector savedCell member
  have depth := valid.depths state.selected
  simp only [MixedLifetime.Task.frameOwners, pending, List.map_cons, List.sum_cons, MixedLifetime.Frame.arrayHold] at depth
  have notOne : (state.tasks state.selected).arrayDepth ≠ 1 := by omega
  refine ⟨ArrayLocal.replace cells index previous, oldIndex, ?_, ?_⟩
  · simp only [finishedTask, restoredTask, decide_eq_false notOne, Bool.false_eq_true, ↓reduceIte]
  · rw [ArrayLocal.replace_keeps_length]; exact resolved

theorem every_successful_command_preserves_selector_safety {size : Nat} (cfg : Config)
    (action : Action size) (state after : State size) (valid : Valid cfg state) (safe : Safe state)
    (completed : MixedLifetimeSchedules.step cfg action state = some after) : Safe after := by
  cases action with
  | observe =>
      unfold MixedLifetimeSchedules.step observeParent at completed
      simp only [Bind.bind, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, completed⟩
      cases value <;> simp only at completed
      all_goals first
      | cases completed
      | (split at completed <;> first | (cases completed; exact safe) | cases completed)
  | select who => cases completed; exact safe
  | capture =>
      unfold MixedLifetimeSchedules.step captureParent at completed
      simp only [Bind.bind, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, same⟩
      cases same
      change Safe (setTask state { state.tasks state.selected with captured := (state.tasks state.selected).binding :: (state.tasks state.selected).captured })
      apply replacing_one_safe_task_keeps_all_selectors_safe state _ safe
      exact view_and_pending_determine_selector_safety _ _ rfl rfl (safe state.selected)
  | write slot value =>
      unfold MixedLifetimeSchedules.step writeCaptured at completed
      simp only [Bind.bind, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨cell, _, old, _, acquired, acquisition, completed⟩
      rw [acquisition_changes_only_the_target_counter cfg state acquired value acquisition] at completed
      have tasks := (value_release_keeps_task_map_and_selector cfg _ after old completed).1
      change ∀ who, TaskSafe (after.tasks who)
      rw [tasks]; exact safe
  | hash value => exact hash_entry_preserves_selector_safety cfg state after value safe completed
  | array selector text => exact array_entry_preserves_selector_safety cfg state after selector text safe completed
  | leave =>
      cases pending : (state.tasks state.selected).pending with
      | nil => simp only [MixedLifetimeSchedules.step, MixedLifetime.leave, pending] at completed; cases completed
      | cons frame rest =>
          cases frame with
          | hash previous => exact hash_pop_preserves_selector_safety cfg state after previous rest valid safe pending completed
          | array target selector previous => exact array_pop_preserves_selector_safety cfg state after target selector previous rest valid safe pending completed

theorem finite_schedules_preserve_reachable_selectors {size : Nat} (cfg : Config)
    (actions : List (Action size)) (state after : State size) (valid : Valid cfg state) (safe : Safe state)
    (completed : MixedLifetimeSchedules.run cfg actions state = some after) : Valid cfg after ∧ Safe after := by
  induction actions generalizing state with
  | nil => cases completed; exact ⟨valid, safe⟩
  | cons action rest ih =>
      simp only [MixedLifetimeSchedules.run, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, executed, completed⟩
      exact ih next (every_successful_command_preserves_full_ownership cfg action state next valid executed)
        (every_successful_command_preserves_selector_safety cfg action state next valid safe executed) completed

end PerlLocal.MixedLifetimeSelectors
