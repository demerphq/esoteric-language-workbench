import PerlLocal.ViewAdmission
import PerlLocal.ViewLifetimeExamples

/-! Async policy controls; these are not ordinary Perl oracle comparisons. -/
namespace PerlLocal.ViewAdmissionExamples
open ViewLifetime ViewLifetimeExamples

def admissionPrefix : List (ViewAdmission.Action 2) := [
  .view (.rebind (.fromStart 2) "A"),
  .view (.capture (.fromStart 2)), .view .dropValue,
  .view (.select b), .view (.rebind (.fromStart 2) "B"),
  .view (.enter (.fromStart 2) "temporary"), .view (.select a)]

def localizedDonor := ViewAdmission.run config admissionPrefix (initial a)

theorem donor_local_is_not_inherited :
    (localizedDonor.bind (ViewAdmission.fromStrong config b 0)) = none ∧
    (localizedDonor.bind (ViewAdmission.fromWeak config b 0)) = none := by
  exact ⟨rfl, rfl⟩

def ready : List (ViewAdmission.Action 2) := admissionPrefix ++ [
  .view (.select b), .view .leave, .view (.select a)]

def acquired := ViewAdmission.run config (ready ++ [.weak b 0]) (initial a)

theorem fresh_view_and_escaped_old_cell_are_distinct :
    (acquired.map fun state => readAt state a 2) = some (some "B") ∧
    (acquired.map fun state => readCaptured state a 0) = some (some "A") ∧
    (acquired.map fun state => (state.tasks a).values) = some [.strong config.target] ∧
    (acquired.map fun state => (state.tasks a).frames) = some [] ∧
    (acquired.map fun state => (state.tasks b).values) = some [.strong config.target] ∧
    (acquired.map fun state => state.events) = some [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem live_strong_and_weak_admission_agree :
    (ViewAdmission.run config ready (initial a)).bind (ViewAdmission.fromStrong config b 0) = acquired := by rfl

theorem readmission_is_not_a_payload_copy :
    (acquired.bind (ViewLifetime.write (.fromStart 2) "shared")).map
      (fun state => (readAt state a 2, readAt state b 2, readCaptured state a 0)) =
    some (some "shared", some "shared", some "A") := by rfl

def finish : List (ViewAdmission.Action 2) := ready ++ [
  .weak b 0, .view (.write (.fromStart 2) "shared"),
  .view (.rebind (.fromStart 2) "Anew"), .view .dropValue,
  .view (.select b), .view .dropValue, .view (.select a)]

def retired := ViewAdmission.run config finish (initial a)

theorem final_release_uses_actual_remaining_view_and_keeps_escaped_cell :
    (retired.map fun state => state.events) = some [.destroy config.target (.text "shared")] ∧
    (retired.map fun state => weak state) = some .undef ∧
    (retired.map fun state => (readAt state a 2, readAt state b 2, readCaptured state a 0)) =
      some (none, none, some "A") ∧
    (retired.map fun state => state.arena.cells) =
      some [none, none, none, some (.text "A"), none, none, none] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem readmitted_schedule_preserves_all_ownership_caches (after : State 2)
    (completed : ViewAdmission.run config finish (initial a) = some after) : Valid config after :=
  ViewAdmission.finite_schedules_with_admission_preserve_ownership config finish (initial a) after
    (initial_views_and_shared_arena_are_valid a) completed

theorem final_escaped_cell_release_adds_no_destructor :
    (retired.bind (ViewLifetime.dropCapture config)).map (fun state => (state.arena.cells, state.events)) =
      some ([none, none, none, none, none, none, none], [.destroy config.target (.text "shared")]) := by rfl

theorem active_duplicate_admission_and_missing_donor_slot_are_rejected :
    (acquired.bind (ViewAdmission.fromWeak config b 0)) = none ∧
    ((ViewAdmission.run config ready (initial a)).bind (ViewAdmission.fromStrong config b 1)) = none := by
  exact ⟨rfl, rfl⟩

theorem wrong_generation_and_dead_target_cannot_upgrade :
    ((ViewAdmission.run config ready (initial a)).bind fun state =>
      ViewAdmission.fromWeak config b 0 { state with observer := { index := config.target.index, generation := 99 } }) = none ∧
    (retired.bind (ViewAdmission.fromWeak config b 0)) = none ∧
    (retired.bind (ViewAdmission.fromStrong config b 0)) = none ∧
    (retired.bind (ViewAdmission.upgradeActive config)) = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def frameOnly := ViewAdmission.run config [
  .view (.enter (.fromStart 2) "local"), .view .dropValue] (initial a)

theorem active_frame_only_upgrade_preserves_its_private_local :
    (frameOnly.map fun state => (state.tasks a).values) = some [] ∧
    (frameOnly.bind (ViewAdmission.upgradeActive config)).map
      (fun state => (readAt state a 2, readAt state b 2, (state.tasks a).values,
        state.arena.holders, state.arena.cells)) =
    frameOnly.map (fun state => (some "local", some "old", [.strong config.target],
      state.arena.holders, state.arena.cells)) := by
  exact ⟨rfl, rfl⟩

def duplicateReadmission := do
  let state ← ViewLifetime.dropValue config (select a duplicatePositions)
  ViewAdmission.fromStrong config b 0 state

theorem duplicate_positions_are_attached_with_multiplicity :
    (duplicateReadmission.map fun state => TextArena.count config.keys state.arena 2) = some 4 ∧
    (duplicateReadmission.map fun state => objectOwners state) = some 2 := by
  exact ⟨rfl, rfl⟩

theorem complete_readmission_and_teardown_schedule_is_valid :
    ∃ after, ViewAdmission.run config finish (initial a) = some after ∧ Valid config after ∧
      after.events = [.destroy config.target (.text "shared")] ∧ readCaptured after a 0 = some "A" := by
  let after := retired.getD (initial a)
  have executed : ViewAdmission.run config finish (initial a) = some after := by rfl
  exact ⟨after, executed, readmitted_schedule_preserves_all_ownership_caches after executed, rfl, rfl⟩


end PerlLocal.ViewAdmissionExamples
