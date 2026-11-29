import PerlLocal.WritableParentView
import PerlLocal.SharedParentViewExamples

namespace PerlLocal.WritableParentViewExamples
open WritableParentView
open ViewLifetimeExamples (config a b)
set_option maxRecDepth 32768

def initial : WritableParentView.State 2 := { shared := SharedParentViewExamples.initial }

theorem initial_is_valid : Valid config initial := SharedParentViewExamples.initial_shared_cell_and_views_are_valid

def cleared := writePlain config 0 .undef initial

theorem overwrite_destroys_array_but_keeps_an_occupied_undef_cell :
    (cleared.map fun state => (load 0 state, state.shared.aliases,
      state.shared.core.events, ViewLifetime.weak state.shared.core,
      state.shared.core.arena.cells, state.shared.core.selected)) =
    some (some .undef, [a,b], [.destroy config.target (.text "old")], .undef,
      [none,none,none], a.succ) ∧
    ((cleared.bind (taskStep config (.select b))).map (load 1)) = some (some .undef) := by
  exact ⟨rfl, rfl⟩

def clearSchedule : List (Action 2) := [.plain 0 .undef, .dropAlias 0,
  .task (.select b), .dropAlias 0]
def clearDone := run config clearSchedule initial

theorem occupied_plain_cell_detaches_without_repeating_destruction :
    (clearDone.map fun state => (load 0 state, state.shared.aliases, state.plain,
      state.shared.core.events, ViewLifetime.objectOwners state.shared.core)) =
    some (none, [], none, [.destroy config.target (.text "old")], 0) := by rfl

def during : List (Action 2) := [
  .copy 0, .task (.enter (.fromStart 2) "temp"), .task .dropValue,
  .plain 0 (.text "replacement")]
def duringState := run config during initial

theorem overwrite_preserves_the_surviving_local_frame :
    (duringState.map fun state => (load 0 state,
      ViewLifetime.readAt state.shared.core a.succ 2,
      (state.shared.core.tasks a.succ).values,
      ViewLifetime.objectOwners state.shared.core,
      state.shared.core.events, ViewLifetime.weak state.shared.core)) =
    some (some (.text "replacement"), some "temp", [], 1, [], .object config.target true) := by rfl

def frameDone := run config (during ++ [.task .leave]) initial

theorem frame_exit_restores_before_destruction_with_plain_parent_still_alive :
    (frameDone.map fun state => (load 0 state, state.shared.core.events,
      state.shared.core.arena.cells, ViewLifetime.weak state.shared.core,
      state.shared.core.selected, state.shared.aliases)) =
    some (some (.text "replacement"), [.destroy config.target (.text "old")],
      [none,none,none,none], .undef, a.succ, [a,b]) := by rfl

def ownedLocal : List (Action 2) := [
  .copy 0, .task (.enter (.fromStart 2) "temp"), .plain 0 .undef]
def ownedLocalState := run config ownedLocal initial

theorem reinstall_rejects_pending_donor_local :
    (ownedLocalState.bind (writeCopied config 0 0)) = none := by rfl

def ready : List (Action 2) := ownedLocal ++ [
  .task .leave, .task (.rebind (.fromStart 2) "committed")]
def beforeReinstall := run config ready initial
def reinstalled := beforeReinstall.bind (writeCopied config 0 0)

theorem reinstall_uses_actual_unlocalized_copy_and_keeps_alias_count :
    (reinstalled.map fun state => (load 0 state,
      ViewLifetime.readAt state.shared.core SharedParentView.source 2,
      ViewLifetime.readAt state.shared.core a.succ 2,
      ViewLifetime.objectOwners state.shared.core, state.shared.aliases,
      state.shared.core.selected, state.shared.core.events)) =
    some (some (.strong config.target), some "committed", some "committed", 2,
      [a,b], a.succ, []) ∧
    (beforeReinstall.map fun state => ViewLifetime.objectOwners state.shared.core) = some 1 := by
  exact ⟨rfl, rfl⟩

def reinstallSchedule : List (Action 2) := ready ++ [
  .copied 0 0, .task .dropValue, .dropAlias 0, .task (.select b), .dropAlias 0]
def reinstallDone := run config reinstallSchedule initial

theorem final_reinstalled_parent_observes_the_admitted_committed_view :
    (reinstallDone.map fun state => (state.shared.core.events,
      state.shared.core.arena.cells, state.shared.core.selected, load 0 state)) =
    some ([.destroy config.target (.text "committed")],
      [none,none,none,none,none], b.succ, none) := by rfl

theorem sole_owner_self_assignment_keeps_the_entire_state :
    writeSelf 0 initial = some initial ∧ ViewLifetime.objectOwners initial.shared.core = 1 ∧
    ViewLifetime.weak initial.shared.core = .object config.target true ∧ initial.shared.core.events = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem same_target_copied_assignment_preserves_the_existing_source_view :
    (reinstalled.bind (writeCopied config 0 0)) = reinstalled := by rfl

theorem dead_or_missing_donor_and_unauthorized_writes_fail :
    (cleared.bind (writeCopied config 0 0)) = none ∧
    writePlain config 1 .undef initial = none ∧ writeSelf 1 initial = none ∧
    writePlain config 2 (.text "missing") initial = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem complete_writable_schedules_succeed_and_preserve_ownership :
    (∃ after, run config clearSchedule initial = some after ∧ Valid config after) ∧
    (∃ after, run config reinstallSchedule initial = some after ∧ Valid config after) ∧
    (∃ after, run config (during ++ [.task .leave]) initial = some after ∧ Valid config after) := by
  refine ⟨?_, ?_, ?_⟩
  · let after := clearDone.getD initial
    have executed : run config clearSchedule initial = some after := by rfl
    exact ⟨after, executed, finite_writable_schedules_preserve_cell_and_view_ownership config clearSchedule initial after initial_is_valid executed⟩
  · let after := reinstallDone.getD initial
    have executed : run config reinstallSchedule initial = some after := by rfl
    exact ⟨after, executed, finite_writable_schedules_preserve_cell_and_view_ownership config reinstallSchedule initial after initial_is_valid executed⟩
  · let after := frameDone.getD initial
    have executed : run config (during ++ [.task .leave]) initial = some after := by rfl
    exact ⟨after, executed, finite_writable_schedules_preserve_cell_and_view_ownership config _ initial after initial_is_valid executed⟩

def sequential : WritableParentView.State 2 := { shared := { SharedParentViewExamples.initial with aliases := [a,a] } }
def seqClear := writePlain config 1 .undef sequential
def seqClearDone := run config [.plain 1 .undef, .dropAlias 0, .dropAlias 0] sequential
def seqFrame := run config [.copy 0, .task (.enter (.fromStart 2) "temp"),
  .task .dropValue, .plain 1 (.text "replacement")] sequential
def seqFrameExit := seqFrame.bind (taskStep config .leave)
def seqFrameDone := seqFrameExit.bind fun state => run config [.dropAlias 0, .dropAlias 0] state

def seqReinstall := run config [.copy 0, .plain 1 .undef,
  .task (.write (.fromStart 2) "committed"), .copied 1 0] sequential

def seqReinstallDone := seqReinstall.bind fun state => run config [.task .dropValue, .dropAlias 0, .dropAlias 0] state
def seqSelf := writeAlias 1 0 sequential
def seqSelfDone := seqSelf.bind fun state => run config [.dropAlias 0, .dropAlias 0] state

def life (state : WritableParentView.State 2) : String := SharedParentViewExamples.life state.shared

def describe (slot : Nat) (state : WritableParentView.State 2) : String :=
  match load slot state with
  | some .undef => "undef"
  | some (.text text) => text
  | some _ => "value"
  | none => "absent"

def events (before after : WritableParentView.State 2) : String :=
  ViewLifetimeExamples.events before.shared.core after.shared.core

def observations148 : String :=
  match seqClear, seqClearDone, seqFrame, seqFrameExit, seqFrameDone,
      seqReinstall, seqReinstallDone, seqSelf, seqSelfDone with
  | some cleared, some clearDone, some frame, some exited, some frameDone,
      some reinstalled, some reinstallDone, some self, some selfDone =>
      events sequential cleared ++ "clear=" ++ describe 0 cleared ++ "/" ++ describe 1 cleared ++
      " weak=" ++ life cleared ++ " " ++ events cleared clearDone ++ "done\n" ++
      events sequential frame ++ "frame=" ++ describe 0 frame ++ "/" ++
      (ViewLifetime.readWeak config frame.shared.core a.succ 2).getD "undef" ++ " " ++
      events frame exited ++ "after=" ++ describe 0 exited ++ "/" ++ life exited ++ " " ++
      events exited frameDone ++ "done\n" ++
      events sequential reinstalled ++ "reinstall=" ++ (read config 0 2 reinstalled).getD "undef" ++ "/" ++
      (ViewLifetime.readAt reinstalled.shared.core a.succ 2).getD "undef" ++ " " ++
      events reinstalled reinstallDone ++ "done=" ++ life reinstallDone ++ "\n" ++
      events sequential self ++ "self=" ++ (match load 0 self with | some (.strong _) => "array" | _ => "other") ++ "/" ++ life self ++ " " ++
      events self selfDone ++ "done=" ++ life selfDone ++ "\n"
  | _, _, _, _, _, _, _, _, _ => "out-of-model\n"

theorem sequential_writable_parent_matches_probe148 : observations148 =
    "D(old) clear=undef/undef weak=gone done\nframe=replacement/temp D(old) after=replacement/gone done\nreinstall=committed/committed D(committed) done=gone\nself=array/live D(old) done=gone\n" := by rfl


theorem same_cell_assignment_rejects_foreign_source_or_destination :
    writeAlias 1 0 initial = none ∧ writeAlias 0 1 initial = none ∧
    writeAlias 1 0 sequential = some sequential := by
  exact ⟨rfl, rfl, rfl⟩


end PerlLocal.WritableParentViewExamples
