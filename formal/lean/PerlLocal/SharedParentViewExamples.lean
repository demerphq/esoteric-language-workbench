import PerlLocal.SharedParentView
import PerlLocal.ViewLifetimeExamples

namespace PerlLocal.SharedParentViewExamples
open SharedParentView
open ViewLifetimeExamples (config a b cells)
set_option maxRecDepth 32768

def initialTask (context : Fin 3) : ViewLifetime.Task :=
  if context.val = 0 then { shape := some [0,1,2], values := [.strong config.target] }
  else { shape := none }

def initial : SharedParentView.State 2 := {
  core := ViewLifetime.bootstrap config cells initialTask a.succ
  aliases := [a,b]
  holders := OwnershipCounters.fromKeys TargetLifetime.encoding [(),()]
  selected := a }

theorem initial_shared_cell_and_views_are_valid : Valid config initial := by
  have counted := ViewLifetime.initialization_counts_admitted_views_once config cells initialTask a.succ
  have one := ViewLifetimeExamples.initial_views_and_shared_arena_are_valid (0 : Fin 1)
  refine ⟨⟨⟨?_, counted.1⟩, ⟨counted.2, ?_, ?_, ?_⟩⟩, rfl, rfl, rfl, rfl, rfl⟩
  · exact one.arena
  · intro task
    change (initialTask task).shape.isSome = decide (0 < (initialTask task).owners)
    unfold initialTask
    split <;> rfl
  · intro task value member
    change value ∈ (initialTask task).values at member
    unfold initialTask at member
    split at member
    · exact List.mem_singleton.mp member
    · cases member
  · change (if config.target = config.target then decide (0 < ViewLifetime.objectOwners initial.core) else false) = _
    simp only [↓reduceIte]

theorem two_readers_hold_one_array_owner :
    ViewLifetime.objectOwners initial.core = 1 ∧
    OwnershipCounters.get TargetLifetime.encoding initial.holders () = 2 ∧
    ViewLifetime.total (fun task : Fin 2 => (initial.core.tasks task.succ).owners) = 0 ∧
    read config 0 2 initial = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def acquired := copy config 0 initial

theorem actual_copy_adds_one_owner_and_one_view :
    (acquired.map fun state => (ViewLifetime.objectOwners state.core,
      OwnershipCounters.get TargetLifetime.encoding state.holders (),
      TextArena.count config.keys state.core.arena 2, read config 0 2 state)) =
    some (2, 2, 2, some "old") := by rfl

theorem additional_alias_changes_no_object_or_view :
    ((shareAlias 0 a initial).map fun state =>
      (ViewLifetime.objectOwners state.core, TextArena.count config.keys state.core.arena 2,
        OwnershipCounters.get TargetLifetime.encoding state.holders ())) = some (1,1,3) := by rfl

def activeLocal := acquired.bind (taskStep config (.enter (.fromStart 2) "temp"))

theorem parent_alias_dereference_uses_callers_local_view :
    (activeLocal.map fun state => (read config 0 2 state,
      ViewLifetime.readAt state.core a.succ 2,
      ViewLifetime.readAt state.core source 2)) = some (some "temp", some "temp", some "old") ∧
    ((activeLocal.bind (taskStep config (.select b))).map (read config 1 2)) = some none := by
  exact ⟨rfl, rfl⟩

def frameOnly := activeLocal.bind (taskStep config .dropValue)

theorem active_parent_copy_does_not_replace_frame_only_local :
    ((frameOnly.bind (copy config 0)).map fun state =>
      (read config 0 2 state, (state.core.tasks a.succ).values,
        TextArena.count config.keys state.core.arena 3)) =
    some (some "temp", [.strong config.target], 1) := by rfl

def privatePrefix : List (Action 2) := [
  .copy 0, .task (.rebind (.fromStart 2) "private")]

def taskLast : List (Action 2) := privatePrefix ++ [
  .drop, .task (.select b), .drop, .task (.select a), .task .dropValue]

def cellLast : List (Action 2) := privatePrefix ++ [
  .task .dropValue, .drop, .task (.select b), .drop]

def finishTaskLast := run config taskLast initial
def finishCellLast := run config cellLast initial

theorem last_actual_owner_selects_private_or_cell_source_view :
    (finishTaskLast.map fun state => (state.core.events, state.core.selected, ViewLifetime.weak state.core,
      state.core.arena.cells, payload state)) =
    some ([.destroy config.target (.text "private")], a.succ, .undef, [none,none,none,none], none) ∧
    (finishCellLast.map fun state => (state.core.events, state.core.selected, ViewLifetime.weak state.core,
      state.core.arena.cells, payload state)) =
    some ([.destroy config.target (.text "old")], b.succ, .undef, [none,none,none,none], none) := by
  exact ⟨rfl, rfl⟩

def parentGone := run config (privatePrefix ++ [.drop, .task (.select b), .drop]) initial

theorem last_cell_holder_does_not_destroy_a_task_owned_array :
    (parentGone.map fun state => (payload state, state.core.events, ViewLifetime.weak state.core,
      ViewLifetime.readAt state.core a.succ 2, state.core.arena.cells,
      ViewLifetime.objectOwners state.core)) =
    some (none, [], .object config.target true, some "private", [some (.text "a"),some (.text "b"),none,some (.text "private")], 1) := by rfl

theorem nonfinal_alias_release_keeps_the_entire_core :
    (acquired.bind (dropAlias config)).map (fun state => state.core) = acquired.map (fun state => state.core) := by rfl

def frameLast := run config [
  .copy 0, .task (.enter (.fromStart 2) "temp"), .task .dropValue,
  .drop, .task (.select b), .drop, .task (.select a), .task .leave] initial

theorem final_frame_restores_after_parent_cell_has_gone :
    (frameLast.map fun state => (payload state, state.core.events, state.core.arena.cells,
      state.core.selected, ViewLifetime.weak state.core)) =
    some (none, [.destroy config.target (.text "old")], [none,none,none,none], a.succ, .undef) := by rfl

theorem both_release_orders_succeed_and_preserve_ownership :
    (∃ after, run config taskLast initial = some after ∧ Valid config after) ∧
    (∃ after, run config cellLast initial = some after ∧ Valid config after) := by
  constructor
  · let after := finishTaskLast.getD initial
    have executed : run config taskLast initial = some after := by rfl
    exact ⟨after, executed, finite_schedules_preserve_cell_and_view_ownership config taskLast initial after
      initial_shared_cell_and_views_are_valid executed⟩
  · let after := finishCellLast.getD initial
    have executed : run config cellLast initial = some after := by rfl
    exact ⟨after, executed, finite_schedules_preserve_cell_and_view_ownership config cellLast initial after
      initial_shared_cell_and_views_are_valid executed⟩

theorem unauthorized_alias_reads_copies_and_releases_fail :
    read config 1 2 initial = none ∧ copy config 1 initial = none ∧
    (taskStep config (.select b) initial).bind (dropAlias config) = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- Same-task sequential comparison; two actual aliases of the one parent cell. -/
def sequential : SharedParentView.State 2 := { initial with aliases := [a,a] }
def seqInside := (copy config 0 sequential).bind (taskStep config (.enter (.fromStart 2) "temp"))
def seqRestored := seqInside.bind (taskStep config .leave)
def seqFirst := seqRestored.bind (dropAlias config)
def seqCopyGone := seqFirst.bind (taskStep config .dropValue)
def seqFinal := seqCopyGone.bind (dropAlias config)

def life (state : SharedParentView.State 2) : String :=
  match ViewLifetime.weak state.core with | .undef => "gone" | _ => "live"

def observations147 : String :=
  match seqInside, seqRestored, seqFirst, seqCopyGone, seqFinal with
  | some inside, some restored, some first, some copyGone, some final =>
      ViewLifetimeExamples.events sequential.core inside.core ++
      "inside=" ++ (read config 0 2 inside).getD "undef" ++ "/" ++
      (read config 1 2 inside).getD "undef" ++ "/" ++
      (ViewLifetime.readAt inside.core a.succ 2).getD "undef" ++ " " ++
      ViewLifetimeExamples.events inside.core restored.core ++ "restored=" ++
      (read config 0 2 restored).getD "undef" ++ " " ++
      ViewLifetimeExamples.events restored.core first.core ++ "first=" ++ life first ++ " " ++
      ViewLifetimeExamples.events first.core copyGone.core ++ "copied=" ++ life copyGone ++ " " ++
      ViewLifetimeExamples.events copyGone.core final.core ++ "done=" ++ life final ++ "\n"
  | _, _, _, _, _ => "out-of-model\n"

theorem sequential_parent_alias_matches_probe147 :
    observations147 = "inside=temp/temp/temp restored=old first=live copied=live D(old) done=gone\n" := by rfl

def peerFirst : List (Action 2) := [
  .task (.select b), .dropAt 1, .task (.select a), .drop]

theorem peer_releases_its_nonhead_alias_without_touching_other_readers :
    ((taskStep config (.select b) initial).bind (dropAliasAt config 1)).map
      (fun state => (state.aliases, state.core, OwnershipCounters.get TargetLifetime.encoding state.holders ())) =
    (taskStep config (.select b) initial).map (fun state => ([a], state.core, 1)) := by rfl

theorem peer_first_release_schedule_succeeds_and_preserves_ownership :
    ∃ after, run config peerFirst initial = some after ∧ Valid config after ∧
      after.core.events = [.destroy config.target (.text "old")] ∧ after.core.selected = a.succ := by
  let after := (run config peerFirst initial).getD initial
  have executed : run config peerFirst initial = some after := by rfl
  exact ⟨after, executed, finite_schedules_preserve_cell_and_view_ownership config peerFirst initial after
    initial_shared_cell_and_views_are_valid executed, rfl, rfl⟩

theorem releasing_foreign_or_missing_alias_register_is_rejected :
    dropAliasAt config 1 initial = none ∧ dropAliasAt config 2 initial = none := by
  exact ⟨rfl, rfl⟩


end PerlLocal.SharedParentViewExamples
