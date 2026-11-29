import PerlLocal.ParentRelease
import PerlLocal.TargetLifetimeExamples

/-! Actual root/bar traversal and parent-triggered release for probes 139/140.
Replacement objects are retained, and the old bar cell is unaliased. -/
namespace PerlLocal.ParentReleaseExamples
open ParentRelease

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def handle : Object → WeakSlots.Handle
  | .oldHash => { index := 10, generation := 1 }
  | .newHash => { index := 11, generation := 1 }
  | .oldArray => { index := 7, generation := 1 }
  | .newArray => { index := 12, generation := 1 }

def config : Config where
  handle
  injective := by
    intro first second same
    cases first <;> cases second <;> simp_all [handle]

def initialCore : TargetLifetime.State := {
  TargetLifetimeExamples.initial with
  registry := fun query => decide (query = handle .oldHash ∨ query = handle .newHash ∨
    query = handle .oldArray ∨ query = handle .newArray) }

def initial : ParentRelease.State := {
  core := initialCore
  root := .strong (handle .oldHash)
  bar := some (.strong (handle .oldArray))
  newBar := .strong (handle .newArray)
  newArray := ["x", "y", "new"]
  hashCounter := OwnershipCounters.fromKeys TargetLifetime.encoding [()]
  hashObserver := .weak (handle .oldHash) }

theorem initial_parent_and_target_are_valid : ParentRelease.Valid config initial := by
  refine ⟨⟨by rfl, ?_, by rfl, by rfl⟩, rfl, by rfl⟩
  intro cell
  cases cell with
  | zero =>
      change (∃ text, some "a" = some text) ↔ 0 < 1
      exact ⟨fun _ => by decide, fun _ => ⟨"a", rfl⟩⟩
  | succ cell => cases cell with
    | zero =>
        change (∃ text, some "b" = some text) ↔ 0 < 1
        exact ⟨fun _ => by decide, fun _ => ⟨"b", rfl⟩⟩
    | succ cell => cases cell with
      | zero =>
          change (∃ text, some "old" = some text) ↔ 0 < 1
          exact ⟨fun _ => by decide, fun _ => ⟨"old", rfl⟩⟩
      | succ cell =>
          change (∃ text : String, none = some text) ↔ 0 < 0
          constructor
          · rintro ⟨_, impossible⟩; cases impossible
          · intro impossible; exact False.elim (Nat.not_lt_zero _ impossible)

theorem every_successful_initial_program_keeps_counts_and_target_topology
    (actions : List ParentRelease.Action) (after : ParentRelease.State)
    (completed : ParentRelease.run config actions initial = some after) :
    ParentRelease.Valid config after :=
  finite_parent_execution_preserves_counts_and_target_safety config actions initial after
    initial_parent_and_target_are_valid completed

theorem initial_parent_bit_represents_the_actual_bar_edge : EdgeAligned initial := by
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem every_successful_initial_program_keeps_parent_bit_equal_to_actual_bar
    (actions : List ParentRelease.Action) (after : ParentRelease.State)
    (completed : ParentRelease.run config actions initial = some after) : EdgeAligned after :=
  finite_parent_execution_keeps_actual_edge config actions initial after
    initial_parent_bit_represents_the_actual_bar_edge completed

def localized : Option ParentRelease.State := enterPath config (.fromStart 2) "temp" initial

def rebound : Option ParentRelease.State := localized.bind (writeRoot config (.strong (handle .newHash)) 2)

def restored : Option ParentRelease.State := rebound.bind (ParentRelease.leave 2)

def observations139 : String := match rebound, restored with
  | some inside, some after =>
      "inside=" ++ (TargetLifetime.readWeakAt inside.core 2).getD "undef" ++ " " ++
      String.join (after.core.events.map TargetLifetimeExamples.renderEvent) ++
      "after=" ++ (match TargetLifetime.weakRead after.core with | .undef => "gone" | _ => "live") ++
      "/" ++ (readPath config after 2).getD "undef" ++ "\n"
  | _, _ => "out-of-model\n"

def snapshot (state : ParentRelease.State) : String :=
  (match weakHash state with | .undef => "-" | _ => "H") ++
  (match TargetLifetime.weakRead state.core with | .undef => "-" | _ => "A") ++
  ":" ++ (TargetLifetime.readWeakAt state.core 2).getD "-" ++
  "/" ++ (readPath config state 2).getD "undef"

def captureRootHashAlias (state : ParentRelease.State) : Option ParentRelease.State :=
  if state.root = .strong (handle .oldHash) then retainHashAlias config state else none

def scenario (keep self localize : Bool) : Option (ParentRelease.State × ParentRelease.State × ParentRelease.State) := do
  let kept ← if keep then captureRootHashAlias initial else some initial
  let entered ← if localize then enterPath config (.fromStart 2) "temp" kept else some kept
  let inside ← writeRoot config (if self then entered.root else .strong (handle .newHash)) 2 entered
  let after ← if localize then ParentRelease.leave 2 inside else some inside
  let released ← if keep then dropHashAlias config 2 after else some after
  let finished ← if self then writeRoot config (.strong (handle .newHash)) 2 released else some released
  return (inside, after, finished)

def scenarioLine (label : String) (keep self localize : Bool) : String :=
  match scenario keep self localize with
  | none => "out-of-model\n"
  | some (inside, after, released) => label ++ " inside=" ++ snapshot inside ++
      " after=" ++ snapshot after ++ " released=" ++ snapshot released ++ "\n"

def observations140 : String :=
  scenarioLine "plain" false false true ++ scenarioLine "alias" true false true ++
  scenarioLine "self" false true true ++ scenarioLine "no-frame" false false false

theorem root_and_bar_reads_acquire_the_initial_target :
    ParentRelease.resolve config initial = some .oldArray ∧ readPath config initial 2 = some "old" := by exact ⟨rfl, rfl⟩

theorem parent_rebinding_derives_bar_release_without_an_external_drop_command :
    (rebound.map fun state =>
      (state.root, state.bar, state.core.parent, state.core.frames.length,
        OwnershipCounters.get TargetLifetime.encoding state.hashCounter (),
        OwnershipCounters.get TargetLifetime.encoding state.core.counter (),
        weakHash state, TargetLifetime.weakRead state.core,
        TargetLifetime.readWeakAt state.core 2, readPath config state 2)) =
    some (.strong (handle .newHash), none, false, 1, 0, 1, .undef,
      .object (handle .oldArray) true, some "temp", some "new") := by rfl

theorem outer_cleanup_restores_old_before_target_destruction :
    (restored.map fun state =>
      (weakHash state, TargetLifetime.weakRead state.core, state.core.events, readPath config state 2)) =
    some (.undef, .undef, [.destroy (handle .oldArray) (.text "old")], some "new") := by rfl

theorem retained_hash_alias_does_not_duplicate_its_bar_edge :
    ((retainHashAlias config initial |>.bind (retainHashAlias config)).map fun state =>
      (state.aliases, OwnershipCounters.get TargetLifetime.encoding state.hashCounter (),
        OwnershipCounters.get TargetLifetime.encoding state.core.counter (), state.bar)) =
    some (2, 3, 1, some (.strong (handle .oldArray))) := by rfl

theorem hash_alias_delays_target_parent_release_until_final_hash_owner :
    ((scenario true false true).map fun (_, after, released) =>
      (after.core.parent, after.bar, after.core.events,
        TargetLifetime.readWeakAt after.core 2, weakHash after,
        released.core.parent, released.bar, released.core.events)) =
    some (true, some (.strong (handle .oldArray)), [], some "old", .object (handle .oldHash) true,
      false, none, [.destroy (handle .oldArray) (.text "old")]) := by rfl

theorem self_assignment_never_runs_hash_or_target_finalization :
    ((localized.bind (writeRoot config (.strong (handle .oldHash)) 2)).map fun state =>
      (state.bar, OwnershipCounters.get TargetLifetime.encoding state.hashCounter (),
        state.core.parent, state.core.events, weakHash state, TargetLifetime.readWeakAt state.core 2)) =
    some (some (.strong (handle .oldArray)), 1, true, [], .object (handle .oldHash) true, some "temp") := by rfl

theorem parent_cascade_without_frame_destroys_target_immediately :
    ((writeRoot config (.strong (handle .newHash)) 2 initial).map fun state =>
      (weakHash state, TargetLifetime.weakRead state.core, state.bar, state.core.shape, state.core.events)) =
    some (.undef, .undef, none, none, [.destroy (handle .oldArray) (.text "old")]) := by rfl

theorem wrong_or_weak_bar_cannot_trigger_captured_target_release :
    (finalizeHash config 2 { initial with bar := some (.strong { index := 7, generation := 2 }) }).isNone = true ∧
    (finalizeHash config 2 { initial with bar := some (.weak (handle .oldArray)) }).isNone = true := by exact ⟨rfl, rfl⟩

theorem wrong_replacement_edge_cannot_return_retained_fixture_data :
    readPath config { initial with root := .strong (handle .newHash), newBar := .undef } 2 = none := by rfl

theorem cascade_projection_matches_probe_139 :
    observations139 = "inside=temp D(old) after=gone/new\n" := by rfl

theorem parent_alias_and_assignment_controls_match_probe_140 :
    observations140 = "plain inside=-A:temp/new after=--:-/new released=--:-/new\n" ++
      "alias inside=HA:temp/new after=HA:old/new released=--:-/new\n" ++
      "self inside=HA:temp/temp after=HA:old/old released=--:-/new\n" ++
      "no-frame inside=--:-/new after=--:-/new released=--:-/new\n" := by rfl

end PerlLocal.ParentReleaseExamples
