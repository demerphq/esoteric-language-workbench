import PerlLocal.AliasedParent
import PerlLocal.ParentReleaseExamples

/-! Direct escaped-cell reads and both last-holder/frame release orders.
Probe 141 compares unblessed snapshots; 142 also observes array destruction. -/
namespace PerlLocal.AliasedParentExamples
open AliasedParent

def config : Config := ParentReleaseExamples.config

def initial : AliasedParent.State := { base := ParentReleaseExamples.initial }

theorem initial_alias_aware_state_is_valid : Valid config initial :=
  ⟨ParentReleaseExamples.initial_parent_and_target_are_valid.target,
    ParentReleaseExamples.initial_parent_and_target_are_valid.aligned,
    ParentReleaseExamples.initial_parent_bit_represents_the_actual_bar_edge, by rfl, by rfl⟩

theorem every_successful_initial_program_keeps_cell_and_target_safety
    (actions : List AliasedParent.Action) (after : AliasedParent.State)
    (completed : AliasedParent.run config actions initial = some after) :
    Valid config after ∧ ParentRelease.HashCounted config after.base :=
  ⟨finite_execution_preserves_cell_and_target_safety config actions initial after initial_alias_aware_state_is_valid completed,
    finite_execution_preserves_hash_count config actions initial after
      ParentReleaseExamples.initial_parent_and_target_are_valid.counted completed⟩

def captured : Option AliasedParent.State := captureBar config initial

def localized : Option AliasedParent.State := captured.bind (enterPath config (.fromStart 2) "temp")

def rebound : Option AliasedParent.State := localized.bind (writeRoot config (.strong (config.handle .newHash)) 2)

def restored : Option AliasedParent.State := rebound.bind (AliasedParent.leave 2)

def released : Option AliasedParent.State := restored.bind (dropCapture 2)

def snapshot (state : AliasedParent.State) : String :=
  ParentReleaseExamples.snapshot (view state)

def observations141 : String := match rebound, restored, released with
  | some inside, some after, some final => "inside=" ++ snapshot inside ++ " after=" ++ snapshot after ++
      " released=" ++ snapshot final ++ "\n"
  | _, _, _ => "out-of-model\n"

def renderEvents (before after : AliasedParent.State) : String :=
  String.join ((after.base.core.events.drop before.base.core.events.length).map TargetLifetimeExamples.renderEvent)

def weakText (state : AliasedParent.State) : String :=
  (TargetLifetime.readWeakAt state.base.core 2).getD "gone"

inductive Order where
  | early | late | duplicate

def orderLabel : Order → String
  | .early => "early"
  | .late => "late"
  | .duplicate => "duplicate"

def orderedLine (order : Order) : String :=
  let result := do
    let held ← captureBar config initial
    let held ← match order with | .duplicate => duplicateCapture 0 held | _ => some held
    let localState ← enterPath config (.fromStart 2) "temp" held
    let inside ← writeRoot config (.strong (config.handle .newHash)) 2 localState
    let adjusted ← match order with | .early | .duplicate => dropCapture 2 inside | .late => some inside
    let after ← AliasedParent.leave 2 adjusted
    let final ← match order with | .early => some after | .late | .duplicate => dropCapture 2 after
    return (inside, adjusted, after, final)
  match result with
  | none => "out-of-model\n"
  | some (inside, adjusted, after, final) =>
      renderEvents initial inside ++ orderLabel order ++ " inside=" ++ (readCaptured 0 2 inside).getD "undef" ++ " " ++
      renderEvents inside adjusted ++
      (match order with
        | .early => "dropped=" ++ weakText adjusted ++ " "
        | .duplicate => "remaining=" ++ (readCaptured 0 2 adjusted).getD "undef" ++ " "
        | .late => "") ++
      renderEvents adjusted after ++ "restored=" ++ weakText after ++ " " ++
      renderEvents after final ++ "final=" ++
      (match TargetLifetime.weakRead final.base.core with | .undef => "gone" | _ => "live") ++
      "/" ++ (readPath config final 2).getD "undef" ++ "\n"

def beforeHashLine : String :=
  let result := do
    let held ← captureBar config initial
    let dropped ← dropCapture 2 held
    let localState ← enterPath config (.fromStart 2) "temp" dropped
    let inside ← writeRoot config (.strong (config.handle .newHash)) 2 localState
    let final ← AliasedParent.leave 2 inside
    return (held, inside, final)
  match result with
  | none => "out-of-model\n"
  | some (held, inside, final) => renderEvents initial held ++ "before-hash saved=" ++ (readCaptured 0 2 held).getD "undef" ++
      " " ++ renderEvents held inside ++ "inside=" ++ weakText inside ++ " " ++ renderEvents inside final ++ "final=" ++
      (match TargetLifetime.weakRead final.base.core with | .undef => "gone" | _ => "live") ++
      "/" ++ (readPath config final 2).getD "undef" ++ "\n"

def observations142 : String := orderedLine .early ++ orderedLine .late ++ orderedLine .duplicate ++ beforeHashLine

def scenario (keep self localize : Bool) : Option (AliasedParent.State × AliasedParent.State × AliasedParent.State) := do
  let kept ← if keep then
      if initial.base.root = .strong (config.handle .oldHash) then retainHashAlias config initial else none
    else some initial
  let entered ← if localize then enterPath config (.fromStart 2) "temp" kept else some kept
  let inside ← writeRoot config (if self then entered.base.root else .strong (config.handle .newHash)) 2 entered
  let after ← if localize then AliasedParent.leave 2 inside else some inside
  let released ← if keep then dropHashAlias config 2 after else some after
  let final ← if self then writeRoot config (.strong (config.handle .newHash)) 2 released else some released
  return (inside, after, final)

theorem alias_free_scenarios_preserve_the_full_reference_states (keep self localize : Bool) :
    (scenario keep self localize).map (fun (inside, after, final) => (inside.base, after.base, final.base)) =
      ParentReleaseExamples.scenario keep self localize := by
  cases keep <;> cases self <;> cases localize <;> rfl

def observations139 : String := match scenario false false true with
  | some (inside, after, _) => renderEvents initial inside ++ "inside=" ++ (TargetLifetime.readWeakAt inside.base.core 2).getD "undef" ++ " " ++
      renderEvents inside after ++ "after=" ++
      (match TargetLifetime.weakRead after.base.core with | .undef => "gone" | _ => "live") ++
      "/" ++ (readPath config after 2).getD "undef" ++ "\n"
  | none => "out-of-model\n"

def scenarioLine (label : String) (keep self localize : Bool) : String := match scenario keep self localize with
  | some (inside, after, final) => label ++ " inside=" ++ snapshot inside ++ " after=" ++ snapshot after ++
      " released=" ++ snapshot final ++ "\n"
  | none => "out-of-model\n"

def observations140 : String := scenarioLine "plain" false false true ++ scenarioLine "alias" true false true ++
  scenarioLine "self" false true true ++ scenarioLine "no-frame" false false false

theorem hash_death_keeps_captured_cell_and_its_single_array_owner :
    (rebound.map fun state => (state.entry, state.captured.length,
      OwnershipCounters.get TargetLifetime.encoding state.holders (), state.base.bar, state.base.core.parent,
      OwnershipCounters.get TargetLifetime.encoding state.base.core.counter (),
      ParentRelease.weakHash state.base, readCaptured 0 2 state)) =
    some (none, 1, 1, some (.strong (config.handle .oldArray)), true, 2, .undef, some "temp") := by rfl

theorem escaped_cell_reads_restored_array_after_hash_dies :
    (restored.map fun state => (readCaptured 0 2 state, state.entry, state.base.core.events,
      ParentRelease.weakHash state.base, TargetLifetime.weakRead state.base.core)) =
    some (some "old", none, [], .undef, .object (config.handle .oldArray) true) := by rfl

theorem final_alias_drop_tombstones_cell_and_destroys_restored_array :
    (released.map fun state => (state.entry, state.base.bar, state.captured,
      OwnershipCounters.get TargetLifetime.encoding state.holders (), TargetLifetime.weakRead state.base.core,
      state.base.core.events)) =
    some (none, none, [], 0, .undef, [.destroy (config.handle .oldArray) (.text "old")]) := by rfl

theorem duplicate_cell_aliases_do_not_add_array_value_owners :
    ((captured.bind (duplicateCapture 0)).map fun state => (state.captured.length,
      OwnershipCounters.get TargetLifetime.encoding state.holders (),
      OwnershipCounters.get TargetLifetime.encoding state.base.core.counter ())) = some (2, 3, 1) := by rfl

theorem dropping_cell_while_frame_holds_array_defers_destruction :
    ((rebound.bind (dropCapture 2)).map fun state => (state.base.bar, state.base.core.parent,
      state.base.core.frames.length, state.base.core.events, TargetLifetime.readWeakAt state.base.core 2)) =
    some (none, false, 1, [], some "temp") := by rfl

theorem dead_hash_cannot_recapture_or_localize_retained_bar :
    (restored.map fun state => ((captureBar config state).isNone,
      (enterPath config (.fromStart 2) "bad" { state with base := { state.base with
        root := .strong (config.handle .oldHash) } }).isNone)) = some (true, true) := by rfl

theorem empty_and_double_capture_drop_do_not_repeat_release :
    (dropCapture 2 initial).isNone = true ∧ (released.bind (dropCapture 2)).isNone = true ∧
    (released.bind (releaseCell 2 ())).isNone = true := by exact ⟨rfl, rfl, rfl⟩

theorem missing_capture_and_wrong_generation_cannot_read_array :
    readCaptured 0 2 initial = none ∧
    (restored.map fun state => readCaptured 0 2 { state with base := { state.base with
      bar := some (.strong { index := 7, generation := 2 }) } }) = some none := by exact ⟨rfl, rfl⟩

theorem aliased_parent_snapshots_match_probe_141 :
    observations141 = "inside=-A:temp/new after=-A:old/new released=--:-/new\n" := by rfl

theorem direct_alias_reads_and_release_orders_match_probe_142 :
    observations142 = "early inside=temp dropped=temp D(old) restored=gone final=gone/new\n" ++
      "late inside=temp restored=old D(old) final=gone/new\n" ++
      "duplicate inside=temp remaining=temp restored=old D(old) final=gone/new\n" ++
      "before-hash saved=old inside=temp D(old) final=gone/new\n" := by rfl

theorem alias_free_comparison_outputs_remain_unchanged :
    observations139 = ParentReleaseExamples.observations139 ∧
    observations140 = ParentReleaseExamples.observations140 := by exact ⟨rfl, rfl⟩

end PerlLocal.AliasedParentExamples
