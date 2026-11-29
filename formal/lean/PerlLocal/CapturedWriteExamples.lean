import PerlLocal.CapturedWrites
import PerlLocal.AliasedParentExamples

/-! Writes consume actual captured-cell contents; independent copies are read
from real value registers. Every printed interval includes its event delta. -/
namespace PerlLocal.CapturedWriteExamples
open CapturedWrites

def config : Config := AliasedParentExamples.config

def initial : State := AliasedParentExamples.initial

theorem initial_writable_state_is_valid : Valid config initial :=
  ⟨AliasedParentExamples.initial_alias_aware_state_is_valid,
    ParentReleaseExamples.initial_parent_and_target_are_valid.counted⟩

theorem every_successful_initial_program_preserves_ownership (actions : List CapturedWrites.Action)
    (after : State) (completed : CapturedWrites.run config actions initial = some after) : Valid config after :=
  finite_execution_preserves_ownership_and_liveness config actions initial after initial_writable_state_is_valid completed

def ready : Option State := do
  let held ← AliasedParent.captureBar config initial
  let localState ← AliasedParent.enterPath config (.fromStart 2) "temp" held
  AliasedParent.writeRoot config (.strong (config.handle .newHash)) 2 localState

inductive Mode where
  | write | copy | duplicate | undef | text

def label : Mode → String
  | .write => "write" | .copy => "copy" | .duplicate => "duplicate" | .undef => "undef" | .text => "text"

def incoming : Mode → WeakSlots.Value
  | .undef => .undef
  | .text => .text "label"
  | _ => .strong (config.handle .newArray)

def weakText (state : State) : String := (TargetLifetime.readWeakAt state.base.core 2).getD "gone"

def copyText (state : State) : String := (describeCopied config 0 2 state).getD "-"

def pathText (state : State) : String := (AliasedParent.readPath config state 2).getD "undef"

def events (before after : State) : String := AliasedParentExamples.renderEvents before after

def states (mode : Mode) : Option (State × State × State × State × State) := do
  let pre ← ready
  let held ← match mode with | .copy | .duplicate => copyCaptured config 0 pre | _ => some pre
  let held ← match mode with | .duplicate => copyCopied config 0 held | _ => some held
  let inside ← writeCaptured config 0 (incoming mode) 2 held
  let after ← AliasedParent.leave 2 inside
  let cellgone ← AliasedParent.dropCapture 2 after
  let one ← match mode with | .duplicate => dropCopied 2 cellgone | _ => some cellgone
  let final ← match mode with | .copy | .duplicate => dropCopied 2 one | _ => some one
  return (inside, after, cellgone, one, final)

def modeLine (mode : Mode) : String := match states mode with
  | none => "out-of-model\n"
  | some (inside, after, cellgone, one, final) =>
      events initial inside ++ label mode ++ " in=" ++ (describeCaptured config 0 2 inside).getD "undef" ++
      "/" ++ weakText inside ++ "/" ++ pathText inside ++ "/" ++ copyText inside ++ " " ++
      events inside after ++ "out=" ++ weakText after ++ " " ++
      events after cellgone ++ "cellgone=" ++ weakText cellgone ++ "/copy=" ++ copyText cellgone ++ " " ++
      events cellgone one ++ (match mode with | .duplicate => "one=" ++ copyText one ++ " " | _ => "") ++
      events one final ++ "final=" ++ (match TargetLifetime.weakRead final.base.core with | .undef => "gone" | _ => "live") ++
      "/" ++ pathText final ++ "\n"

def observations143 : String := modeLine .write ++ modeLine .copy ++ modeLine .duplicate ++ modeLine .undef ++ modeLine .text

def reinstalled : Option (State × State × State × State) := do
  let pre ← ready
  let held ← copyCaptured config 0 pre
  let inside ← writeCaptured config 0 (.strong (config.handle .newArray)) 2 held
  let after ← AliasedParent.leave 2 inside
  let recell ← writeCopied config 0 0 2 after
  let dropped ← dropCopied 2 recell
  let final ← AliasedParent.dropCapture 2 dropped
  return (inside, after, dropped, final)

def selfAssigned : Option (State × State) := do
  let held ← AliasedParent.captureBar config initial
  let inside ← writeSelf config 0 2 held
  let rebound ← AliasedParent.writeRoot config (.strong (config.handle .newHash)) 2 inside
  let final ← AliasedParent.dropCapture 2 rebound
  return (inside, final)

def observations144 : String :=
  let reinstallLine := match reinstalled with
    | none => "out-of-model\n"
    | some (inside, after, recell, final) =>
        events initial inside ++ "reinstall in=" ++ (describeCaptured config 0 2 inside).getD "undef" ++ "/" ++ weakText inside ++ " " ++
        events inside after ++ "out=" ++ copyText after ++ " " ++
        events after recell ++ "recell=" ++ (describeCaptured config 0 2 recell).getD "undef" ++ "/" ++ weakText recell ++ " " ++
        events recell final ++ "final=" ++ (match TargetLifetime.weakRead final.base.core with | .undef => "gone" | _ => "live") ++
        "/" ++ pathText final ++ "\n"
  let selfLine := match selfAssigned with
    | none => "out-of-model\n"
    | some (inside, final) => events initial inside ++ "self=" ++ (describeCaptured config 0 2 inside).getD "undef" ++ "/" ++ weakText inside ++ " " ++
        events inside final ++ "final=" ++ (match TargetLifetime.weakRead final.base.core with | .undef => "gone" | _ => "live") ++
        "/" ++ pathText final ++ "\n"
  reinstallLine ++ selfLine

theorem copying_a_value_does_not_retain_its_scalar_cell :
    ((ready.bind (copyCaptured config 0)).map fun state => (state.captured.length,
      OwnershipCounters.get TargetLifetime.encoding state.holders (), state.base.core.copies,
      OwnershipCounters.get TargetLifetime.encoding state.base.core.counter ())) =
    some (1, 1, [.strong (config.handle .oldArray)], 3) := by rfl

theorem write_publishes_new_bar_without_retargeting_old_local_frame :
    ((states .write).map fun (inside, _, _, _, _) =>
      (inside.base.bar, inside.base.core.parent, inside.base.core.frames.map (·.previous),
        TargetLifetime.readWeakAt inside.base.core 2, AliasedParent.readPath config inside 2,
        OwnershipCounters.get TargetLifetime.encoding inside.base.core.counter ())) =
    some (some (.strong (config.handle .newArray)), false, [2], some "temp", some "new", 1) := by rfl

theorem copied_reference_survives_frame_exit_and_cell_death :
    ((states .copy).map fun (_, _, cellgone, _, _) =>
      (cellgone.entry, cellgone.base.bar, cellgone.captured, cellgone.base.core.frames,
        describeCopied config 0 2 cellgone, cellgone.base.core.events,
        OwnershipCounters.get TargetLifetime.encoding cellgone.base.core.counter ())) =
    some (none, none, [], [], some "old", [], 1) := by rfl

theorem duplicate_values_each_own_array_without_cell_holders :
    ((states .duplicate).map fun (inside, _, cellgone, one, final) =>
      (inside.base.core.copies.length, OwnershipCounters.get TargetLifetime.encoding inside.holders (),
        cellgone.base.core.copies.length, one.base.core.copies.length,
        describeCopied config 0 2 one, one.base.core.events, final.base.core.events)) =
    some (2, 1, 2, 1, some "old", [], [.destroy (config.handle .oldArray) (.text "old")]) := by rfl

theorem copied_old_target_can_be_reinstalled_before_copy_release :
    (reinstalled.map fun (_, _, recell, final) =>
      (recell.base.bar, recell.base.core.parent, recell.base.core.copies, weakText recell,
        OwnershipCounters.get TargetLifetime.encoding recell.base.core.counter (), recell.base.core.events,
        final.base.core.events)) =
    some (some (.strong (config.handle .oldArray)), true, [], "old", 1, [],
      [.destroy (config.handle .oldArray) (.text "old")]) := by rfl

theorem sole_parent_self_assignment_preserves_live_payload_and_trace :
    (selfAssigned.map fun (inside, _) => (inside.base.core.frames, inside.base.core.copies,
      OwnershipCounters.get TargetLifetime.encoding inside.base.core.counter (), inside.base.core.parent,
      inside.base.core.events, describeCaptured config 0 2 inside, weakText inside)) =
    some ([], [], 1, true, [], some "old", "old") := by rfl

theorem occupied_undef_is_distinct_from_tombstoned_cell :
    ((states .undef).map fun (inside, after, cellgone, _, _) =>
      (inside.base.bar, after.base.bar, cellgone.base.bar,
        inside.base.core.parent, weakText after, after.base.core.events, cellgone.base.core.events)) =
    some (some .undef, some .undef, none, false, "gone", [.destroy (config.handle .oldArray) (.text "old")],
      [.destroy (config.handle .oldArray) (.text "old")]) := by rfl

theorem wrong_kind_missing_cell_and_expired_strong_target_are_rejected :
    (writeCaptured config 0 (.strong (config.handle .oldHash)) 2 initial).isNone = true ∧
    (ready.bind (writeCaptured config 0 (.strong (config.handle .newHash)) 2)).isNone = true ∧
    ((states .write).bind fun (_, after, _, _, _) =>
      writeCaptured config 0 (.strong (config.handle .oldArray)) 2 after).isNone = true := by exact ⟨rfl, rfl, rfl⟩

theorem live_weak_rhs_copy_strengthens_and_expired_weak_rhs_becomes_undef :
    ((ready.bind (copySource config (.weak (config.handle .oldArray)))).map fun state =>
      state.base.core.copies.head?) = some (some (.strong (config.handle .oldArray))) ∧
    (((states .write).bind fun (_, after, _, _, _) =>
      copySource config (.weak (config.handle .oldArray)) after).map fun state =>
      (state.base.core.copies.head?, TargetLifetime.weakRead state.base.core)) = some (some .undef, .undef) := by exact ⟨rfl, rfl⟩

theorem expired_weak_rhs_cannot_revive_the_target_through_a_write :
    (((states .write).bind fun (_, after, _, _, _) =>
      writeCaptured config 0 (.weak (config.handle .oldArray)) 2 after).map fun state =>
      (state.base.bar, state.base.core.parent, TargetLifetime.weakRead state.base.core)) = some (some .undef, false, .undef) := by rfl

theorem non_target_copies_can_survive_target_destruction :
    ((ready.bind (copySource config (.text "kept")) |>.bind (writeCaptured config 0 .undef 2) |>.bind (AliasedParent.leave 2)).map fun state =>
      (state.base.core.copies, TargetLifetime.weakRead state.base.core, state.base.core.shape)) =
    some ([.text "kept"], .undef, none) := by rfl

theorem copying_and_writing_match_probe_143 :
    observations143 = "write in=new/temp/new/- D(old) out=gone cellgone=gone/copy=- final=gone/new\n" ++
      "copy in=new/temp/new/temp out=old cellgone=old/copy=old D(old) final=gone/new\n" ++
      "duplicate in=new/temp/new/temp out=old cellgone=old/copy=old one=old D(old) final=gone/new\n" ++
      "undef in=undef/temp/new/- D(old) out=gone cellgone=gone/copy=- final=gone/new\n" ++
      "text in=label/temp/new/- D(old) out=gone cellgone=gone/copy=- final=gone/new\n" := by rfl

theorem reinstallation_and_self_assignment_match_probe_144 :
    observations144 = "reinstall in=new/temp out=old recell=old/old D(old) final=gone/new\n" ++
      "self=old/old D(old) final=gone/new\n" := by rfl

def soleStates (mode : Mode) : Option (State × State × State) := do
  let held ← AliasedParent.captureBar config initial
  let before ← AliasedParent.writeRoot config (.strong (config.handle .newHash)) 2 held
  let after ← writeCaptured config 0 (incoming mode) 2 before
  let final ← AliasedParent.dropCapture 2 after
  return (before, after, final)

def soleLine (mode : Mode) : String := match soleStates mode with
  | none => "out-of-model\n"
  | some (before, after, final) => events initial before ++ "sole-" ++ label mode ++ " before=" ++
      (describeCaptured config 0 2 before).getD "undef" ++ " " ++ events before after ++ "post=" ++
      (describeCaptured config 0 2 after).getD "undef" ++ "/" ++
      (match TargetLifetime.weakRead after.base.core with | .undef => "gone" | _ => "live") ++ " " ++
      events after final ++ "final=" ++ (match TargetLifetime.weakRead final.base.core with | .undef => "gone" | _ => "live") ++
      "/" ++ pathText final ++ "\n"

def observations145 : String := soleLine .write ++ soleLine .undef ++ soleLine .text

theorem overwriting_sole_owner_destroys_during_write_and_not_cell_drop (mode : Mode) :
    ((soleStates mode).map fun (before, after, final) =>
      (before.base.core.frames, before.base.core.copies, after.base.bar,
        TargetLifetime.weakRead after.base.core, after.base.core.events, final.base.bar, final.base.core.events)) =
    some ([], [], some (incoming mode), .undef, [.destroy (config.handle .oldArray) (.text "old")], none,
      [.destroy (config.handle .oldArray) (.text "old")]) := by
  cases mode <;> rfl

theorem sole_owner_overwrite_matches_probe_145 :
    observations145 = "sole-write before=old D(old) post=new/gone final=gone/new\n" ++
      "sole-undef before=old D(old) post=undef/gone final=gone/new\n" ++
      "sole-text before=old D(old) post=label/gone final=gone/new\n" := by rfl

end PerlLocal.CapturedWriteExamples
