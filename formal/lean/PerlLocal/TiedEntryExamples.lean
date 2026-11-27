import PerlLocal.TiedEntry

namespace PerlLocal.TiedEntryExamples
open Places AggregateViews MixedPaths Callbacks
set_option maxRecDepth 16384

structure Backend where
  tied : TiedHash.State
  failures : List TiedHash.Failure
  restores : Nat := 0

def encoding : MixedPaths.Encoding where
  entries := fun _ => []
  arrays := fun _ => []

def machine : MixedPaths.Machine where
  core := {
    state := {
      heap := { entries := fun _ => .absent, cells := fun _ => .undef, arrays := fun _ => [] }
      scope := { view := .empty } }
    next := 0 }
  baseArrays := fun _ => []

def older : List (EffectfulUnwind.Frame TiedHash.Request) := [.callback 7 (.store "x" (.bytes "old"))]

def failures : String → List TiedHash.Failure
  | "exists" => [TiedHash.fault (.exists "x") .before "exists"]
  | "fetch" => [TiedHash.fault (.fetch "x") .before "fetch"]
  | "before" => [TiedHash.fault (.store "x" (.bytes "temp")) .before "install"]
  | "after" => [TiedHash.fault (.store "x" (.bytes "temp")) .after "install"]
  | _ => []

def initial (mode : String) : EffectfulUnwind.Context Backend where
  machine := machine
  backend := {
    tied := { entries := fun key => if key = "x" then some (.bytes "old") else none, failures := failures mode }
    failures := failures mode }

def driver : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply TiedHash.Code String where
  start request context := TiedHash.provider.start request context.backend.tied
  tick code context :=
    let counted := match code with
      | .perform (.store "x" (.bytes "old")) =>
          let error := if context.backend.restores = 0 then "restore-first" else "restore-older"
          { context.backend with
            restores := context.backend.restores + 1
            tied := { context.backend.tied with
              failures := TiedHash.fault (.store "x" (.bytes "old")) .after error :: context.backend.failures } }
      | _ => context.backend
    let result := TiedHash.provider.tick code counted.tied
    { state := { context with backend := { counted with tied := result.state } }
      events := result.events
      result := result.result }

def body : TiedHash.Program := .emit "body " (.halt (.thrown "body-error"))

def start (mode : String) : TiedEntry.Work Backend TiedHash.Code :=
  Callbacks.begin { current := initial mode, pending := older }
    (TiedEntry.compile "x" (.bytes "temp") 7 body)

def entered (mode : String) : TiedEntry.Work Backend TiedHash.Code :=
  TiedEntry.runEntry driver 40 (initial mode) older "x" (.bytes "temp") 7 body

def transferred (mode : String) := TiedEntry.handoff (entered mode)

def finished (mode : String) := TiedEntry.runCleanup encoding driver 40 (entered mode)

def armedBeforeStore : TiedEntry.Work Backend TiedHash.Code :=
  Callbacks.run 8 (TiedEntry.driver driver) (start "before")

def readyToInstall (work : TiedEntry.Work Backend TiedHash.Code) : Bool := match work.cursor with
  | .ready (.call (.user (.store "x" (.bytes "temp"))) _ _) => true
  | _ => false

theorem arm_precedes_install_even_with_identical_older_frame :
    armedBeforeStore.state.pending = [.callback 7 (.store "x" (.bytes "old")), .callback 7 (.store "x" (.bytes "old"))] ∧
    readyToInstall armedBeforeStore = true ∧
    TiedEntry.startedRequests armedBeforeStore.trace = [
      .user (.exists "x"), .user (.fetch "x"), .arm 7 (.store "x" (.bytes "old"))] ∧
    armedBeforeStore.state.current.backend.tied.entries "x" = some (.bytes "old") := by decide

theorem paused_ticks_cannot_undo_or_repeat_arming :
    let paused := Callbacks.act (TiedEntry.driver driver) .pause { work := armedBeforeStore }
    (Callbacks.act (TiedEntry.driver driver) .tick paused).work = armedBeforeStore := rfl

theorem failed_save_leaves_only_older_frame :
    (entered "exists").state.pending = older ∧ (entered "fetch").state.pending = older ∧
    TiedEntry.armedFrames (completionHistory (entered "exists").trace) = [] ∧
    TiedEntry.armedFrames (completionHistory (entered "fetch").trace) = [] := by decide

theorem failed_install_keeps_armed_frame_and_never_runs_body :
    (entered "before").state.pending.length = 2 ∧ (entered "after").state.pending.length = 2 ∧
    (entered "before").state.current.backend.tied.entries "x" = some (.bytes "old") ∧
    (entered "after").state.current.backend.tied.entries "x" = some (.bytes "temp") := by decide

theorem own_scope_error_precedes_older_error :
    (finished "before").map (fun state => state.completed) = some [
      (.callback 7 (.store "x" (.bytes "old")), .raised "restore-first"),
      (.callback 7 (.store "x" (.bytes "old")), .raised "restore-older")] ∧
    (finished "before").map (fun state => state.reason) = some (.thrown "restore-older") := by decide

theorem rejected_preparation_does_not_misattribute_older_cleanup :
    (finished "exists").map (fun state => state.completed.length) = some 1 ∧
    (finished "fetch").map (fun state => state.completed.length) = some 1 ∧
    (finished "exists").map (fun state => state.reason) = some (.thrown "restore-first") := by decide

/-- The generic corollary infers the first restoration's ownership/result
from the actual log, despite the older frame's identical request and label. -/
theorem failed_install_refines_only_its_own_first_restoration :
    TiedHash.Executes (TiedHash.localize "x" (.bytes "temp") body)
      (TiedEntry.userHistory (completionHistory (entered "before").trace) ++
        [(.store "x" (.bytes "old"), .raised "restore-first")]) (.thrown "restore-first") := by
  obtain ⟨saved, restored, head, protocol, prefixReason⟩ :=
    TiedEntry.actual_first_cleanup_is_this_scopes_restoration driver encoding 40 40
      (initial "before") older "x" (.bytes "temp") 7 body (.thrown "install") rfl (by decide) (by decide)
  have knownHead : (finished "before").bind (fun work => work.completed.head?) =
      some (.callback 7 (.store "x" (.bytes "old")), .raised "restore-first") := by decide
  change (finished "before").bind (fun work => work.completed.head?) = _ at head
  have requestSame : Localization.restoration "x" saved = .store "x" (.bytes "old") := by
    have frameSame := congrArg (fun event => event.map Prod.fst) head
    rw [knownHead] at frameSame
    simpa using frameSame.symm
  have resultSame : restored = .raised "restore-first" := by
    have eventSame := congrArg (fun event => event.map Prod.snd) head
    rw [knownHead] at eventSame
    cases restored with
    | returned reply => simp [TiedEntry.completion] at eventSame
    | raised error =>
        simp [TiedEntry.completion] at eventSame
        subst error
        rfl
  simpa [entered, requestSame, resultSame, Localization.completedOutcome] using protocol

def effects (trace : List (Callbacks.Trace Request Reply String String)) : String := String.join <|
  trace.filterMap fun event => match event with | .effect event => some event | _ => none

def entryEffects (mode : String) : String := effects (entered mode).trace

def outcome (state : EffectfulUnwind.State Backend TiedHash.Request TiedHash.Reply TiedHash.Code String) : String :=
  match state.reason with | .thrown message => message | .normal => "normal" | .cancelled => "cancelled"

def line (mode : String) : String := match finished mode with
  | none => "missing handoff\n"
  | some state =>
      let value := match state.context.backend.tied.entries "x" with | some (.bytes value) => value | _ => "wrong"
      s!"{mode}: {entryEffects mode}{effects state.trace}end={outcome state} backend={value} restores={state.context.backend.restores}\n"

def observations : String := String.join (["exists", "fetch", "before", "after", "body"].map line)

end PerlLocal.TiedEntryExamples
