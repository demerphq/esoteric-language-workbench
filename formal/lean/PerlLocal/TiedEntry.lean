import PerlLocal.Localization
import PerlLocal.EffectfulUnwind

/-! Full-method tied-hash entry uses an internal atomic arm request between
successful save and installation. User callbacks cannot mutate pending frames.
The body is a lifted callback script, with no localizing or arm primitive. -/

namespace PerlLocal.TiedEntry
open Callbacks

inductive Request where
  | user (request : TiedHash.Request)
  | arm (occurrence : Nat) (request : TiedHash.Request)
  deriving DecidableEq, Repr

inductive Code (Inner : Type) where
  | user (code : Inner)
  | arm (occurrence : Nat) (request : TiedHash.Request)

structure Context (Backend : Type) where
  current : EffectfulUnwind.Context Backend
  pending : List (EffectfulUnwind.Frame TiedHash.Request)

abbrev Program := Script Request TiedHash.Reply String String TiedHash.Outcome
abbrev History := List (Request × TiedHash.Completion)
abbrev Work (Backend Inner : Type) := Callbacks.Machine (Context Backend) (Code Inner)
  Request TiedHash.Reply String String TiedHash.Outcome

def driver (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String) :
    Provider (Context Backend) (Code Inner) Request TiedHash.Reply String String where
  start request context := match request with
    | .user request => .user (provider.start request context.current)
    | .arm occurrence request => .arm occurrence request
  tick code context := match code with
    | .arm occurrence request => {
        state := { context with pending := .callback occurrence request :: context.pending }
        events := []
        result := .returned .unit }
    | .user code =>
        let result := provider.tick code context.current
        { state := { context with current := result.state }
          events := result.events
          result := match result.result with
            | .more next => .more (.user next)
            | .returned reply => .returned reply
            | .raised error => .raised error }

def lift : TiedHash.Program → Program
  | .halt outcome => .halt outcome
  | .emit event next => .emit event (lift next)
  | .call request success failure => .call (.user request)
      (fun reply => lift (success reply)) (fun error => lift (failure error))

def install (key : String) (value : Value) (saved : Option Value) (occurrence : Nat) (body : TiedHash.Program) : Program :=
  .call (.arm occurrence (Localization.restoration key saved))
    (fun _ => .call (.user (.store key value))
      (fun _ => lift body) (fun error => .halt (.thrown error)))
    (fun error => .halt (.thrown error))

def compile (key : String) (value : Value) (occurrence : Nat) (body : TiedHash.Program) : Program :=
  .call (.user (.exists key))
    (fun reply => match reply with
      | .boolean false => install key value none occurrence body
      | .boolean true => .call (.user (.fetch key))
          (fun reply => match reply with
            | .value old => install key value (some old) occurrence body
            | _ => .halt (.thrown "invalid FETCH reply"))
          (fun error => .halt (.thrown error))
      | _ => .halt (.thrown "invalid EXISTS reply"))
    (fun error => .halt (.thrown error))

def userHistory (history : History) : Localization.History := history.filterMap fun event =>
  match event.1 with
  | .user request => some (request, event.2)
  | .arm _ _ => none

def liftHistory (history : Localization.History) : History := history.map fun event => (.user event.1, event.2)

def armedFrames (history : History) : List (EffectfulUnwind.Frame TiedHash.Request) := history.filterMap fun event =>
  match event with
  | (.arm occurrence request, .returned _) => some (.callback occurrence request)
  | _ => none

theorem armed_frames_append (first last : History) :
    armedFrames (first ++ last) = armedFrames first ++ armedFrames last := by
  simp [armedFrames, List.filterMap_append]

theorem user_history_append (first last : History) :
    userHistory (first ++ last) = userHistory first ++ userHistory last := by
  simp [userHistory, List.filterMap_append]

inductive Matches : Request → Code Inner → Prop where
  | user (request : TiedHash.Request) (code : Inner) : Matches (.user request) (.user code)
  | arm (occurrence : Nat) (request : TiedHash.Request) : Matches (.arm occurrence request) (.arm occurrence request)

def Aligned (work : Work Backend Inner) : Prop := match work.cursor with
  | .ready _ => True
  | .active _ request code _ _ => Matches request code

theorem advance_keeps_request_code_alignment
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (work : Work Backend Inner) (aligned : Aligned work) : Aligned (Callbacks.advance (driver provider) work) := by
  cases cursor : work.cursor with
  | ready program =>
      cases program with
      | halt outcome => simp [Aligned, Callbacks.advance, cursor]
      | emit event next => simp [Aligned, Callbacks.advance, cursor]
      | call request success failure =>
          cases request <;> simp [Aligned, Callbacks.advance, cursor, driver] <;> constructor
  | active ticket request code success failure =>
      simp only [Aligned, cursor] at aligned
      cases aligned with
      | arm occurrence request => simp [Aligned, Callbacks.advance, cursor, driver]
      | user request code =>
          cases result : (provider.tick code work.state.current).result <;>
            simp [Aligned, Callbacks.advance, cursor, driver, result] <;> constructor

theorem filter_map_none (events : List α) : List.filterMap (fun _ => (none : Option β)) events = [] := by
  induction events with
  | nil => rfl
  | cons event rest ih => exact ih

theorem advance_keeps_actual_stack_history
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (work : Work Backend Inner) (older : List (EffectfulUnwind.Frame TiedHash.Request))
    (aligned : Aligned work)
    (stack : work.state.pending = (armedFrames (completionHistory work.trace)).reverse ++ older) :
    (Callbacks.advance (driver provider) work).state.pending =
      (armedFrames (completionHistory (Callbacks.advance (driver provider) work).trace)).reverse ++ older := by
  cases cursor : work.cursor with
  | ready program =>
      cases program <;> simpa [Callbacks.advance, cursor, completionHistory, armedFrames,
        List.filterMap_append] using stack
  | active ticket request code success failure =>
      simp only [Aligned, cursor] at aligned
      cases aligned with
      | arm occurrence request =>
          simpa [Callbacks.advance, cursor, driver, completionHistory, armedFrames,
            List.filterMap_append, List.reverse_append, List.append_assoc] using
              congrArg (fun frames => EffectfulUnwind.Frame.callback occurrence request :: frames) stack
      | user request code =>
          cases result : (provider.tick code work.state.current).result <;>
            simpa [Callbacks.advance, cursor, driver, result, completionHistory, armedFrames,
              List.filterMap_append, List.filterMap_map, Function.comp_def, filter_map_none] using stack

theorem run_keeps_actual_stack_history
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (fuel : Nat) (work : Work Backend Inner) (older : List (EffectfulUnwind.Frame TiedHash.Request))
    (aligned : Aligned work)
    (stack : work.state.pending = (armedFrames (completionHistory work.trace)).reverse ++ older) :
    (Callbacks.run fuel (driver provider) work).state.pending =
      (armedFrames (completionHistory (Callbacks.run fuel (driver provider) work).trace)).reverse ++ older := by
  induction fuel generalizing work with
  | zero => exact stack
  | succ fuel ih =>
      exact ih _ (advance_keeps_request_code_alignment provider work aligned)
        (advance_keeps_actual_stack_history provider work older aligned stack)

def SuccessfulArm (event : Request × TiedHash.Completion) : Prop := match event.1 with
  | .user _ => True
  | .arm _ _ => event.2 = .returned .unit

def ArmsSucceed (history : History) : Prop := ∀ event ∈ history, SuccessfulArm event

theorem arms_succeed_append (first last : History) (front : ArmsSucceed first) (back : ArmsSucceed last) :
    ArmsSucceed (first ++ last) := by
  intro event member
  rcases List.mem_append.mp member with member | member
  · exact front event member
  · exact back event member

theorem current_arm_completion_succeeds
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (work : Work Backend Inner) (aligned : Aligned work) : ArmsSucceed (completedAt (driver provider) work) := by
  cases cursor : work.cursor with
  | ready program => simp [completedAt, cursor, ArmsSucceed]
  | active ticket request code success failure =>
      simp only [Aligned, cursor] at aligned
      cases aligned with
      | arm occurrence request => simp [completedAt, cursor, driver, ArmsSucceed, SuccessfulArm]
      | user request code =>
          cases result : (provider.tick code work.state.current).result <;>
            simp [completedAt, cursor, driver, result, ArmsSucceed, SuccessfulArm]

theorem run_arms_succeed
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (fuel : Nat) (work : Work Backend Inner) (aligned : Aligned work) :
    ArmsSucceed (runCompletions fuel (driver provider) work) := by
  induction fuel generalizing work with
  | zero => simp [runCompletions, ArmsSucceed]
  | succ fuel ih =>
      exact arms_succeed_append _ _ (current_arm_completion_succeeds provider work aligned)
        (ih _ (advance_keeps_request_code_alignment provider work aligned))

theorem actual_arms_cannot_fail
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (fuel : Nat) (context : Context Backend) (program : Program) :
    ArmsSucceed (completionHistory (Callbacks.run fuel (driver provider) (Callbacks.begin context program)).trace) := by
  rw [run_records_actual_completions]
  simpa [Callbacks.begin, completionHistory] using
    run_arms_succeed provider fuel (Callbacks.begin context program) True.intro

theorem lifted_body_has_only_user_requests (body : TiedHash.Program) (history : History) (outcome : TiedHash.Outcome)
    (execution : Executes _ _ _ _ _ (lift body) history outcome) :
    ∃ original, history = liftHistory original ∧ TiedHash.Executes body original outcome := by
  induction body generalizing history outcome with
  | halt result => cases execution; exact ⟨[], rfl, .halt result⟩
  | emit event next ih =>
      cases execution with
      | emit _ _ _ _ rest =>
          obtain ⟨original, same, bodyRun⟩ := ih _ _ rest
          exact ⟨original, same, .emit _ _ _ _ bodyRun⟩
  | call request success failure successIH failureIH =>
      cases execution with
      | returned _ _ _ reply history outcome rest =>
          obtain ⟨original, same, bodyRun⟩ := successIH reply _ _ rest
          exact ⟨(request, .returned reply) :: original, by simp [same, liftHistory], .returned _ _ _ _ _ _ bodyRun⟩
      | raised _ _ _ error history outcome rest =>
          obtain ⟨original, same, bodyRun⟩ := failureIH error _ _ rest
          exact ⟨(request, .raised error) :: original, by simp [same, liftHistory], .raised _ _ _ _ _ _ bodyRun⟩

theorem lifted_history_has_no_arms (history : Localization.History) : armedFrames (liftHistory history) = [] := by
  induction history with
  | nil => rfl
  | cons event rest ih => simp [liftHistory, armedFrames]

theorem lifted_history_recovers_user_history (history : Localization.History) : userHistory (liftHistory history) = history := by
  induction history with
  | nil => rfl
  | cons event rest ih => simpa [liftHistory, userHistory] using ih

def Installation (key : String) (value : Value) (saved : Option Value) (occurrence : Nat) (body : TiedHash.Program)
    (history : History) (outcome : TiedHash.Outcome) : Prop :=
  ∃ installed bodyHistory,
    history = (.arm occurrence (Localization.restoration key saved), .returned .unit) ::
      (.user (.store key value), installed) :: liftHistory bodyHistory ∧
    (match installed with
      | .returned _ => TiedHash.Executes body bodyHistory outcome
      | .raised error => bodyHistory = [] ∧ outcome = .thrown error)

theorem installation_arms_before_store (key : String) (value : Value) (saved : Option Value) (occurrence : Nat)
    (body : TiedHash.Program) (history : History) (outcome : TiedHash.Outcome)
    (safe : ArmsSucceed history) (execution : Executes _ _ _ _ _ (install key value saved occurrence body) history outcome) :
    Installation key value saved occurrence body history outcome := by
  cases execution with
  | raised _ _ _ error history outcome rest =>
      have impossible := safe (.arm occurrence (Localization.restoration key saved), .raised error) (by simp)
      simp [SuccessfulArm] at impossible
  | returned _ _ _ reply history outcome rest =>
      have replyIsUnit := safe (.arm occurrence (Localization.restoration key saved), .returned reply) (by simp)
      simp only [SuccessfulArm] at replyIsUnit
      cases replyIsUnit
      cases rest with
      | raised _ _ _ error history outcome rest =>
          cases rest
          exact ⟨.raised error, [], rfl, ⟨rfl, rfl⟩⟩
      | returned _ _ _ installed history outcome rest =>
          obtain ⟨original, same, bodyRun⟩ := lifted_body_has_only_user_requests body history outcome rest
          exact ⟨.returned installed, original, by simp [same], bodyRun⟩

def EntryTrace (key : String) (value : Value) (occurrence : Nat) (body : TiedHash.Program)
    (history : History) (outcome : TiedHash.Outcome) : Prop :=
  (Localization.Rejected key (userHistory history) outcome ∧ armedFrames history = []) ∨
    ∃ preparation remaining saved, history = liftHistory preparation ++ remaining ∧
      Localization.Prepared key preparation saved ∧ Installation key value saved occurrence body remaining outcome

theorem compiled_entry_has_exact_preparation_and_arm (key : String) (value : Value) (occurrence : Nat)
    (body : TiedHash.Program) (history : History) (outcome : TiedHash.Outcome)
    (safe : ArmsSucceed history) (execution : Executes _ _ _ _ _ (compile key value occurrence body) history outcome) :
    EntryTrace key value occurrence body history outcome := by
  cases execution with
  | raised _ _ _ error history outcome rest =>
      cases rest
      exact .inl ⟨.existsFailed error, rfl⟩
  | returned _ _ _ reply history outcome rest =>
      cases reply with
      | value old => cases rest; exact .inl ⟨.existsInvalidValue old, rfl⟩
      | unit => cases rest; exact .inl ⟨.existsInvalidUnit, rfl⟩
      | boolean presentFlag =>
          cases presentFlag with
          | false =>
              exact .inr ⟨_, history, none, rfl, .absent,
                installation_arms_before_store key value none occurrence body history outcome
                  (fun event member => safe event (List.mem_cons_of_mem _ member)) rest⟩
          | true =>
              cases rest with
              | raised _ _ _ error history outcome rest =>
                  cases rest
                  exact .inl ⟨.fetchFailed error, rfl⟩
              | returned _ _ _ reply history outcome rest =>
                  cases reply with
                  | boolean invalid => cases rest; exact .inl ⟨.fetchInvalidBoolean invalid, rfl⟩
                  | unit => cases rest; exact .inl ⟨.fetchInvalidUnit, rfl⟩
                  | value old =>
                      exact .inr ⟨_, history, some old, rfl, .present old,
                        installation_arms_before_store key value (some old) occurrence body history outcome
                          (fun event member => safe event (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))) rest⟩

theorem classified_entry_arms_exactly_one_or_none (key : String) (value : Value) (occurrence : Nat)
    (body : TiedHash.Program) (history : History) (outcome : TiedHash.Outcome)
    (classified : EntryTrace key value occurrence body history outcome) :
    armedFrames history = [] ∨ ∃ saved,
      armedFrames history = [.callback occurrence (Localization.restoration key saved)] := by
  cases classified with
  | inl rejected => exact .inl rejected.2
  | inr prepared =>
      obtain ⟨preparation, remaining, saved, split, prep, installed⟩ := prepared
      obtain ⟨installed, bodyHistory, rest, bodyRun⟩ := installed
      right
      refine ⟨saved, ?_⟩
      rw [split, armed_frames_append, lifted_history_has_no_arms, rest]
      change .callback occurrence (Localization.restoration key saved) :: armedFrames (liftHistory bodyHistory) = _
      rw [lifted_history_has_no_arms]

theorem actual_entry_preserves_stack_and_classifies_preparation
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (fuel : Nat) (context : EffectfulUnwind.Context Backend) (older : List (EffectfulUnwind.Frame TiedHash.Request))
    (key : String) (value : Value) (occurrence : Nat) (body : TiedHash.Program) (outcome : TiedHash.Outcome)
    (terminal : (Callbacks.run fuel (driver provider)
      (Callbacks.begin { current := context, pending := older } (compile key value occurrence body))).cursor = .ready (.halt outcome)) :
    let result := Callbacks.run fuel (driver provider)
      (Callbacks.begin { current := context, pending := older } (compile key value occurrence body))
    EntryTrace key value occurrence body (completionHistory result.trace) outcome ∧
      result.state.pending = (armedFrames (completionHistory result.trace)).reverse ++ older := by
  exact ⟨compiled_entry_has_exact_preparation_and_arm key value occurrence body _ outcome
      (actual_arms_cannot_fail provider fuel _ _) (terminal_run_has_actual_protocol_execution (driver provider) fuel _ _ outcome terminal),
    run_keeps_actual_stack_history provider fuel _ older True.intro rfl⟩

def reason : TiedHash.Outcome → UnifiedScopes.Reason
  | .normal => .normal
  | .thrown error => .thrown error
  | .cancelled => .cancelled

def handoff (work : Work Backend Inner) :
    Option (EffectfulUnwind.State Backend TiedHash.Request TiedHash.Reply Inner String) :=
  match work.cursor with
  | .ready (.halt outcome) => some (EffectfulUnwind.begin work.state.current work.state.pending (reason outcome))
  | _ => none

theorem handoff_uses_actual_state_and_pending_stack (work : Work Backend Inner) (outcome : TiedHash.Outcome)
    (terminal : work.cursor = .ready (.halt outcome)) :
    handoff work = some (EffectfulUnwind.begin work.state.current work.state.pending (reason outcome)) := by
  simp [handoff, terminal]

theorem armed_entry_plus_scope_restoration_matches_protocol
    (key : String) (value : Value) (occurrence : Nat) (body : TiedHash.Program) (history : History)
    (outcome : TiedHash.Outcome) (preparation : Localization.History) (saved : Option Value)
    (entryHistory : History)
    (split : history = liftHistory preparation ++ entryHistory)
    (prep : Localization.Prepared key preparation saved)
    (installed : Installation key value saved occurrence body entryHistory outcome)
    (restored : TiedHash.Completion) :
    TiedHash.Executes (TiedHash.localize key value body)
      (userHistory history ++ [(Localization.restoration key saved, restored)])
      (Localization.completedOutcome restored outcome) := by
  obtain ⟨installation, bodyHistory, rest, bodyRun⟩ := installed
  apply Localization.localization_trace_executes
  right
  refine ⟨preparation, (.store key value, installation) :: bodyHistory ++
    [(Localization.restoration key saved, restored)], saved, ?_, prep, ?_⟩
  · rw [split, user_history_append, lifted_history_recovers_user_history, rest]
    change (preparation ++ (.store key value, installation) :: userHistory (liftHistory bodyHistory)) ++ _ = _
    rw [lifted_history_recovers_user_history]
    simp [List.append_assoc]
  · exact ⟨installation, bodyHistory, outcome, restored, rfl, bodyRun, rfl⟩

theorem rejected_entry_matches_protocol_without_restoration
    (key : String) (value : Value) (body : TiedHash.Program) (history : History) (outcome : TiedHash.Outcome)
    (rejected : Localization.Rejected key (userHistory history) outcome) :
    TiedHash.Executes (TiedHash.localize key value body) (userHistory history) outcome := by
  exact Localization.localization_trace_executes key value body _ outcome (.inl rejected)

def startedRequests (trace : List (Trace Request TiedHash.Reply String String)) : List Request :=
  trace.filterMap fun event => match event with | .started _ request => some request | _ => none

/-- At the suspension point immediately after the atomic arm, installation
is READY but has not been dispatched. Existing frames remain as an exact tail. -/
theorem arm_is_pending_before_install_dispatch
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (work : Work Backend Inner) (key : String) (value : Value) (saved : Option Value) (occurrence : Nat)
    (body : TiedHash.Program) (ready : work.cursor = .ready (install key value saved occurrence body)) :
    let armed := Callbacks.advance (driver provider) (Callbacks.advance (driver provider) work)
    armed.state.pending = .callback occurrence (Localization.restoration key saved) :: work.state.pending ∧
    armed.cursor = .ready (.call (.user (.store key value)) (fun _ => lift body) (fun error => .halt (.thrown error))) ∧
    startedRequests armed.trace = startedRequests work.trace ++ [.arm occurrence (Localization.restoration key saved)] := by
  simp [Callbacks.advance, ready, install, driver, startedRequests, List.filterMap_append]

theorem failed_install_retains_cleanup_and_skips_body
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (work : Work Backend Inner) (ticket : Nat) (key : String) (value : Value) (code : Inner)
    (body : TiedHash.Program) (error : String)
    (active : work.cursor = .active ticket (.user (.store key value)) (.user code)
      (fun _ => lift body) (fun error => .halt (.thrown error)))
    (failed : (provider.tick code work.state.current).result = .raised error) :
    (Callbacks.advance (driver provider) work).cursor = .ready (.halt (.thrown error)) ∧
    (Callbacks.advance (driver provider) work).state.pending = work.state.pending ∧
    (Callbacks.advance (driver provider) work).state.current = (provider.tick code work.state.current).state := by
  simp [Callbacks.advance, active, driver, failed]

def completion (result : TiedHash.Completion) : EffectfulUnwind.Completion TiedHash.Reply := match result with
  | .returned reply => .returned reply
  | .raised error => .raised error

theorem first_scope_completion_determines_its_intermediate_reason
    (completed : List (EffectfulUnwind.Frame TiedHash.Request × EffectfulUnwind.Completion TiedHash.Reply))
    (frame : EffectfulUnwind.Frame TiedHash.Request) (result : TiedHash.Completion) (initial : TiedHash.Outcome)
    (first : completed.head? = some (frame, completion result)) :
    EffectfulUnwind.finalReason (completed.take 1) (reason initial) = reason (Localization.completedOutcome result initial) := by
  cases completed with
  | nil => simp at first
  | cons head rest =>
      simp only [List.head?_cons, Option.some.injEq] at first
      subst head
      cases result <;> rfl

theorem armed_scope_refines_protocol_through_first_cleanup
    (key : String) (value : Value) (occurrence : Nat) (body : TiedHash.Program) (history : History)
    (outcome : TiedHash.Outcome) (request : TiedHash.Request)
    (classified : EntryTrace key value occurrence body history outcome)
    (armed : armedFrames history = [.callback occurrence request])
    (completed : List (EffectfulUnwind.Frame TiedHash.Request × EffectfulUnwind.Completion TiedHash.Reply))
    (result : TiedHash.Completion) (first : completed.head? = some (.callback occurrence request, completion result)) :
    ∃ saved, request = Localization.restoration key saved ∧
      TiedHash.Executes (TiedHash.localize key value body) (userHistory history ++ [(request, result)])
        (Localization.completedOutcome result outcome) ∧
      EffectfulUnwind.finalReason (completed.take 1) (reason outcome) = reason (Localization.completedOutcome result outcome) := by
  cases classified with
  | inl rejected => rw [rejected.2] at armed; contradiction
  | inr prepared =>
      obtain ⟨preparation, remaining, saved, split, prep, installed⟩ := prepared
      obtain ⟨installation, bodyHistory, rest, bodyRun⟩ := installed
      have actualArm : armedFrames history = [.callback occurrence (Localization.restoration key saved)] := by
        rw [split, armed_frames_append, lifted_history_has_no_arms, rest]
        change .callback occurrence (Localization.restoration key saved) :: armedFrames (liftHistory bodyHistory) = _
        rw [lifted_history_has_no_arms]
      have same : request = Localization.restoration key saved := by simpa using armed.symm.trans actualArm
      refine ⟨saved, same, ?_, first_scope_completion_determines_its_intermediate_reason completed _ result outcome first⟩
      rw [same]
      exact armed_entry_plus_scope_restoration_matches_protocol key value occurrence body history outcome preparation saved remaining split prep
        ⟨installation, bodyHistory, rest, bodyRun⟩ result

/-- Execute save, internal arm, install and body without a restore handler. -/
def runEntry (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (fuel : Nat) (context : EffectfulUnwind.Context Backend) (older : List (EffectfulUnwind.Frame TiedHash.Request))
    (key : String) (value : Value) (occurrence : Nat) (body : TiedHash.Program) : Work Backend Inner :=
  Callbacks.run fuel (driver provider) (Callbacks.begin { current := context, pending := older } (compile key value occurrence body))

def runCleanup (encoding : MixedPaths.Encoding)
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (fuel : Nat) (work : Work Backend Inner) :=
  (handoff work).map (EffectfulUnwind.run fuel encoding provider)

/-- Instantiate the completion-level bridge with BOTH actual machines. Only
this scope's first restoration is compared; older failures may supersede it. -/
theorem actual_entry_and_first_cleanup_match_scope_protocol
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (encoding : MixedPaths.Encoding) (entryFuel cleanupFuel : Nat)
    (context : EffectfulUnwind.Context Backend) (older : List (EffectfulUnwind.Frame TiedHash.Request))
    (key : String) (value : Value) (occurrence : Nat) (body : TiedHash.Program) (outcome : TiedHash.Outcome)
    (request : TiedHash.Request) (restored : TiedHash.Completion)
    (terminal : (runEntry provider entryFuel context older key value occurrence body).cursor = .ready (.halt outcome))
    (armed : armedFrames (completionHistory (runEntry provider entryFuel context older key value occurrence body).trace) = [.callback occurrence request])
    (first : (runCleanup encoding provider cleanupFuel (runEntry provider entryFuel context older key value occurrence body)).bind
      (fun work => work.completed.head?) = some (.callback occurrence request, completion restored)) :
    ∃ saved, request = Localization.restoration key saved ∧
      TiedHash.Executes (TiedHash.localize key value body)
        (userHistory (completionHistory (runEntry provider entryFuel context older key value occurrence body).trace) ++ [(request, restored)])
        (Localization.completedOutcome restored outcome) := by
  have classified := (actual_entry_preserves_stack_and_classifies_preparation provider entryFuel context older
    key value occurrence body outcome terminal).1
  have transferred := handoff_uses_actual_state_and_pending_stack
    (runEntry provider entryFuel context older key value occurrence body) outcome terminal
  simp only [runCleanup, transferred, Option.map_some, Option.bind_some] at first
  obtain ⟨saved, same, protocol, intermediate⟩ := armed_scope_refines_protocol_through_first_cleanup
    key value occurrence body _ outcome request classified armed _ restored first
  exact ⟨saved, same, protocol⟩

/-- Successful preparation plus a nonempty ACTUAL cleanup log determines
which restoration belongs to this scope, even with identical older labels.
Neither a caller-supplied request match nor a supplied completion is assumed. -/
theorem actual_first_cleanup_is_this_scopes_restoration
    (provider : EffectfulUnwind.Driver Backend TiedHash.Request TiedHash.Reply Inner String)
    (encoding : MixedPaths.Encoding) (entryFuel cleanupFuel : Nat)
    (context : EffectfulUnwind.Context Backend) (older : List (EffectfulUnwind.Frame TiedHash.Request))
    (key : String) (value : Value) (occurrence : Nat) (body : TiedHash.Program) (outcome : TiedHash.Outcome)
    (terminal : (runEntry provider entryFuel context older key value occurrence body).cursor = .ready (.halt outcome))
    (armed : armedFrames (completionHistory (runEntry provider entryFuel context older key value occurrence body).trace) ≠ [])
    (nonempty : (runCleanup encoding provider cleanupFuel (runEntry provider entryFuel context older key value occurrence body)).bind
      (fun work => work.completed.head?) ≠ none) :
    ∃ saved restored,
      (runCleanup encoding provider cleanupFuel (runEntry provider entryFuel context older key value occurrence body)).bind
        (fun work => work.completed.head?) = some (.callback occurrence (Localization.restoration key saved), completion restored) ∧
      TiedHash.Executes (TiedHash.localize key value body)
        (userHistory (completionHistory (runEntry provider entryFuel context older key value occurrence body).trace) ++
          [(Localization.restoration key saved, restored)]) (Localization.completedOutcome restored outcome) ∧
      (runCleanup encoding provider cleanupFuel (runEntry provider entryFuel context older key value occurrence body)).map
        (fun work => EffectfulUnwind.finalReason (work.completed.take 1) (reason outcome)) =
          some (reason (Localization.completedOutcome restored outcome)) := by
  let entry := runEntry provider entryFuel context older key value occurrence body
  have transferred := handoff_uses_actual_state_and_pending_stack entry outcome terminal
  let cleanup := EffectfulUnwind.run cleanupFuel encoding provider
    (EffectfulUnwind.begin entry.state.current entry.state.pending (reason outcome))
  have facts := actual_entry_preserves_stack_and_classifies_preparation provider entryFuel context older
    key value occurrence body outcome terminal
  change EntryTrace key value occurrence body (completionHistory entry.trace) outcome ∧
    entry.state.pending = (armedFrames (completionHistory entry.trace)).reverse ++ older at facts
  rcases facts with ⟨classified, stack⟩
  cases classified with
  | inl rejected => exact False.elim (armed rejected.2)
  | inr prepared =>
      obtain ⟨preparation, remaining, saved, split, prep, installed⟩ := prepared
      obtain ⟨installation, bodyHistory, rest, bodyRun⟩ := installed
      have actualArm : armedFrames (completionHistory entry.trace) = [.callback occurrence (Localization.restoration key saved)] := by
        rw [split, armed_frames_append, lifted_history_has_no_arms, rest]
        change .callback occurrence (Localization.restoration key saved) :: armedFrames (liftHistory bodyHistory) = _
        rw [lifted_history_has_no_arms]
      rw [actualArm] at stack
      change entry.state.pending = .callback occurrence (Localization.restoration key saved) :: older at stack
      have history := EffectfulUnwind.run_preserves_completed_prefix_and_pending_suffix encoding provider cleanupFuel
        (EffectfulUnwind.begin entry.state.current entry.state.pending (reason outcome))
      change EffectfulUnwind.completedFrames cleanup.completed ++ EffectfulUnwind.pendingFrames cleanup.cursor = entry.state.pending at history
      rw [stack] at history
      have kinds := EffectfulUnwind.run_preserves_completion_kinds encoding provider cleanupFuel
        (EffectfulUnwind.begin entry.state.current entry.state.pending (reason outcome)) (by intro event member; cases member)
      change EffectfulUnwind.CompletionKinds cleanup.completed at kinds
      change (runCleanup encoding provider cleanupFuel entry).bind (fun work => work.completed.head?) ≠ none at nonempty
      change ∃ saved restored,
        (runCleanup encoding provider cleanupFuel entry).bind (fun work => work.completed.head?) =
          some (.callback occurrence (Localization.restoration key saved), completion restored) ∧
        TiedHash.Executes (TiedHash.localize key value body)
          (userHistory (completionHistory entry.trace) ++ [(Localization.restoration key saved, restored)])
          (Localization.completedOutcome restored outcome) ∧
        (runCleanup encoding provider cleanupFuel entry).map
          (fun work => EffectfulUnwind.finalReason (work.completed.take 1) (reason outcome)) =
          some (reason (Localization.completedOutcome restored outcome))
      simp only [runCleanup, transferred, Option.map_some, Option.bind_some] at nonempty ⊢
      change cleanup.completed.head? ≠ none at nonempty
      cases events : cleanup.completed with
      | nil => simp [events] at nonempty
      | cons head tail =>
          obtain ⟨frame, result⟩ := head
          rw [events] at history
          change frame :: _ = .callback occurrence (Localization.restoration key saved) :: older at history
          have same := (List.cons.inj history).1
          subst frame
          have compatible := kinds (.callback occurrence (Localization.restoration key saved), result) (by rw [events]; simp)
          have finish : ∀ restored, result = completion restored →
              ∃ saved restored,
                cleanup.completed.head? = some (.callback occurrence (Localization.restoration key saved), completion restored) ∧
                TiedHash.Executes (TiedHash.localize key value body)
                  (userHistory (completionHistory entry.trace) ++ [(Localization.restoration key saved, restored)])
                  (Localization.completedOutcome restored outcome) ∧
                some (EffectfulUnwind.finalReason (cleanup.completed.take 1) (reason outcome)) =
                  some (reason (Localization.completedOutcome restored outcome)) := by
            intro restored same
            have first : cleanup.completed.head? = some (.callback occurrence (Localization.restoration key saved), completion restored) := by
              rw [events]
              simp [same]
            exact ⟨saved, restored, first,
              armed_entry_plus_scope_restoration_matches_protocol key value occurrence body _ outcome preparation saved remaining
                split prep ⟨installation, bodyHistory, rest, bodyRun⟩ restored,
              congrArg some (first_scope_completion_determines_its_intermediate_reason cleanup.completed _ restored outcome first)⟩
          cases result with
          | ordinary => exact False.elim compatible
          | returned reply => simpa only [events] using finish (.returned reply) rfl
          | raised error => simpa only [events] using finish (.raised error) rfl

end PerlLocal.TiedEntry
