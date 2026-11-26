import PerlLocal.TiedHash

/-! Actual-trace characterization of the full-method tied-hash localization
protocol. This proves the explicit protocol's composition, not a Perl parser
or arbitrary magical provider refinement. -/

namespace PerlLocal.Localization
open Callbacks TiedHash

abbrev History := List (TiedHash.Request × TiedHash.Completion)

def restoration (key : String) : Option Value → TiedHash.Request
  | some value => .store key value
  | none => .delete key

def completedOutcome (completion : TiedHash.Completion) (initial : TiedHash.Outcome) : TiedHash.Outcome :=
  match completion with
  | .returned _ => initial
  | .raised error => .thrown error

/-- Completion of one restoration, including an actual failing callback. -/
theorem restoration_execution_is_single
    (key : String) (saved : Option Value) (initial final : TiedHash.Outcome)
    (history : History) (execution : TiedHash.Executes (restore key saved initial) history final) :
    ∃ completion, history = [(restoration key saved, completion)] ∧
      final = completedOutcome completion initial := by
  cases saved <;> cases execution with
  | returned _ _ _ reply history final rest =>
      cases rest
      exact ⟨.returned reply, rfl, rfl⟩
  | raised _ _ _ error history final rest =>
      cases rest
      exact ⟨.raised error, rfl, rfl⟩

/-- The first and last positions are installation and this scope's restoration.
The body may contain the same request values, including nested same-key locals. -/
def InstallationTrace (key : String) (value : Value) (saved : Option Value)
    (body : Program) (history : History) (final : TiedHash.Outcome) : Prop :=
  ∃ installed bodyHistory bodyOutcome restored,
    history = (.store key value, installed) :: bodyHistory ++ [(restoration key saved, restored)] ∧
    (match installed with
      | .returned _ => TiedHash.Executes body bodyHistory bodyOutcome
      | .raised error => bodyHistory = [] ∧ bodyOutcome = .thrown error) ∧
    final = completedOutcome restored bodyOutcome

theorem restoration_completion_executes
    (key : String) (saved : Option Value) (initial : TiedHash.Outcome)
    (completion : TiedHash.Completion) :
    TiedHash.Executes (restore key saved initial) [(restoration key saved, completion)]
      (completedOutcome completion initial) := by
  cases saved <;> cases completion with
  | returned reply => exact .returned _ _ _ _ _ _ (.halt _)
  | raised error => exact .raised _ _ _ _ _ _ (.halt _)

theorem installation_execution_has_armed_restoration
    (key : String) (value : Value) (saved : Option Value) (body : Program)
    (history : History) (final : TiedHash.Outcome)
    (execution : TiedHash.Executes (install key value saved body) history final) :
    InstallationTrace key value saved body history final := by
  cases execution with
  | returned _ _ _ reply history final rest =>
      obtain ⟨bodyHistory, cleanupHistory, bodyOutcome, split, bodyRun, cleanupRun⟩ :=
        execution_after_decomposes body (restore key saved) history final rest
      obtain ⟨restored, single, outcome⟩ :=
        restoration_execution_is_single key saved bodyOutcome final cleanupHistory cleanupRun
      exact ⟨.returned reply, bodyHistory, bodyOutcome, restored,
        by simp [split, single], bodyRun, outcome⟩
  | raised _ _ _ error history final rest =>
      obtain ⟨restored, single, outcome⟩ :=
        restoration_execution_is_single key saved (.thrown error) final history rest
      exact ⟨.raised error, [], .thrown error, restored, by simp [single], ⟨rfl, rfl⟩, outcome⟩

/-- The trace characterization is exact, not merely a permissive necessary condition. -/
theorem installation_trace_executes
    (key : String) (value : Value) (saved : Option Value) (body : Program)
    (history : History) (final : TiedHash.Outcome)
    (characterized : InstallationTrace key value saved body history final) :
    TiedHash.Executes (install key value saved body) history final := by
  obtain ⟨installed, bodyHistory, bodyOutcome, restored, split, bodyRun, outcome⟩ := characterized
  subst history
  subst final
  cases installed with
  | returned reply =>
      exact .returned _ _ _ _ _ _ (executions_compose_after body (restore key saved)
        bodyHistory _ bodyOutcome _ bodyRun (restoration_completion_executes key saved bodyOutcome restored))
  | raised error =>
      obtain ⟨empty, reason⟩ := bodyRun
      subst bodyHistory
      subst bodyOutcome
      exact .raised _ _ _ _ _ _ (restoration_completion_executes key saved (.thrown error) restored)

/-- Successful preparation records absence without FETCH, or a fetched value
(including undef) after EXISTS reported presence. -/
inductive Prepared (key : String) : History → Option Value → Prop where
  | absent : Prepared key [(.exists key, .returned (.boolean false))] none
  | present (old : Value) : Prepared key
      [(.exists key, .returned (.boolean true)), (.fetch key, .returned (.value old))] (some old)

/-- Early rejection does not arm restoration for this entry. Invalid typed
replies are model interface errors, distinct from Perl truthiness/undef. -/
inductive Rejected (key : String) : History → TiedHash.Outcome → Prop where
  | existsFailed (error : String) : Rejected key [(.exists key, .raised error)] (.thrown error)
  | existsInvalidValue (value : Value) : Rejected key
      [(.exists key, .returned (.value value))] (.thrown "invalid EXISTS reply")
  | existsInvalidUnit : Rejected key
      [(.exists key, .returned .unit)] (.thrown "invalid EXISTS reply")
  | fetchFailed (error : String) : Rejected key
      [(.exists key, .returned (.boolean true)), (.fetch key, .raised error)] (.thrown error)
  | fetchInvalidBoolean (value : Bool) : Rejected key
      [(.exists key, .returned (.boolean true)), (.fetch key, .returned (.boolean value))]
      (.thrown "invalid FETCH reply")
  | fetchInvalidUnit : Rejected key
      [(.exists key, .returned (.boolean true)), (.fetch key, .returned .unit)]
      (.thrown "invalid FETCH reply")

def LocalizationTrace (key : String) (value : Value) (body : Program)
    (history : History) (final : TiedHash.Outcome) : Prop :=
  Rejected key history final ∨
    ∃ preparation remaining saved, history = preparation ++ remaining ∧
      Prepared key preparation saved ∧ InstallationTrace key value saved body remaining final

theorem localization_execution_builds_restoration
    (key : String) (value : Value) (body : Program) (history : History) (final : TiedHash.Outcome)
    (execution : TiedHash.Executes (localize key value body) history final) :
    LocalizationTrace key value body history final := by
  cases execution with
  | raised _ _ _ error history final rest =>
      cases rest
      exact .inl (.existsFailed error)
  | returned _ _ _ reply history final rest =>
      cases reply with
      | value old =>
          cases rest
          exact .inl (.existsInvalidValue old)
      | unit =>
          cases rest
          exact .inl .existsInvalidUnit
      | boolean presentFlag =>
          cases presentFlag with
          | false =>
              exact .inr ⟨_, history, none, rfl, .absent,
                installation_execution_has_armed_restoration key value none body history final rest⟩
          | true =>
              cases rest with
              | raised _ _ _ error history final rest =>
                  cases rest
                  exact .inl (.fetchFailed error)
              | returned _ _ _ reply history final rest =>
                  cases reply with
                  | boolean invalid =>
                      cases rest
                      exact .inl (.fetchInvalidBoolean invalid)
                  | unit =>
                      cases rest
                      exact .inl .fetchInvalidUnit
                  | value old =>
                      exact .inr ⟨_, history, some old, rfl, .present old,
                        installation_execution_has_armed_restoration key value (some old)
                          body history final rest⟩

theorem localization_trace_executes
    (key : String) (value : Value) (body : Program) (history : History) (final : TiedHash.Outcome)
    (characterized : LocalizationTrace key value body history final) :
    TiedHash.Executes (localize key value body) history final := by
  cases characterized with
  | inl rejected =>
      cases rejected with
      | existsFailed error => exact .raised _ _ _ _ _ _ (.halt _)
      | existsInvalidValue old => exact .returned _ _ _ _ _ _ (.halt _)
      | existsInvalidUnit => exact .returned _ _ _ _ _ _ (.halt _)
      | fetchFailed error => exact .returned _ _ _ _ _ _ (.raised _ _ _ _ _ _ (.halt _))
      | fetchInvalidBoolean invalid => exact .returned _ _ _ _ _ _ (.returned _ _ _ _ _ _ (.halt _))
      | fetchInvalidUnit => exact .returned _ _ _ _ _ _ (.returned _ _ _ _ _ _ (.halt _))
  | inr prepared =>
      obtain ⟨preparation, remaining, saved, split, prep, installed⟩ := prepared
      subst history
      cases prep with
      | absent =>
          exact .returned _ _ _ _ _ _
            (installation_trace_executes key value none body remaining final installed)
      | present old =>
          exact .returned _ _ _ _ _ _ (.returned _ _ _ _ _ _
            (installation_trace_executes key value (some old) body remaining final installed))

/-- Installation failure contributes no body completions, even when cleanup
also fails. The second failure replaces the first rather than skipping cleanup. -/
theorem failed_installation_has_only_restoration
    (key : String) (value : Value) (saved : Option Value) (body : Program)
    (error : String) (remaining : History) (final : TiedHash.Outcome)
    (execution : TiedHash.Executes (install key value saved body)
      ((.store key value, .raised error) :: remaining) final) :
    ∃ restored, remaining = [(restoration key saved, restored)] ∧
      final = completedOutcome restored (.thrown error) := by
  cases execution with
  | raised _ _ _ _ _ _ rest =>
      exact restoration_execution_is_single key saved (.thrown error) final remaining rest

/-- Arbitrary finite administrative suspension cannot omit or invent a scope's
restoration: the classifier uses the completion history of the actual run. -/
theorem suspended_localization_has_actual_restoration
    {ProviderState CallbackCode : Type}
    (driver : Provider ProviderState CallbackCode TiedHash.Request TiedHash.Reply String String)
    (state : ProviderState) (key : String) (value : Value) (body : Program)
    (schedule : List Action) (final : TiedHash.Outcome)
    (terminal : (actions schedule driver { work := begin state (localize key value body) }).work.cursor =
      .ready (.halt final)) :
    LocalizationTrace key value body
      (completionHistory (actions schedule driver { work := begin state (localize key value body) }).work.trace)
      final := by
  exact localization_execution_builds_restoration key value body _ final
    (suspended_terminal_run_has_actual_protocol_execution driver schedule state _ final terminal)

end PerlLocal.Localization
