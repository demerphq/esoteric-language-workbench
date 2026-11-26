import Std

/-! Resumable effectful callbacks. Scheduler pauses never restart a request.
The provider is deterministic for the supplied state/input stream. Peer and
clock changes must be represented in that stream, not hidden by this theorem. -/

namespace PerlLocal.Callbacks

inductive Script (Request Reply Error Event Outcome : Type) where
  | halt (outcome : Outcome)
  | emit (event : Event) (next : Script Request Reply Error Event Outcome)
  | call (request : Request)
      (success : Reply → Script Request Reply Error Event Outcome)
      (failure : Error → Script Request Reply Error Event Outcome)

def after (script : Script Request Reply Error Event Outcome)
    (continuation : Outcome → Script Request Reply Error Event Outcome) :
    Script Request Reply Error Event Outcome :=
  match script with
  | .halt outcome => continuation outcome
  | .emit event next => .emit event (after next continuation)
  | .call request success failure => .call request
      (fun reply => after (success reply) continuation)
      (fun error => after (failure error) continuation)

inductive Completion (Reply Error : Type) where
  | returned (reply : Reply)
  | raised (error : Error)
  deriving DecidableEq, Repr

inductive Executes (Request Reply Error Event Outcome : Type) :
    Script Request Reply Error Event Outcome → List (Request × Completion Reply Error) → Outcome → Prop where
  | halt (outcome) : Executes _ _ _ _ _ (.halt outcome) [] outcome
  | emit (event) (next) (history) (outcome) : Executes _ _ _ _ _ next history outcome →
      Executes _ _ _ _ _ (.emit event next) history outcome
  | returned (request) (success) (failure) (reply) (history) (outcome) :
      Executes _ _ _ _ _ (success reply) history outcome →
      Executes _ _ _ _ _ (.call request success failure) ((request, .returned reply) :: history) outcome
  | raised (request) (success) (failure) (error) (history) (outcome) :
      Executes _ _ _ _ _ (failure error) history outcome →
      Executes _ _ _ _ _ (.call request success failure) ((request, .raised error) :: history) outcome

/-- A completed composition splits its actual history at the body outcome.
No arbitrary completion witness replaces either observed segment. -/
theorem execution_after_decomposes
    (program : Script Request Reply Error Event Outcome)
    (continuation : Outcome → Script Request Reply Error Event Outcome)
    (history : List (Request × Completion Reply Error)) (final : Outcome)
    (execution : Executes Request Reply Error Event Outcome
      (after program continuation) history final) :
    ∃ beforeHistory afterHistory middle, history = beforeHistory ++ afterHistory ∧
      Executes Request Reply Error Event Outcome program beforeHistory middle ∧
      Executes Request Reply Error Event Outcome (continuation middle) afterHistory final := by
  induction program generalizing history final with
  | halt outcome => exact ⟨[], history, outcome, rfl, .halt outcome, execution⟩
  | emit event next ih =>
      cases execution with
      | emit _ _ _ _ rest =>
          obtain ⟨beforeHistory, afterHistory, middle, split, body, cleanup⟩ := ih _ _ rest
          exact ⟨beforeHistory, afterHistory, middle, split, .emit _ _ _ _ body, cleanup⟩
  | call request success failure successIH failureIH =>
      cases execution with
      | returned _ _ _ reply history final rest =>
          obtain ⟨beforeHistory, afterHistory, middle, split, body, cleanup⟩ := successIH reply _ _ rest
          exact ⟨(request, .returned reply) :: beforeHistory, afterHistory, middle,
            by simp [split], .returned _ _ _ _ _ _ body, cleanup⟩
      | raised _ _ _ error history final rest =>
          obtain ⟨beforeHistory, afterHistory, middle, split, body, cleanup⟩ := failureIH error _ _ rest
          exact ⟨(request, .raised error) :: beforeHistory, afterHistory, middle,
            by simp [split], .raised _ _ _ _ _ _ body, cleanup⟩

theorem executions_compose_after
    (program : Script Request Reply Error Event Outcome)
    (continuation : Outcome → Script Request Reply Error Event Outcome)
    (beforeHistory afterHistory : List (Request × Completion Reply Error)) (middle final : Outcome)
    (body : Executes Request Reply Error Event Outcome program beforeHistory middle)
    (cleanup : Executes Request Reply Error Event Outcome (continuation middle) afterHistory final) :
    Executes Request Reply Error Event Outcome (after program continuation)
      (beforeHistory ++ afterHistory) final := by
  induction body with
  | halt => exact cleanup
  | emit event next history outcome body ih => exact .emit _ _ _ _ (ih cleanup)
  | returned request success failure reply history outcome body ih =>
      exact .returned _ _ _ _ _ _ (ih cleanup)
  | raised request success failure error history outcome body ih =>
      exact .raised _ _ _ _ _ _ (ih cleanup)

inductive Result (Code Reply Error : Type) where
  | more (code : Code)
  | returned (reply : Reply)
  | raised (error : Error)

structure ProviderStep (State Code Reply Error Event : Type) where
  state : State
  events : List Event
  result : Result Code Reply Error

structure Provider (State Code Request Reply Error Event : Type) where
  start : Request → State → Code
  tick : Code → State → ProviderStep State Code Reply Error Event

inductive Trace (Request Reply Error Event : Type) where
  | started (ticket : Nat) (request : Request)
  | effect (event : Event)
  | returned (ticket : Nat) (request : Request) (reply : Reply)
  | raised (ticket : Nat) (request : Request) (error : Error)

inductive Cursor (Code Request Reply Error Event Outcome : Type) where
  | ready (script : Script Request Reply Error Event Outcome)
  | active (ticket : Nat) (request : Request) (code : Code)
      (success : Reply → Script Request Reply Error Event Outcome)
      (failure : Error → Script Request Reply Error Event Outcome)

structure Machine (State Code Request Reply Error Event Outcome : Type) where
  state : State
  cursor : Cursor Code Request Reply Error Event Outcome
  nextTicket : Nat := 0
  trace : List (Trace Request Reply Error Event) := []

def begin (state : State) (script : Script Request Reply Error Event Outcome) :
    Machine State Code Request Reply Error Event Outcome :=
  { state, cursor := .ready script }

def advance (provider : Provider State Code Request Reply Error Event)
    (machine : Machine State Code Request Reply Error Event Outcome) :
    Machine State Code Request Reply Error Event Outcome :=
  match machine.cursor with
  | .ready (.halt _) => machine
  | .ready (.emit event next) =>
      { machine with
        cursor := .ready next
        trace := machine.trace ++ [.effect event] }
  | .ready (.call request success failure) =>
      { machine with
        cursor := .active machine.nextTicket request (provider.start request machine.state) success failure
        nextTicket := machine.nextTicket + 1
        trace := machine.trace ++ [.started machine.nextTicket request] }
  | .active ticket request code success failure =>
      let result := provider.tick code machine.state
      let updated := { machine with
        state := result.state
        trace := machine.trace ++ result.events.map Trace.effect }
      match result.result with
      | .more code => { updated with cursor := .active ticket request code success failure }
      | .returned reply =>
          { updated with
            cursor := .ready (success reply)
            trace := updated.trace ++ [.returned ticket request reply] }
      | .raised error =>
          { updated with
            cursor := .ready (failure error)
            trace := updated.trace ++ [.raised ticket request error] }

def run : Nat → Provider State Code Request Reply Error Event →
    Machine State Code Request Reply Error Event Outcome →
    Machine State Code Request Reply Error Event Outcome
  | 0, _, machine => machine
  | fuel + 1, provider, machine => run fuel provider (advance provider machine)

inductive Action where
  | tick | pause | resume
  deriving DecidableEq, Repr

structure Scheduled (State Code Request Reply Error Event Outcome : Type) where
  work : Machine State Code Request Reply Error Event Outcome
  paused : Bool := false

def act (provider : Provider State Code Request Reply Error Event) (action : Action)
    (scheduled : Scheduled State Code Request Reply Error Event Outcome) :
    Scheduled State Code Request Reply Error Event Outcome :=
  match action with
  | .pause => { scheduled with paused := true }
  | .resume => { scheduled with paused := false }
  | .tick => if scheduled.paused then scheduled
      else { scheduled with work := advance provider scheduled.work }

def actions : List Action → Provider State Code Request Reply Error Event →
    Scheduled State Code Request Reply Error Event Outcome →
    Scheduled State Code Request Reply Error Event Outcome
  | [], _, scheduled => scheduled
  | action :: rest, provider, scheduled => actions rest provider (act provider action scheduled)

def activeTicks : List Action → Bool → Nat
  | [], _ => 0
  | .pause :: rest, _ => activeTicks rest true
  | .resume :: rest, _ => activeTicks rest false
  | .tick :: rest, paused => if paused then activeTicks rest true
      else 1 + activeTicks rest false

/-- Equality includes provider state, complete callback/control continuation,
ticket supply, effect trace, pending handlers and terminal outcome. -/
theorem administrative_suspension_refines_uninterrupted_execution
    (provider : Provider State Code Request Reply Error Event)
    (schedule : List Action)
    (scheduled : Scheduled State Code Request Reply Error Event Outcome) :
    (actions schedule provider scheduled).work =
      run (activeTicks schedule scheduled.paused) provider scheduled.work := by
  induction schedule generalizing scheduled with
  | nil => rfl
  | cons action rest ih =>
      cases action with
      | pause => simpa [actions, act, activeTicks] using ih { scheduled with paused := true }
      | resume => simpa [actions, act, activeTicks] using ih { scheduled with paused := false }
      | tick =>
          cases paused : scheduled.paused with
          | true => simpa [actions, act, activeTicks, paused] using ih scheduled
          | false =>
              simpa [actions, act, activeTicks, paused, Nat.one_add, run] using
                ih { scheduled with work := advance provider scheduled.work }

theorem pause_keeps_active_callback
    (provider : Provider State Code Request Reply Error Event)
    (scheduled : Scheduled State Code Request Reply Error Event Outcome) :
    (act provider .pause scheduled).work = scheduled.work := rfl

theorem paused_ticks_do_not_replay_effects
    (provider : Provider State Code Request Reply Error Event)
    (scheduled : Scheduled State Code Request Reply Error Event Outcome)
    (paused : scheduled.paused = true) :
    (act provider .tick scheduled).work = scheduled.work := by simp [act, paused]

def startedTickets (trace : List (Trace Request Reply Error Event)) : List Nat :=
  trace.filterMap fun event => match event with
    | .started ticket _ => some ticket
    | _ => none

theorem effects_do_not_forge_starts (trace : List (Trace Request Reply Error Event))
    (events : List Event) :
    startedTickets (trace ++ events.map Trace.effect) = startedTickets trace := by
  simp [startedTickets, List.filterMap_append, List.filterMap_map]

theorem active_callback_step_does_not_redispatch
    (provider : Provider State Code Request Reply Error Event)
    (machine : Machine State Code Request Reply Error Event Outcome)
    (ticket : Nat) (request : Request) (code : Code) (success) (failure)
    (active : machine.cursor = .active ticket request code success failure) :
    startedTickets (advance provider machine).trace = startedTickets machine.trace ∧
      (advance provider machine).nextTicket = machine.nextTicket := by
  cases result : (provider.tick code machine.state).result <;>
    simp [advance, active, result, startedTickets, List.filterMap_append,
      List.filterMap_map, Function.comp_def]

theorem completed_callback_chooses_saved_success_continuation
    (provider : Provider State Code Request Reply Error Event)
    (machine : Machine State Code Request Reply Error Event Outcome)
    (ticket : Nat) (request : Request) (code : Code) (success) (failure) (reply : Reply)
    (active : machine.cursor = .active ticket request code success failure)
    (completed : (provider.tick code machine.state).result = .returned reply) :
    (advance provider machine).cursor = .ready (success reply) := by
  simp [advance, active, completed]

theorem failed_callback_chooses_saved_failure_continuation
    (provider : Provider State Code Request Reply Error Event)
    (machine : Machine State Code Request Reply Error Event Outcome)
    (ticket : Nat) (request : Request) (code : Code) (success) (failure) (error : Error)
    (active : machine.cursor = .active ticket request code success failure)
    (completed : (provider.tick code machine.state).result = .raised error) :
    (advance provider machine).cursor = .ready (failure error) := by
  simp [advance, active, completed]

theorem advance_keeps_fresh_request_tickets
    (provider : Provider State Code Request Reply Error Event)
    (machine : Machine State Code Request Reply Error Event Outcome)
    (fresh : startedTickets machine.trace = List.range machine.nextTicket) :
    startedTickets (advance provider machine).trace =
      List.range (advance provider machine).nextTicket := by
  simp only [startedTickets] at fresh
  cases cursor : machine.cursor with
  | ready script =>
      cases script <;> simp [advance, cursor, startedTickets, List.filterMap_append,
        fresh, List.range_succ]
  | active ticket request code success failure =>
      cases result : (provider.tick code machine.state).result <;>
        simp [advance, cursor, result, startedTickets, List.filterMap_append,
          List.filterMap_map, Function.comp_def, fresh]

theorem run_keeps_fresh_request_tickets
    (provider : Provider State Code Request Reply Error Event) (fuel : Nat)
    (machine : Machine State Code Request Reply Error Event Outcome)
    (fresh : startedTickets machine.trace = List.range machine.nextTicket) :
    startedTickets (run fuel provider machine).trace =
      List.range (run fuel provider machine).nextTicket := by
  induction fuel generalizing machine with
  | zero => exact fresh
  | succ fuel ih =>
      exact ih (advance provider machine) (advance_keeps_fresh_request_tickets provider machine fresh)

/-- Each ticket is issued once; a resumed callback cannot redispatch it. -/
theorem request_dispatch_is_at_most_once
    (provider : Provider State Code Request Reply Error Event) (fuel : Nat)
    (state : State) (script : Script Request Reply Error Event Outcome) :
    (startedTickets (run fuel provider (begin state script)).trace).Nodup := by
  rw [run_keeps_fresh_request_tickets provider fuel (begin state script) (by rfl)]
  have unique : ∀ count : Nat, (List.range count).Nodup := by
    intro count
    induction count with
    | zero => exact List.Pairwise.nil
    | succ count ih =>
        rw [List.range_succ, List.nodup_append]
        refine ⟨ih, by simp, ?_⟩
        intro first member second singleton
        simp only [List.mem_singleton] at singleton
        subst second
        exact Nat.ne_of_lt (List.mem_range.mp member)
  exact unique _

def completionHistory (trace : List (Trace Request Reply Error Event)) :
    List (Request × Completion Reply Error) :=
  trace.filterMap fun event => match event with
    | .returned _ request reply => some (request, .returned reply)
    | .raised _ request error => some (request, .raised error)
    | _ => none

def completedAt (provider : Provider State Code Request Reply Error Event)
    (machine : Machine State Code Request Reply Error Event Outcome) :
    List (Request × Completion Reply Error) :=
  match machine.cursor with
  | .ready _ => []
  | .active _ request code _ _ => match (provider.tick code machine.state).result with
      | .more _ => []
      | .returned reply => [(request, .returned reply)]
      | .raised error => [(request, .raised error)]

def runCompletions : Nat → Provider State Code Request Reply Error Event →
    Machine State Code Request Reply Error Event Outcome → List (Request × Completion Reply Error)
  | 0, _, _ => []
  | fuel + 1, provider, machine =>
      completedAt provider machine ++ runCompletions fuel provider (advance provider machine)

theorem advance_records_actual_completion
    (provider : Provider State Code Request Reply Error Event)
    (machine : Machine State Code Request Reply Error Event Outcome) :
    completionHistory (advance provider machine).trace =
      completionHistory machine.trace ++ completedAt provider machine := by
  cases cursor : machine.cursor with
  | ready script => cases script <;>
      simp [advance, cursor, completedAt, completionHistory, List.filterMap_append]
  | active ticket request code success failure =>
      cases result : (provider.tick code machine.state).result <;>
        simp [advance, cursor, result, completedAt, completionHistory,
          List.filterMap_append, List.filterMap_map, Function.comp_def, List.append_assoc]

theorem run_records_actual_completions
    (provider : Provider State Code Request Reply Error Event) (fuel : Nat)
    (machine : Machine State Code Request Reply Error Event Outcome) :
    completionHistory (run fuel provider machine).trace =
      completionHistory machine.trace ++ runCompletions fuel provider machine := by
  induction fuel generalizing machine with
  | zero => simp [run, runCompletions]
  | succ fuel ih =>
      simp only [run, runCompletions]
      rw [ih, advance_records_actual_completion, List.append_assoc]

inductive Finishes (Code Request Reply Error Event Outcome : Type) :
    Cursor Code Request Reply Error Event Outcome → List (Request × Completion Reply Error) → Outcome → Prop where
  | ready {program history outcome} : Executes Request Reply Error Event Outcome program history outcome →
      Finishes _ _ _ _ _ _ (.ready program) history outcome
  | success {ticket request code success failure reply history outcome} :
      Executes Request Reply Error Event Outcome (success reply) history outcome →
      Finishes _ _ _ _ _ _ (.active ticket request code success failure)
        ((request, .returned reply) :: history) outcome
  | failure {ticket request code success failure error history outcome} :
      Executes Request Reply Error Event Outcome (failure error) history outcome →
      Finishes _ _ _ _ _ _ (.active ticket request code success failure)
        ((request, .raised error) :: history) outcome

theorem advance_reflects_protocol_completion
    (provider : Provider State Code Request Reply Error Event)
    (machine : Machine State Code Request Reply Error Event Outcome)
    (history : List (Request × Completion Reply Error)) (outcome : Outcome)
    (finished : Finishes Code Request Reply Error Event Outcome
      (advance provider machine).cursor history outcome) :
    Finishes Code Request Reply Error Event Outcome machine.cursor
      (completedAt provider machine ++ history) outcome := by
  cases cursor : machine.cursor with
  | ready script =>
      cases script with
      | halt result => simpa [advance, cursor, completedAt] using finished
      | emit event next =>
          simp only [advance, cursor] at finished
          cases finished with
          | ready execution =>
              simp only [completedAt, cursor, List.nil_append]
              exact .ready (.emit _ _ _ _ execution)
      | call request success failure =>
          simp only [advance, cursor] at finished
          simp only [completedAt, cursor, List.nil_append]
          cases finished with
          | success execution => exact .ready (.returned _ _ _ _ _ _ execution)
          | failure execution => exact .ready (.raised _ _ _ _ _ _ execution)
  | active ticket request code success failure =>
      cases result : (provider.tick code machine.state).result with
      | more next =>
          simp only [advance, cursor, result] at finished
          simp only [completedAt, cursor, result, List.nil_append]
          cases finished with
          | success execution => exact .success execution
          | failure execution => exact .failure execution
      | returned reply =>
          simp only [advance, cursor, result] at finished
          cases finished with
          | ready execution =>
              simp only [completedAt, cursor, result, List.singleton_append]
              exact .success execution
      | raised error =>
          simp only [advance, cursor, result] at finished
          cases finished with
          | ready execution =>
              simp only [completedAt, cursor, result, List.singleton_append]
              exact .failure execution

theorem run_reflects_protocol_completion
    (provider : Provider State Code Request Reply Error Event) (fuel : Nat)
    (machine : Machine State Code Request Reply Error Event Outcome)
    (history : List (Request × Completion Reply Error)) (outcome : Outcome)
    (finished : Finishes Code Request Reply Error Event Outcome
      (run fuel provider machine).cursor history outcome) :
    Finishes Code Request Reply Error Event Outcome machine.cursor
      (runCompletions fuel provider machine ++ history) outcome := by
  induction fuel generalizing machine with
  | zero => simpa [run, runCompletions] using finished
  | succ fuel ih =>
      have remaining := ih (advance provider machine) finished
      have previous := advance_reflects_protocol_completion provider machine _ outcome remaining
      simpa [runCompletions, List.append_assoc] using previous

/-- The history is extracted from the ACTUAL terminal machine trace, not
an existential choice of replies that would make a protocol execute. -/
theorem terminal_run_has_actual_protocol_execution
    (provider : Provider State Code Request Reply Error Event) (fuel : Nat)
    (state : State) (program : Script Request Reply Error Event Outcome) (outcome : Outcome)
    (terminal : (run fuel provider (begin state program)).cursor = .ready (.halt outcome)) :
    Executes Request Reply Error Event Outcome program
      (completionHistory (run fuel provider (begin state program)).trace) outcome := by
  have finished : Finishes Code Request Reply Error Event Outcome
      (run fuel provider (begin state program)).cursor [] outcome := by
    rw [terminal]
    exact .ready (.halt outcome)
  have reflected := run_reflects_protocol_completion provider fuel (begin state program) [] outcome finished
  have execution : Executes Request Reply Error Event Outcome program
      (runCompletions fuel provider (begin state program)) outcome := by
    cases reflected with
    | ready execution => simpa using execution
  rw [run_records_actual_completions]
  simpa [begin, completionHistory] using execution

theorem suspended_terminal_run_has_actual_protocol_execution
    (provider : Provider State Code Request Reply Error Event) (schedule : List Action)
    (state : State) (program : Script Request Reply Error Event Outcome) (outcome : Outcome)
    (terminal : (actions schedule provider { work := begin state program }).work.cursor =
      .ready (.halt outcome)) :
    Executes Request Reply Error Event Outcome program
      (completionHistory (actions schedule provider { work := begin state program }).work.trace) outcome := by
  have erased := administrative_suspension_refines_uninterrupted_execution provider schedule
    { work := begin state program }
  rw [erased] at terminal ⊢
  exact terminal_run_has_actual_protocol_execution provider _ state program outcome terminal

end PerlLocal.Callbacks
