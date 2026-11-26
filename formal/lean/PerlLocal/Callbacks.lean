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
  | returned (ticket : Nat) (reply : Reply)
  | raised (ticket : Nat) (error : Error)

inductive Cursor (Code Request Reply Error Event Outcome : Type) where
  | ready (script : Script Request Reply Error Event Outcome)
  | active (ticket : Nat) (code : Code)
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
        cursor := .active machine.nextTicket (provider.start request machine.state) success failure
        nextTicket := machine.nextTicket + 1
        trace := machine.trace ++ [.started machine.nextTicket request] }
  | .active ticket code success failure =>
      let result := provider.tick code machine.state
      let updated := { machine with
        state := result.state
        trace := machine.trace ++ result.events.map Trace.effect }
      match result.result with
      | .more code => { updated with cursor := .active ticket code success failure }
      | .returned reply =>
          { updated with
            cursor := .ready (success reply)
            trace := updated.trace ++ [.returned ticket reply] }
      | .raised error =>
          { updated with
            cursor := .ready (failure error)
            trace := updated.trace ++ [.raised ticket error] }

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
    (ticket : Nat) (code : Code) (success) (failure)
    (active : machine.cursor = .active ticket code success failure) :
    startedTickets (advance provider machine).trace = startedTickets machine.trace ∧
      (advance provider machine).nextTicket = machine.nextTicket := by
  cases result : (provider.tick code machine.state).result <;>
    simp [advance, active, result, startedTickets, List.filterMap_append,
      List.filterMap_map, Function.comp_def]

theorem completed_callback_chooses_saved_success_continuation
    (provider : Provider State Code Request Reply Error Event)
    (machine : Machine State Code Request Reply Error Event Outcome)
    (ticket : Nat) (code : Code) (success) (failure) (reply : Reply)
    (active : machine.cursor = .active ticket code success failure)
    (completed : (provider.tick code machine.state).result = .returned reply) :
    (advance provider machine).cursor = .ready (success reply) := by
  simp [advance, active, completed]

theorem failed_callback_chooses_saved_failure_continuation
    (provider : Provider State Code Request Reply Error Event)
    (machine : Machine State Code Request Reply Error Event Outcome)
    (ticket : Nat) (code : Code) (success) (failure) (error : Error)
    (active : machine.cursor = .active ticket code success failure)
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
  | active ticket code success failure =>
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

end PerlLocal.Callbacks
