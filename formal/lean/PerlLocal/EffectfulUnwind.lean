import PerlLocal.UnifiedScopes
import PerlLocal.Callbacks

/-! Ordinary restorations and resumable callbacks share one prepared stack.
The in-flight frame remains part of the pending cursor until actual return or
throw. Provider ticks may update ordinary state; older cleanup consumes that
returned state. Preparation, reentrancy, callback roots and pool integration
are separate obligations. Administrative suspension is not cancellation. -/

namespace PerlLocal.EffectfulUnwind
open Places AggregateViews MixedPaths

structure Context (Backend : Type) where
  machine : MixedPaths.Machine
  backend : Backend

inductive Frame (Request : Type) where
  | ordinary (frame : UnifiedScopes.Frame)
  | callback (occurrence : Nat) (request : Request)
  deriving DecidableEq, Repr

inductive Completion (Reply : Type) where
  | ordinary
  | returned (reply : Reply)
  | raised (error : String)
  deriving DecidableEq, Repr

inductive Cursor (Request Code : Type) where
  | ready (pending : List (Frame Request))
  | active (ticket occurrence : Nat) (request : Request) (code : Code) (older : List (Frame Request))

structure State (Backend Request Reply Code Event : Type) where
  context : Context Backend
  cursor : Cursor Request Code
  completed : List (Frame Request × Completion Reply) := []
  trace : List (Callbacks.Trace (Nat × Request) Reply String Event) := []
  nextTicket : Nat := 0
  reason : UnifiedScopes.Reason := .normal
  blocked : Bool := false

abbrev Driver (Backend Request Reply Code Event : Type) :=
  Callbacks.Provider (Context Backend) Code Request Reply String Event

def begin (context : Context Backend) (pending : List (Frame Request)) (reason : UnifiedScopes.Reason) :
    State Backend Request Reply Code Event := { context, cursor := .ready pending, reason }

def pendingFrames : Cursor Request Code → List (Frame Request)
  | .ready pending => pending
  | .active _ occurrence request _ older => .callback occurrence request :: older

def completedFrames (completed : List (Frame Request × Completion Reply)) : List (Frame Request) :=
  completed.map Prod.fst

def CompatibleCompletion : Frame Request × Completion Reply → Prop
  | (.ordinary _, .ordinary) => True
  | (.callback _ _, .returned _) => True
  | (.callback _ _, .raised _) => True
  | _ => False

def CompletionKinds (completed : List (Frame Request × Completion Reply)) : Prop :=
  ∀ event ∈ completed, CompatibleCompletion event

def step (encoding : MixedPaths.Encoding) (driver : Driver Backend Request Reply Code Event)
    (state : State Backend Request Reply Code Event) : State Backend Request Reply Code Event :=
  if state.blocked then state else
    match state.cursor with
    | .ready [] => state
    | .ready (.ordinary frame :: rest) =>
        match UnifiedScopes.restoreFrame encoding frame state.context.machine with
        | none => { state with blocked := true }
        | some machine => { state with
            context := { state.context with machine }
            cursor := .ready rest
            completed := state.completed ++ [(.ordinary frame, .ordinary)] }
    | .ready (.callback occurrence request :: rest) => { state with
        cursor := .active state.nextTicket occurrence request (driver.start request state.context) rest
        trace := state.trace ++ [.started state.nextTicket (occurrence, request)]
        nextTicket := state.nextTicket + 1 }
    | .active ticket occurrence request code older =>
        let result := driver.tick code state.context
        let updated := { state with
          context := result.state
          trace := state.trace ++ result.events.map Callbacks.Trace.effect }
        match result.result with
        | .more code => { updated with cursor := .active ticket occurrence request code older }
        | .returned reply => { updated with
            cursor := .ready older
            completed := state.completed ++ [(.callback occurrence request, .returned reply)]
            trace := updated.trace ++ [.returned ticket (occurrence, request) reply] }
        | .raised error => { updated with
            cursor := .ready older
            completed := state.completed ++ [(.callback occurrence request, .raised error)]
            trace := updated.trace ++ [.raised ticket (occurrence, request) error]
            reason := .thrown error }

def run : Nat → MixedPaths.Encoding → Driver Backend Request Reply Code Event →
    State Backend Request Reply Code Event → State Backend Request Reply Code Event
  | 0, _, _, state => state
  | fuel + 1, encoding, driver, state => run fuel encoding driver (step encoding driver state)

theorem append_compatible_completion (completed : List (Frame Request × Completion Reply)) (event : Frame Request × Completion Reply)
    (valid : CompletionKinds completed) (compatible : CompatibleCompletion event) : CompletionKinds (completed ++ [event]) := by
  intro entry member
  rcases List.mem_append.mp member with member | member
  · exact valid entry member
  · simp only [List.mem_singleton] at member
    subst entry
    exact compatible

theorem step_preserves_completion_kinds (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (state : State Backend Request Reply Code Event)
    (valid : CompletionKinds state.completed) : CompletionKinds (step encoding driver state).completed := by
  cases blocked : state.blocked with
  | true => simpa [step, blocked] using valid
  | false =>
      cases cursor : state.cursor with
      | ready pending =>
          cases pending with
          | nil => simpa [step, blocked, cursor] using valid
          | cons frame rest =>
              cases frame with
              | callback occurrence request => simpa [step, blocked, cursor] using valid
              | ordinary frame =>
                  cases restored : UnifiedScopes.restoreFrame encoding frame state.context.machine with
                  | none => simpa [step, blocked, cursor, restored] using valid
                  | some machine =>
                      simpa [step, blocked, cursor, restored] using
                        append_compatible_completion state.completed (.ordinary frame, .ordinary) valid True.intro
      | active ticket occurrence request code older =>
          cases result : (driver.tick code state.context).result with
          | more next => simpa [step, blocked, cursor, result] using valid
          | returned reply =>
              simpa [step, blocked, cursor, result] using
                append_compatible_completion state.completed (.callback occurrence request, .returned reply) valid True.intro
          | raised error =>
              simpa [step, blocked, cursor, result] using
                append_compatible_completion state.completed (.callback occurrence request, .raised error) valid True.intro

theorem run_preserves_completion_kinds (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (fuel : Nat) (state : State Backend Request Reply Code Event)
    (valid : CompletionKinds state.completed) : CompletionKinds (run fuel encoding driver state).completed := by
  induction fuel generalizing state with
  | zero => exact valid
  | succ fuel ih => exact ih _ (step_preserves_completion_kinds encoding driver state valid)

theorem step_preserves_completed_prefix_and_pending_suffix (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (state : State Backend Request Reply Code Event) :
    completedFrames (step encoding driver state).completed ++ pendingFrames (step encoding driver state).cursor =
      completedFrames state.completed ++ pendingFrames state.cursor := by
  cases blocked : state.blocked with
  | true => simp [step, blocked]
  | false =>
      cases cursor : state.cursor with
      | ready pending =>
          cases pending with
          | nil => simp [step, blocked, cursor]
          | cons frame rest =>
              cases frame with
              | ordinary frame =>
                  cases restored : UnifiedScopes.restoreFrame encoding frame state.context.machine <;>
                    simp [step, blocked, cursor, restored, completedFrames, pendingFrames, List.map_append, List.append_assoc]
              | callback occurrence request => simp [step, blocked, cursor, pendingFrames]
      | active ticket occurrence request code older =>
          cases result : (driver.tick code state.context).result <;>
            simp [step, blocked, cursor, result, completedFrames, pendingFrames, List.map_append, List.append_assoc]

theorem run_preserves_completed_prefix_and_pending_suffix (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (fuel : Nat) (state : State Backend Request Reply Code Event) :
    completedFrames (run fuel encoding driver state).completed ++ pendingFrames (run fuel encoding driver state).cursor =
      completedFrames state.completed ++ pendingFrames state.cursor := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih => exact (ih _).trans (step_preserves_completed_prefix_and_pending_suffix encoding driver state)

theorem terminal_run_has_actual_frame_order (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (fuel : Nat) (context : Context Backend)
    (pending : List (Frame Request)) (reason : UnifiedScopes.Reason)
    (terminal : (run fuel encoding driver (begin context pending reason)).cursor = .ready []) :
    completedFrames (run fuel encoding driver (begin context pending reason)).completed = pending := by
  have history := run_preserves_completed_prefix_and_pending_suffix encoding driver fuel (begin context pending reason)
  rw [terminal] at history
  simpa [begin, completedFrames, pendingFrames] using history

def dispatchLabels (trace : List (Callbacks.Trace (Nat × Request) Reply String Event)) : List (Nat × Request) :=
  trace.filterMap fun event => match event with
    | .started _ label => some label
    | _ => none

def completedCallbacks (completed : List (Frame Request × Completion Reply)) : List (Nat × Request) :=
  completed.filterMap fun event => match event.1 with
    | .callback occurrence request => some (occurrence, request)
    | _ => none

def activeLabel : Cursor Request Code → List (Nat × Request)
  | .ready _ => []
  | .active _ occurrence request _ _ => [(occurrence, request)]

/-- Not just fresh tickets: dispatches are exactly the completed callback
occurrences plus, at most, the current in-flight head. Identical requests keep
positional multiplicity; the provider cannot push onto the outer stack. -/
theorem step_keeps_dispatch_completion_correspondence (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (state : State Backend Request Reply Code Event)
    (consistent : dispatchLabels state.trace = completedCallbacks state.completed ++ activeLabel state.cursor) :
    dispatchLabels (step encoding driver state).trace =
      completedCallbacks (step encoding driver state).completed ++ activeLabel (step encoding driver state).cursor := by
  have noEffects : ∀ events : List Event, List.filterMap (fun _ => (none : Option (Nat × Request))) events = [] := by
    intro events
    induction events with
    | nil => rfl
    | cons event rest ih => exact ih
  cases blocked : state.blocked with
  | true => simpa [step, blocked] using consistent
  | false =>
      cases cursor : state.cursor with
      | ready pending =>
          cases pending with
          | nil => simpa [step, blocked, cursor] using consistent
          | cons frame rest =>
              cases frame with
              | ordinary frame =>
                  cases restored : UnifiedScopes.restoreFrame encoding frame state.context.machine <;>
                    simpa [step, blocked, cursor, restored, dispatchLabels, completedCallbacks,
                      activeLabel, List.filterMap_append] using consistent
              | callback occurrence request =>
                  simpa [step, blocked, cursor, dispatchLabels, completedCallbacks, activeLabel,
                    List.filterMap_append] using congrArg (fun labels => labels ++ [(occurrence, request)]) consistent
      | active ticket occurrence request code older =>
          cases result : (driver.tick code state.context).result <;>
            simpa [step, blocked, cursor, result, dispatchLabels, completedCallbacks, activeLabel,
              List.filterMap_append, List.filterMap_map, Function.comp_def, List.append_assoc, noEffects] using consistent

theorem run_dispatches_each_pending_occurrence_once (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (fuel : Nat) (context : Context Backend)
    (pending : List (Frame Request)) (reason : UnifiedScopes.Reason) :
    let result := run fuel encoding driver (begin context pending reason)
    dispatchLabels result.trace = completedCallbacks result.completed ++ activeLabel result.cursor := by
  have general : ∀ fuel (state : State Backend Request Reply Code Event),
      dispatchLabels state.trace = completedCallbacks state.completed ++ activeLabel state.cursor →
      dispatchLabels (run fuel encoding driver state).trace =
        completedCallbacks (run fuel encoding driver state).completed ++ activeLabel (run fuel encoding driver state).cursor := by
    intro fuel
    induction fuel with
    | zero => intro state consistent; exact consistent
    | succ fuel ih => intro state consistent; exact ih _ (step_keeps_dispatch_completion_correspondence encoding driver state consistent)
  exact general fuel (begin context pending reason) rfl

theorem callback_progress_keeps_same_occurrence (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (state : State Backend Request Reply Code Event)
    (ticket occurrence : Nat) (request : Request) (code next : Code) (older : List (Frame Request))
    (running : state.blocked = false) (active : state.cursor = .active ticket occurrence request code older)
    (progress : (driver.tick code state.context).result = .more next) :
    (step encoding driver state).cursor = .active ticket occurrence request next older ∧
      (step encoding driver state).nextTicket = state.nextTicket ∧
      (step encoding driver state).context = (driver.tick code state.context).state := by
  simp [step, running, active, progress]

theorem throwing_callback_passes_actual_state_to_older_cleanup (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (state : State Backend Request Reply Code Event)
    (ticket occurrence : Nat) (request : Request) (code : Code) (older : List (Frame Request)) (error : String)
    (running : state.blocked = false) (active : state.cursor = .active ticket occurrence request code older)
    (failed : (driver.tick code state.context).result = .raised error) :
    (step encoding driver state).context = (driver.tick code state.context).state ∧
      (step encoding driver state).cursor = .ready older ∧
      (step encoding driver state).reason = .thrown error := by
  simp [step, running, active, failed]

def finalReason : List (Frame Request × Completion Reply) → UnifiedScopes.Reason → UnifiedScopes.Reason
  | [], reason => reason
  | (_, .raised error) :: rest, _ => finalReason rest (.thrown error)
  | _ :: rest, reason => finalReason rest reason

theorem step_preserves_final_failure_fold (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (state : State Backend Request Reply Code Event)
    (consistent : state.reason = finalReason state.completed initial) :
    (step encoding driver state).reason = finalReason (step encoding driver state).completed initial := by
  have append : ∀ (events : List (Frame Request × Completion Reply)) event reason,
      finalReason (events ++ [event]) reason = finalReason [event] (finalReason events reason) := by
    intro events
    induction events with
    | nil => intros; rfl
    | cons head rest ih =>
        intro event reason
        obtain ⟨frame, completion⟩ := head
        cases completion <;> simp [finalReason, ih]
  cases blocked : state.blocked with
  | true => simpa [step, blocked] using consistent
  | false =>
      cases cursor : state.cursor with
      | ready pending =>
          cases pending with
          | nil => simpa [step, blocked, cursor] using consistent
          | cons frame rest =>
              cases frame with
              | ordinary frame =>
                  cases restored : UnifiedScopes.restoreFrame encoding frame state.context.machine <;>
                    simpa [step, blocked, cursor, restored, append, finalReason] using consistent
              | callback occurrence request => simpa [step, blocked, cursor] using consistent
      | active ticket occurrence request code older =>
          cases result : (driver.tick code state.context).result <;>
            simp [step, blocked, cursor, result, append, finalReason, consistent]

theorem run_reason_is_last_actual_callback_error (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (fuel : Nat) (context : Context Backend)
    (pending : List (Frame Request)) (initial : UnifiedScopes.Reason) :
    let result := run fuel encoding driver (begin context pending initial)
    result.reason = finalReason result.completed initial := by
  have general : ∀ fuel (state : State Backend Request Reply Code Event),
      state.reason = finalReason state.completed initial →
      (run fuel encoding driver state).reason = finalReason (run fuel encoding driver state).completed initial := by
    intro fuel
    induction fuel with
    | zero => intro state consistent; exact consistent
    | succ fuel ih => intro state consistent; exact ih _ (step_preserves_final_failure_fold encoding driver state consistent)
  exact general fuel (begin context pending initial) rfl

structure Scheduled (Backend Request Reply Code Event : Type) where
  work : State Backend Request Reply Code Event
  paused : Bool := false

def act (encoding : MixedPaths.Encoding) (driver : Driver Backend Request Reply Code Event)
    (action : Callbacks.Action) (scheduled : Scheduled Backend Request Reply Code Event) : Scheduled Backend Request Reply Code Event :=
  match action with
  | .pause => { scheduled with paused := true }
  | .resume => { scheduled with paused := false }
  | .tick => if scheduled.paused then scheduled else { scheduled with work := step encoding driver scheduled.work }

def actions : List Callbacks.Action → MixedPaths.Encoding → Driver Backend Request Reply Code Event →
    Scheduled Backend Request Reply Code Event → Scheduled Backend Request Reply Code Event
  | [], _, _, scheduled => scheduled
  | action :: rest, encoding, driver, scheduled => actions rest encoding driver (act encoding driver action scheduled)

theorem administrative_suspension_keeps_full_effectful_state (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (schedule : List Callbacks.Action)
    (scheduled : Scheduled Backend Request Reply Code Event) :
    (actions schedule encoding driver scheduled).work =
      run (Callbacks.activeTicks schedule scheduled.paused) encoding driver scheduled.work := by
  induction schedule generalizing scheduled with
  | nil => rfl
  | cons action rest ih =>
      cases action with
      | pause => simpa [actions, act, Callbacks.activeTicks] using ih { scheduled with paused := true }
      | resume => simpa [actions, act, Callbacks.activeTicks] using ih { scheduled with paused := false }
      | tick =>
          cases paused : scheduled.paused with
          | true => simpa [actions, act, Callbacks.activeTicks, paused] using ih scheduled
          | false =>
              simpa [actions, act, Callbacks.activeTicks, paused, Nat.one_add, run] using
                ih { scheduled with work := step encoding driver scheduled.work }

theorem suspended_terminal_run_has_actual_frame_order (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (schedule : List Callbacks.Action) (context : Context Backend)
    (pending : List (Frame Request)) (reason : UnifiedScopes.Reason)
    (terminal : (actions schedule encoding driver { work := begin context pending reason }).work.cursor = .ready []) :
    completedFrames (actions schedule encoding driver { work := begin context pending reason }).work.completed = pending := by
  have erased := administrative_suspension_keeps_full_effectful_state encoding driver schedule { work := begin context pending reason }
  rw [erased] at terminal ⊢
  exact terminal_run_has_actual_frame_order encoding driver _ context pending reason terminal

def LegacyEmpty (context : Context Backend) : Prop := context.machine.core.state.scope.frames = []

/-- Unconstrained providers can manufacture hidden legacy frames. Preservation
is a separate, explicit contract, not a consequence of the order theorem. -/
def Hygienic (driver : Driver Backend Request Reply Code Event) : Prop :=
  ∀ code context, LegacyEmpty context → LegacyEmpty (driver.tick code context).state

theorem step_preserves_legacy_hygiene (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (hygienic : Hygienic driver)
    (state : State Backend Request Reply Code Event) (empty : LegacyEmpty state.context) :
    LegacyEmpty (step encoding driver state).context := by
  cases blocked : state.blocked with
  | true => simpa [step, blocked] using empty
  | false =>
      cases cursor : state.cursor with
      | ready pending =>
          cases pending with
          | nil => simpa [step, blocked, cursor] using empty
          | cons frame rest =>
              cases frame with
              | callback occurrence request => simpa [step, blocked, cursor] using empty
              | ordinary frame =>
                  cases restored : UnifiedScopes.restoreFrame encoding frame state.context.machine with
                  | none => simpa [step, blocked, cursor, restored] using empty
                  | some machine =>
                      have kept := UnifiedScopes.restoring_frame_keeps_heap_supply_and_legacy
                        encoding frame state.context.machine machine restored
                      simpa [step, blocked, cursor, restored, LegacyEmpty] using kept.2.2.trans empty
      | active ticket occurrence request code older =>
          have preserved := hygienic code state.context empty
          cases result : (driver.tick code state.context).result <;>
            simpa [step, blocked, cursor, result] using preserved

theorem run_preserves_legacy_hygiene (encoding : MixedPaths.Encoding)
    (driver : Driver Backend Request Reply Code Event) (hygienic : Hygienic driver) (fuel : Nat)
    (state : State Backend Request Reply Code Event) (empty : LegacyEmpty state.context) :
    LegacyEmpty (run fuel encoding driver state).context := by
  induction fuel generalizing state with
  | zero => exact empty
  | succ fuel ih => exact ih _ (step_preserves_legacy_hygiene encoding driver hygienic state empty)

end PerlLocal.EffectfulUnwind
