import PerlLocal.Model
import PerlLocal.Callbacks

/-! A concrete full-method tied-hash element protocol and a two-microstep
provider. User-visible effects occur before completion; failures can occur
before or after a backend mutation. This is not all perltie semantics. -/

namespace PerlLocal.TiedHash
open Callbacks

set_option maxRecDepth 16384

inductive Request where
  | exists (key : String)
  | fetch (key : String)
  | store (key : String) (value : Value)
  | delete (key : String)
  deriving DecidableEq, Repr

inductive Reply where
  | boolean (value : Bool)
  | value (value : Value)
  | unit
  deriving DecidableEq, Repr

inductive Outcome where
  | normal
  | thrown (error : String)
  | cancelled
  deriving DecidableEq, Repr

abbrev Program := Script Request Reply String String Outcome

def cleanupRequests : List Request → Outcome → Program
  | [], outcome => .halt outcome
  | request :: rest, outcome => .call request
      (fun _ => cleanupRequests rest outcome)
      (fun error => cleanupRequests rest (.thrown error))

def restore (key : String) (saved : Option Value) (outcome : Outcome) : Program :=
  let request := match saved with
    | some value => Request.store key value
    | none => Request.delete key
  cleanupRequests [request] outcome

theorem nested_cleanup_handlers_flatten_in_lifo_order
    (inner outer : List Request) (outcome : Outcome) :
    after (cleanupRequests inner outcome) (cleanupRequests outer) =
      cleanupRequests (inner ++ outer) outcome := by
  induction inner generalizing outcome with
  | nil => rfl
  | cons request rest ih => simp [cleanupRequests, after, ih]

abbrev Completion := Callbacks.Completion Reply String

/-- Successful finite protocol execution. Callback effects remain in the
provider state/trace; these labels record its supplied completion outcomes. -/
abbrev Executes := Callbacks.Executes Request Reply String String Outcome

def finalOutcome : List (Request × Completion) → Outcome → Outcome
  | [], outcome => outcome
  | (_, .returned _) :: rest, outcome => finalOutcome rest outcome
  | (_, .raised error) :: rest, _ => finalOutcome rest (.thrown error)

/-- No failed cleanup skips or retries an older request; the final reason
is the last supplied cleanup exception, or the original reason if none failed. -/
theorem completed_cleanup_preserves_order_and_final_exception
    (pending : List Request) (initial final : Outcome) (history : List (Request × Completion))
    (execution : Executes (cleanupRequests pending initial) history final) :
    history.map Prod.fst = pending ∧ final = finalOutcome history initial := by
  induction pending generalizing initial final history with
  | nil =>
      cases execution
      exact ⟨rfl, rfl⟩
  | cons request rest ih =>
      cases execution with
      | returned _ _ _ reply history final continuation =>
          obtain ⟨requests, outcome⟩ := ih initial final history continuation
          simp [requests, outcome, finalOutcome]
      | raised _ _ _ error history final continuation =>
          obtain ⟨requests, outcome⟩ := ih (.thrown error) final history continuation
          simp [requests, outcome, finalOutcome]

/-- Any terminating microstep cleanup execution has exactly the pending
request order, with results taken from its actual trace. -/
theorem terminating_driver_restores_actual_pending_order
    {ProviderState CallbackCode : Type}
    (driver : Provider ProviderState CallbackCode Request Reply String String)
    (state : ProviderState) (pending : List Request) (initial final : Outcome) (fuel : Nat)
    (terminal : (run fuel driver (begin state (cleanupRequests pending initial))).cursor =
      .ready (.halt final)) :
    let history := completionHistory (run fuel driver (begin state (cleanupRequests pending initial))).trace
    history.map Prod.fst = pending ∧ final = finalOutcome history initial := by
  exact completed_cleanup_preserves_order_and_final_exception pending initial final _
    (terminal_run_has_actual_protocol_execution driver fuel state _ final terminal)

theorem suspended_driver_restores_actual_pending_order
    {ProviderState CallbackCode : Type}
    (driver : Provider ProviderState CallbackCode Request Reply String String)
    (state : ProviderState) (pending : List Request) (initial final : Outcome) (schedule : List Action)
    (terminal : (actions schedule driver
      { work := begin state (cleanupRequests pending initial) }).work.cursor = .ready (.halt final)) :
    let history := completionHistory (actions schedule driver
      { work := begin state (cleanupRequests pending initial) }).work.trace
    history.map Prod.fst = pending ∧ final = finalOutcome history initial := by
  exact completed_cleanup_preserves_order_and_final_exception pending initial final _
    (suspended_terminal_run_has_actual_protocol_execution driver schedule state _ final terminal)

/-- The saved entry is already captured before the install call is issued.
Both install-success/body and install-failure paths run its restoration. -/
def install (key : String) (value : Value) (saved : Option Value) (body : Program) : Program :=
  .call (.store key value)
    (fun _ => after body (restore key saved))
    (fun error => restore key saved (.thrown error))

def localize (key : String) (value : Value) (body : Program) : Program :=
  .call (.exists key)
    (fun reply => match reply with
      | .boolean false => install key value none body
      | .boolean true => .call (.fetch key)
          (fun reply => match reply with
            | .value old => install key value (some old) body
            | _ => .halt (.thrown "invalid FETCH reply"))
          (fun error => .halt (.thrown error))
      | _ => .halt (.thrown "invalid EXISTS reply"))
    (fun error => .halt (.thrown error))

inductive FailurePoint where
  | before | after
  deriving DecidableEq, Repr

structure Failure where
  request : Request
  point : FailurePoint
  message : String
  deriving DecidableEq, Repr

structure State where
  entries : String → Option Value
  failures : List Failure := []

inductive Code where
  | announce (request : Request)
  | perform (request : Request)
  | fail (error : String)
  deriving DecidableEq, Repr

def valueText : Value → String
  | .undef => "undef"
  | .integer value => toString value
  | .bytes value => value
  | .reference location => s!"ref:{location}"

def requestText : Request → String
  | .exists key => s!"E{key} "
  | .fetch key => s!"F{key} "
  | .store key value => s!"S{key}={valueText value} "
  | .delete key => s!"D{key} "

def setEntry (entries : String → Option Value) (key : String) (value : Option Value) :
    String → Option Value := fun query => if query = key then value else entries query

def perform (state : State) : Request → State × Reply
  | .exists key => (state, .boolean (state.entries key).isSome)
  | .fetch key => (state, .value ((state.entries key).getD .undef))
  | .store key value => ({ state with entries := setEntry state.entries key (some value) }, .unit)
  | .delete key => ({ state with entries := setEntry state.entries key none }, .unit)

def provider : Provider State Code Request Reply String String where
  start request _ := .announce request
  tick code state := match code with
    | .fail error => { state, events := [], result := .raised error }
    | .announce request => { state, events := [requestText request], result := .more (.perform request) }
    | .perform request =>
        let failure := state.failures.find? (fun failure => failure.request == request)
        match failure with
        | some failure =>
            match failure.point with
            | .before => { state, events := [], result := .raised failure.message }
            | .after => { state := (perform state request).1, events := [], result := .more (.fail failure.message) }
        | none =>
            let result := perform state request
            { state := result.1, events := [], result := .returned result.2 }

abbrev Work := Machine State Code Request Reply String String Outcome

def effects (work : Work) : String :=
  String.join (work.trace.filterMap fun event => match event with
    | .effect event => some event
    | _ => none)

def result (work : Work) : Option Outcome :=
  match work.cursor with
  | .ready (.halt outcome) => some outcome
  | _ => none

def standardState : State :=
  { entries := fun key => if key = "x" then some (.bytes "a")
      else if key = "y" then some (.bytes "c") else none }

def body : Program := .emit "body " (.halt .normal)

def existing : Work := run 40 provider (begin standardState (localize "x" (.bytes "b") body))
def absent : Work := run 40 provider (begin standardState (localize "z" (.bytes "v") body))

theorem existing_entry_callback_order :
    effects existing = "Ex Fx Sx=b body Sx=a " ∧
    existing.state.entries "x" = some (.bytes "a") ∧ result existing = some .normal := by decide

theorem absent_entry_callback_order :
    effects absent = "Ez Sz=v body Dz " ∧ absent.state.entries "z" = none ∧
    result absent = some .normal := by decide

def originalProbe : Work := run 48 provider (begin standardState
  (after (localize "x" (.bytes "b") body) fun outcome => match outcome with
    | .normal => .emit "| " (after (localize "z" (.bytes "y") body)
        (fun result => .emit "\n" (.halt result)))
    | _ => .halt outcome))

theorem original_probe_matches_callback_order :
    effects originalProbe = "Ex Fx Sx=b body Sx=a | Ez Sz=y body Dz \n" := by decide

def fault (request : Request) (point : FailurePoint) (message : String) : Failure :=
  { request, point, message }

def failureCase (failure : Failure) (key : String) (value : Value) : Work :=
  run 80 provider (begin { standardState with failures := [failure] } (localize key value body))

def existingUndef : Work := run 40 provider (begin
  { standardState with entries := setEntry standardState.entries "x" (some .undef) }
  (localize "x" (.bytes "b") body))

theorem existing_undef_uses_store_not_delete :
    effects existingUndef = "Ex Fx Sx=b body Sx=undef " ∧
    existingUndef.state.entries "x" = some .undef ∧ result existingUndef = some .normal := by decide

theorem exists_failure_never_arms_restore :
    effects (failureCase (fault (.exists "x") .before "exists") "x" (.bytes "b")) = "Ex " := by decide

theorem fetch_failure_never_arms_restore :
    effects (failureCase (fault (.fetch "x") .before "fetch") "x" (.bytes "b")) = "Ex Fx " := by decide

theorem failed_install_still_restores_existing :
    let work := failureCase (fault (.store "x" (.bytes "b")) .before "install") "x" (.bytes "b")
    effects work = "Ex Fx Sx=b Sx=a " ∧ work.state.entries "x" = some (.bytes "a") ∧
      result work = some (.thrown "install") := by decide

theorem failed_install_after_mutation_still_deletes_absent :
    let work := failureCase (fault (.store "z" (.bytes "v")) .after "install") "z" (.bytes "v")
    effects work = "Ez Sz=v Dz " ∧ work.state.entries "z" = none ∧
      result work = some (.thrown "install") := by decide

def nested (outcome : Outcome) : Program :=
  localize "x" (.bytes "b")
    (localize "z" (.bytes "v")
      (localize "y" (.bytes "d") (.emit "body " (.halt outcome))))

def nestedCase (failures : List Failure) (outcome : Outcome) : Work :=
  run 48 provider (begin { standardState with failures } (nested outcome))

theorem nested_body_throw_restores_lifo :
    effects (nestedCase [] (.thrown "body")) =
      "Ex Fx Sx=b Ez Sz=v Ey Fy Sy=d body Sy=c Dz Sx=a " ∧
    result (nestedCase [] (.thrown "body")) = some (.thrown "body") := by decide

def severalFailures : List Failure := [
  fault (.store "y" (.bytes "c")) .before "restore-y",
  fault (.delete "z") .before "restore-z",
  fault (.store "x" (.bytes "a")) .before "restore-x"]

theorem cleanup_failures_continue_and_last_failure_wins :
    let work := nestedCase severalFailures (.thrown "body")
    effects work = "Ex Fx Sx=b Ez Sz=v Ey Fy Sy=d body Sy=c Dz Sx=a " ∧
    result work = some (.thrown "restore-x") ∧
    work.state.entries "x" = some (.bytes "b") ∧
    work.state.entries "y" = some (.bytes "d") ∧
    work.state.entries "z" = some (.bytes "v") := by decide

def afterFailures : List Failure := severalFailures.map fun failure =>
  { failure with point := .after }

theorem cleanup_after_mutation_does_not_roll_back_effects :
    let work := nestedCase afterFailures (.thrown "body")
    effects work = "Ex Fx Sx=b Ez Sz=v Ey Fy Sy=d body Sy=c Dz Sx=a " ∧
    result work = some (.thrown "restore-x") ∧
    work.state.entries "x" = some (.bytes "a") ∧
    work.state.entries "y" = some (.bytes "c") ∧
    work.state.entries "z" = none := by decide

def pauseEveryTick (fuel : Nat) : List Action :=
  (List.replicate fuel [Action.tick, .pause, .tick, .resume]).flatten

theorem pause_after_each_microstep_has_same_execution (state : State) (program : Program) (fuel : Nat) :
    (actions (pauseEveryTick fuel) provider { work := begin state program }).work =
      run fuel provider (begin state program) := by
  rw [administrative_suspension_refines_uninterrupted_execution]
  have count : activeTicks (pauseEveryTick fuel) false = fuel := by
    induction fuel with
    | zero => rfl
    | succ fuel ih => simp [pauseEveryTick, List.replicate_succ, activeTicks] at *; omega
  rw [count]

theorem effect_before_yield_then_throw_is_not_replayed :
    let initial := begin { standardState with failures := afterFailures }
      (nested (.thrown "body"))
    let paused := (actions (pauseEveryTick 48) provider { work := initial }).work
    effects paused = "Ex Fx Sx=b Ez Sz=v Ey Fy Sy=d body Sy=c Dz Sx=a " ∧
      result paused = some (.thrown "restore-x") ∧
      paused.state.entries "x" = some (.bytes "a") ∧
      paused.state.entries "z" = none := by decide

def outcomeText (work : Work) : String := match result work with
  | some .normal => "normal"
  | some (.thrown message) => message
  | some .cancelled => "cancelled"
  | none => "pending"

def backendText (work : Work) (key : String) : String :=
  match work.state.entries key with
  | none => "absent"
  | some value => valueText value

def preparationLine (label key : String) (work : Work) : String :=
  s!"{label}: {effects work}end={outcomeText work} {key}={backendText work key}\n"

def cleanupLine (label : String) (work : Work) : String :=
  s!"{label}: {effects work}end={outcomeText work} x={backendText work "x"} y={backendText work "y"} z={backendText work "z"}\n"

def preparationObservations : String :=
  preparationLine "exists" "x" (failureCase (fault (.exists "x") .before "exists") "x" (.bytes "b")) ++
  preparationLine "fetch" "x" (failureCase (fault (.fetch "x") .before "fetch") "x" (.bytes "b")) ++
  preparationLine "install" "x" (failureCase (fault (.store "x" (.bytes "b")) .before "install") "x" (.bytes "b")) ++
  preparationLine "absent-install" "z" (failureCase (fault (.store "z" (.bytes "v")) .after "install") "z" (.bytes "v")) ++
  preparationLine "existing-undef" "x" existingUndef

def cleanupObservations : String :=
  cleanupLine "body" (nestedCase [] (.thrown "body")) ++
  cleanupLine "before" (nestedCase severalFailures (.thrown "body")) ++
  cleanupLine "after" (nestedCase afterFailures (.thrown "body"))

def nestedSame : Program := localize "x" (.bytes "b")
  (localize "x" (.bytes "e")
    (localize "z" (.bytes "v")
      (localize "y" (.bytes "d") (.emit "body " (.halt (.thrown "body"))))))

def sameKeyCase (failures : List Failure) : Work :=
  run 64 provider (begin { standardState with failures } nestedSame)

theorem nested_same_key_restores_each_saved_value :
    effects (sameKeyCase []) =
      "Ex Fx Sx=b Ex Fx Sx=e Ez Sz=v Ey Fy Sy=d body Sy=c Dz Sx=b Sx=a " ∧
    (sameKeyCase []).state.entries "x" = some (.bytes "a") ∧
    result (sameKeyCase []) = some (.thrown "body") := by decide

theorem inner_install_failure_restores_inner_and_outer_saved_values :
    let work := sameKeyCase [fault (.store "x" (.bytes "e")) .before "inner-install"]
    effects work = "Ex Fx Sx=b Ex Fx Sx=e Sx=b Sx=a " ∧
    work.state.entries "x" = some (.bytes "a") ∧
    result work = some (.thrown "inner-install") := by decide

def sameKeyObservations : String :=
  cleanupLine "body" (sameKeyCase []) ++
  cleanupLine "before" (sameKeyCase severalFailures) ++
  cleanupLine "install" (sameKeyCase [fault (.store "x" (.bytes "e")) .before "inner-install"])

def competingFailures (present : Bool) (installPoint restorePoint : FailurePoint) : Work :=
  let key := if present then "x" else "z"
  let cleanup := if present then Request.store key (.bytes "a") else .delete key
  run 48 provider (begin { standardState with failures := [
    fault (.store key (.bytes "b")) installPoint "install",
    fault cleanup restorePoint "restore"] } (localize key (.bytes "b") body))

theorem competing_install_and_restore_failures_skip_body
    (present : Bool) (installPoint restorePoint : FailurePoint) :
    let work := competingFailures present installPoint restorePoint
    effects work = (if present then "Ex Fx Sx=b Sx=a " else "Ez Sz=b Dz ") ∧
      result work = some (.thrown "restore") := by
  cases present <;> cases installPoint <;> cases restorePoint <;> decide

theorem competing_failures_preserve_completed_mutations
    (present : Bool) (installPoint restorePoint : FailurePoint) :
    let original := if present then some (.bytes "a") else none
    let work := competingFailures present installPoint restorePoint
    work.state.entries (if present then "x" else "z") =
      if restorePoint = .after then original
      else if installPoint = .after then some (.bytes "b") else original := by
  cases present <;> cases installPoint <;> cases restorePoint <;> decide

def failurePointText : FailurePoint → String
  | .before => "before"
  | .after => "after"

def competingFailureObservations : String := String.join <|
  [true, false].flatMap fun present =>
    [FailurePoint.before, .after].flatMap fun installPoint =>
      [FailurePoint.before, .after].map fun restorePoint =>
        let key := if present then "x" else "z"
        preparationLine s!"{key}-{failurePointText installPoint}-{failurePointText restorePoint}"
          key (competingFailures present installPoint restorePoint)

end PerlLocal.TiedHash
