import PerlLocal.EffectfulUnwind

/-! Reentrant callbacks with real ordinary local entry and explicit call
boundaries. Tied-local declarations and cancellation remain outside this DSL. -/
namespace PerlLocal.Reentrant
open Places AggregateViews MixedPaths
abbrev Outcome (Reply : Type) := Callbacks.Completion Reply String

inductive Program (Request Reply Event : Type) where
  | finish (outcome : Outcome Reply)
  | emit (event : Event) (next : Program Request Reply Event)
  | primitive (request : Request) (next : Outcome Reply → Program Request Reply Event)
  | call (request : Request) (next : Outcome Reply → Program Request Reply Event)
  | localHash (place : Place) (value : Datum) (body : Program Request Reply Event)
  | localArray (object : ObjectId) (selector : ArrayLocal.Selector) (value : Datum)
      (body : Program Request Reply Event)

inductive Frame (Request Reply Event : Type) where
  | restore (frame : UnifiedScopes.Frame)
  | returnTo (next : Outcome Reply → Program Request Reply Event)

inductive Cursor (Request Reply Code Event : Type) where
  | ready (program : Program Request Reply Event)
  | primitive (code : Code) (next : Outcome Reply → Program Request Reply Event)

inductive History (Frame : Type) where
  | empty
  | push (frame : Frame) (prior : History Frame)
  | pop (frame : Frame) (prior : History Frame)

inductive Tracks {α : Type} : History α → List α → Prop where
  | empty : Tracks .empty []
  | push : Tracks prior stack → Tracks (.push frame prior) (frame :: stack)
  | pop : Tracks prior (frame :: stack) → Tracks (.pop frame prior) stack

structure Work (Request Reply Code Event : Type) where
  cursor : Cursor Request Reply Code Event
  stack : List (Frame Request Reply Event) := []
  history : History (Frame Request Reply Event) := .empty
  armed : Nat := 0
  restored : List UnifiedScopes.Frame := []
  blocked : Bool := false

abbrev Driver (Backend Request Reply Code Event : Type) :=
  EffectfulUnwind.Driver Backend Request Reply Code Event

/-- Elaboration has no state effects; primitive ticks receive current context. -/
abbrev Elaborator (Backend Request Reply Event : Type) :=
  Request → EffectfulUnwind.Context Backend → Program Request Reply Event

def start (elaborate : Elaborator Backend Request Reply Event) (request : Request)
    (context : EffectfulUnwind.Context Backend) : Work Request Reply Code Event :=
  { cursor := .ready (elaborate request context) }

def step (encoding : MixedPaths.Encoding) (primitive : Driver Backend Request Reply Code Event)
    (elaborate : Elaborator Backend Request Reply Event) (work : Work Request Reply Code Event)
    (context : EffectfulUnwind.Context Backend) :
    Callbacks.ProviderStep (EffectfulUnwind.Context Backend) (Work Request Reply Code Event) Reply String Event :=
  if work.blocked then { state := context, events := [], result := .more work } else
  match work.cursor with
  | .primitive code next =>
      let result := primitive.tick code context
      { state := result.state, events := result.events, result := .more { work with
          cursor := match result.result with
            | .more code => .primitive code next
            | .returned reply => .ready (next (.returned reply))
            | .raised error => .ready (next (.raised error)) } }
  | .ready program => match program with
    | .emit event next => { state := context, events := [event], result := .more { work with cursor := .ready next } }
    | .primitive request next => { state := context, events := [], result := .more { work with cursor := .primitive (primitive.start request context) next } }
    | .call request next => { state := context, events := [], result := .more { work with cursor := .ready (elaborate request context), stack := .returnTo next :: work.stack, history := .push (.returnTo next) work.history } }
    | .localHash place value body =>
        let entered := UnifiedScopes.enterHash encoding place value { machine := context.machine }
        { state := { context with machine := entered.machine }, events := [], result := .more { work with cursor := .ready body, stack := entered.pending.map Frame.restore ++ work.stack, history := entered.pending.foldl (fun history frame => .push (.restore frame) history) work.history, armed := work.armed + 1 } }
    | .localArray object selector value body =>
        match UnifiedScopes.enterArray encoding object selector value { machine := context.machine } with
        | none => { state := context, events := [], result := .more { work with blocked := true } }
        | some entered => { state := { context with machine := entered.machine }, events := [], result := .more { work with cursor := .ready body, stack := entered.pending.map Frame.restore ++ work.stack, history := entered.pending.foldl (fun history frame => .push (.restore frame) history) work.history, armed := work.armed + 1 } }
    | .finish outcome => match work.stack with
      | .restore frame :: older =>
          match UnifiedScopes.restoreFrame encoding frame context.machine with
          | none => { state := context, events := [], result := .more { work with blocked := true } }
          | some machine => { state := { context with machine }, events := [], result := .more { work with stack := older, history := .pop (.restore frame) work.history, restored := work.restored ++ [frame] } }
      | .returnTo next :: older => { state := context, events := [], result := .more { work with cursor := .ready (next outcome), stack := older, history := .pop (.returnTo next) work.history } }
      | [] => { state := context, events := [], result := match outcome with
          | .returned reply => .returned reply
          | .raised error => .raised error }

def driver (encoding : MixedPaths.Encoding) (primitive : Driver Backend Request Reply Code Event)
    (elaborate : Elaborator Backend Request Reply Event) :
    Driver Backend Request Reply (Work Request Reply Code Event) Event where
  start := start elaborate
  tick := step encoding primitive elaborate

def restoreCount : List (Frame Request Reply Event) → Nat
  | [] => 0
  | .restore _ :: rest => restoreCount rest + 1
  | .returnTo _ :: rest => restoreCount rest

def Balanced (work : Work Request Reply Code Event) : Prop :=
  work.armed = work.restored.length + restoreCount work.stack

theorem initial_callback_is_balanced (elaborate : Elaborator Backend Request Reply Event)
    (request : Request) (context : EffectfulUnwind.Context Backend) :
    Balanced (start (Code := Code) elaborate request context) := by rfl

theorem step_preserves_local_obligations (encoding : MixedPaths.Encoding)
    (primitive : Driver Backend Request Reply Code Event) (elaborate : Elaborator Backend Request Reply Event)
    (work next : Work Request Reply Code Event) (context : EffectfulUnwind.Context Backend)
    (balanced : Balanced work) (progress : (step encoding primitive elaborate work context).result = .more next) :
    Balanced next := by
  cases blocked : work.blocked with
  | true => simp [step, blocked] at progress; subst next; exact balanced
  | false =>
      cases cursor : work.cursor with
      | primitive code continuation =>
          cases result : (primitive.tick code context).result <;>
            simp [step, blocked, cursor, result] at progress <;> subst next <;> exact balanced
      | ready program =>
          cases program with
          | emit event rest => simp [step, blocked, cursor] at progress; subst next; exact balanced
          | primitive request continuation => simp [step, blocked, cursor] at progress; subst next; exact balanced
          | call request continuation =>
              simp [step, blocked, cursor] at progress; subst next
              simpa [Balanced, restoreCount] using balanced
          | localHash place value body =>
              simp [step, blocked, cursor] at progress; subst next
              simpa [Balanced, UnifiedScopes.enterHash, restoreCount, ← Nat.add_assoc] using balanced
          | localArray object selector value body =>
              cases resolved : ArrayLocal.resolveIndex selector (shape encoding context.machine object).length with
              | none => simp [step, blocked, cursor, UnifiedScopes.enterArray, resolved] at progress; subst next; exact balanced
              | some index =>
                  cases previous : ArrayLocal.getAt (shape encoding context.machine object) index with
                  | none => simp [step, blocked, cursor, UnifiedScopes.enterArray, resolved, previous] at progress; subst next; exact balanced
                  | some location =>
                      simp [step, blocked, cursor, UnifiedScopes.enterArray, resolved, previous] at progress; subst next
                      simpa [Balanced, restoreCount, ← Nat.add_assoc] using balanced
          | finish outcome =>
              cases stack : work.stack with
              | nil => cases outcome <;> simp [step, blocked, cursor, stack] at progress
              | cons frame older =>
                  cases frame with
                  | returnTo continuation =>
                      simp [step, blocked, cursor, stack] at progress; subst next
                      simpa [Balanced, stack, restoreCount] using balanced
                  | restore frame =>
                      cases restored : UnifiedScopes.restoreFrame encoding frame context.machine with
                      | none => simp [step, blocked, cursor, stack, restored] at progress; subst next; simpa [Balanced, stack] using balanced
                      | some machine =>
                          simp [step, blocked, cursor, stack, restored] at progress; subst next
                          simpa [Balanced, stack, restoreCount, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using balanced

/-- A callback cannot return or throw with any local/call frame still pending. -/
theorem callback_completion_requires_empty_stack (encoding : MixedPaths.Encoding)
    (primitive : Driver Backend Request Reply Code Event) (elaborate : Elaborator Backend Request Reply Event)
    (work : Work Request Reply Code Event) (context : EffectfulUnwind.Context Backend)
    (terminal : ∀ next, (step encoding primitive elaborate work context).result ≠ .more next) :
    work.stack = [] := by
  cases blocked : work.blocked with
  | true => exact False.elim (terminal _ (by simp [step, blocked]; rfl))
  | false =>
      cases cursor : work.cursor with
      | primitive code continuation => exact False.elim (terminal _ (by simp [step, blocked, cursor]; rfl))
      | ready program =>
          cases program with
          | finish outcome =>
              cases stack : work.stack with
              | nil => rfl
              | cons frame older =>
                  cases frame with
                  | returnTo next => exact False.elim (terminal _ (by simp [step, blocked, cursor, stack]; rfl))
                  | restore frame =>
                      cases restored : UnifiedScopes.restoreFrame encoding frame context.machine <;>
                        exact False.elim (terminal _ (by simp [step, blocked, cursor, stack, restored]; rfl))
          | localArray object selector value body =>
              cases entered : UnifiedScopes.enterArray encoding object selector value { machine := context.machine } <;>
                exact False.elim (terminal _ (by simp [step, blocked, cursor, entered]; rfl))
          | emit event next => exact False.elim (terminal _ (by simp [step, blocked, cursor]; rfl))
          | primitive request next => exact False.elim (terminal _ (by simp [step, blocked, cursor]; rfl))
          | call request next => exact False.elim (terminal _ (by simp [step, blocked, cursor]; rfl))
          | localHash place value body => exact False.elim (terminal _ (by simp [step, blocked, cursor]; rfl))

theorem finishing_local_restores_before_return_boundary (encoding : MixedPaths.Encoding)
    (primitive : Driver Backend Request Reply Code Event) (elaborate : Elaborator Backend Request Reply Event)
    (work : Work Request Reply Code Event) (context : EffectfulUnwind.Context Backend)
    (outcome : Outcome Reply) (frame : UnifiedScopes.Frame) (older : List (Frame Request Reply Event))
    (machine : MixedPaths.Machine) (running : work.blocked = false)
    (ready : work.cursor = .ready (.finish outcome)) (stack : work.stack = .restore frame :: older)
    (restores : UnifiedScopes.restoreFrame encoding frame context.machine = some machine) :
    (step encoding primitive elaborate work context).state = { context with machine } ∧
    (step encoding primitive elaborate work context).result = .more
      { work with stack := older, history := .pop (.restore frame) work.history, restored := work.restored ++ [frame] } := by
  simp [step, running, ready, stack, restores]


/-- Identity-sensitive push/pop history, including call boundaries. Counts
alone would not exclude restoring the wrong frame. History is ghost evidence. -/
theorem step_preserves_actual_stack_history (encoding : MixedPaths.Encoding)
    (primitive : Driver Backend Request Reply Code Event) (elaborate : Elaborator Backend Request Reply Event)
    (work next : Work Request Reply Code Event) (context : EffectfulUnwind.Context Backend)
    (tracked : Tracks work.history work.stack)
    (progress : (step encoding primitive elaborate work context).result = .more next) :
    Tracks next.history next.stack := by
  cases blocked : work.blocked with
  | true => simp [step, blocked] at progress; subst next; exact tracked
  | false =>
      cases cursor : work.cursor with
      | primitive code continuation =>
          cases result : (primitive.tick code context).result <;>
            simp [step, blocked, cursor, result] at progress <;> subst next <;> exact tracked
      | ready program =>
          cases program with
          | emit event rest => simp [step, blocked, cursor] at progress; subst next; exact tracked
          | primitive request continuation => simp [step, blocked, cursor] at progress; subst next; exact tracked
          | call request continuation =>
              simp [step, blocked, cursor] at progress; subst next
              exact .push tracked
          | localHash place value body =>
              simp [step, blocked, cursor] at progress; subst next
              exact .push tracked
          | localArray object selector value body =>
              cases resolved : ArrayLocal.resolveIndex selector (shape encoding context.machine object).length with
              | none => simp [step, blocked, cursor, UnifiedScopes.enterArray, resolved] at progress; subst next; exact tracked
              | some index =>
                  cases previous : ArrayLocal.getAt (shape encoding context.machine object) index with
                  | none => simp [step, blocked, cursor, UnifiedScopes.enterArray, resolved, previous] at progress; subst next; exact tracked
                  | some location =>
                      simp [step, blocked, cursor, UnifiedScopes.enterArray, resolved, previous] at progress; subst next
                      exact .push tracked
          | finish outcome =>
              cases stack : work.stack with
              | nil => cases outcome <;> simp [step, blocked, cursor, stack] at progress
              | cons frame older =>
                  cases frame with
                  | returnTo continuation =>
                      simp [step, blocked, cursor, stack] at progress; subst next
                      exact .pop (stack ▸ tracked)
                  | restore frame =>
                      cases restored : UnifiedScopes.restoreFrame encoding frame context.machine with
                      | none =>
                          simp [step, blocked, cursor, stack, restored] at progress; subst next
                          exact stack ▸ tracked
                      | some machine =>
                          simp [step, blocked, cursor, stack, restored] at progress; subst next
                          exact .pop (stack ▸ tracked)

/-- Finitely many real progress ticks, including changing current contexts.
This does not assume those contexts satisfy memory/root safety. -/
inductive Reaches (encoding : MixedPaths.Encoding) (primitive : Driver Backend Request Reply Code Event)
    (elaborate : Elaborator Backend Request Reply Event) :
    Work Request Reply Code Event → Work Request Reply Code Event → Prop where
  | refl : Reaches encoding primitive elaborate work work
  | tick : Reaches encoding primitive elaborate first work →
      (step encoding primitive elaborate work context).result = .more next →
      Reaches encoding primitive elaborate first next

theorem actual_runs_retain_exact_stack_and_obligation_count (encoding : MixedPaths.Encoding)
    (primitive : Driver Backend Request Reply Code Event) (elaborate : Elaborator Backend Request Reply Event)
    (request : Request) (context : EffectfulUnwind.Context Backend) (work : Work Request Reply Code Event)
    (reached : Reaches encoding primitive elaborate (start elaborate request context) work) :
    Tracks work.history work.stack ∧ Balanced work := by
  induction reached with
  | refl => exact ⟨.empty, initial_callback_is_balanced elaborate request context⟩
  | tick reached progress ih => exact ⟨step_preserves_actual_stack_history _ _ _ _ _ _ ih.1 progress,
      step_preserves_local_obligations _ _ _ _ _ _ ih.2 progress⟩

def ActiveObligations (state : EffectfulUnwind.State Backend Request Reply (Work Request Reply Code Event) Event) : Prop :=
  match state.cursor with
  | .ready _ => True
  | .active _ _ _ work _ => Tracks work.history work.stack ∧ Balanced work

theorem outer_step_preserves_nested_obligations (encoding : MixedPaths.Encoding)
    (primitive : Driver Backend Request Reply Code Event) (elaborate : Elaborator Backend Request Reply Event)
    (state : EffectfulUnwind.State Backend Request Reply (Work Request Reply Code Event) Event)
    (valid : ActiveObligations state) :
    ActiveObligations (EffectfulUnwind.step encoding (driver encoding primitive elaborate) state) := by
  cases blocked : state.blocked with
  | true => simpa [EffectfulUnwind.step, blocked] using valid
  | false =>
      cases cursor : state.cursor with
      | ready pending =>
          cases pending with
          | nil => simp [ActiveObligations, EffectfulUnwind.step, blocked, cursor]
          | cons frame rest =>
              cases frame with
              | ordinary frame =>
                  cases restored : UnifiedScopes.restoreFrame encoding frame state.context.machine <;>
                    simp [ActiveObligations, EffectfulUnwind.step, blocked, cursor, restored]
              | callback occurrence request =>
                  simp only [ActiveObligations, EffectfulUnwind.step, blocked, Bool.false_eq_true, ↓reduceIte, cursor, driver]
                  exact ⟨.empty, initial_callback_is_balanced elaborate request state.context⟩
      | active ticket occurrence request work older =>
          have current : Tracks work.history work.stack ∧ Balanced work := by
            simpa [ActiveObligations, cursor] using valid
          cases result : (step encoding primitive elaborate work state.context).result with
          | more next =>
              simp only [ActiveObligations, EffectfulUnwind.step, blocked, Bool.false_eq_true, ↓reduceIte, cursor, driver, result]
              exact ⟨by simpa [ActiveObligations, EffectfulUnwind.step, driver, blocked, cursor, result] using
                          step_preserves_actual_stack_history encoding primitive elaborate work next state.context current.1 result,
                     by simpa [ActiveObligations, EffectfulUnwind.step, driver, blocked, cursor, result] using
                          step_preserves_local_obligations encoding primitive elaborate work next state.context current.2 result⟩
          | returned reply => simp [ActiveObligations, EffectfulUnwind.step, driver, blocked, cursor, result]
          | raised error => simp [ActiveObligations, EffectfulUnwind.step, driver, blocked, cursor, result]

theorem actual_outer_run_preserves_nested_obligations (encoding : MixedPaths.Encoding)
    (primitive : Driver Backend Request Reply Code Event) (elaborate : Elaborator Backend Request Reply Event)
    (fuel : Nat) (state : EffectfulUnwind.State Backend Request Reply (Work Request Reply Code Event) Event)
    (valid : ActiveObligations state) :
    ActiveObligations (EffectfulUnwind.run fuel encoding (driver encoding primitive elaborate) state) := by
  induction fuel generalizing state with
  | zero => exact valid
  | succ fuel ih => exact ih _ (outer_step_preserves_nested_obligations encoding primitive elaborate state valid)

theorem completing_callback_has_restored_every_armed_local (encoding : MixedPaths.Encoding)
    (primitive : Driver Backend Request Reply Code Event) (elaborate : Elaborator Backend Request Reply Event)
    (work : Work Request Reply Code Event) (context : EffectfulUnwind.Context Backend)
    (balanced : Balanced work)
    (terminal : ∀ next, (step encoding primitive elaborate work context).result ≠ .more next) :
    work.armed = work.restored.length := by
  have empty := callback_completion_requires_empty_stack encoding primitive elaborate work context terminal
  simpa [Balanced, empty, restoreCount] using balanced

end PerlLocal.Reentrant
