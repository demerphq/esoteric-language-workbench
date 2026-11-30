import PerlLocal.MultiTargetSymmetryValidity

/-! Original-state public default executions for either logical target. The
second case reuses the first-target source proof through exact symmetry. -/
namespace PerlLocal.MultiTargetDefaultGuest
open MultiTargetFinalization MultiTargetSymmetry MultiTargetSymmetryEntry MultiTargetSymmetryCallback
open MultiTargetSymmetryFinish MultiTargetSymmetryValidity
set_option autoImplicit false

structure Trace where
  entered : State
  registered : State
  observed : State
  cleared : State
  returned : State

def Trace.at (trace : Trace) : MultiTargetGuestControl.Phase → State
  | .entered => trace.entered
  | .registered => trace.registered
  | .observed => trace.observed
  | .cleared => trace.cleared
  | .returned => trace.returned

def Trace.relabel (trace : Trace) : Trace := {
  entered := swapState trace.entered
  registered := swapState trace.registered
  observed := swapState trace.observed
  cleared := swapState trace.cleared
  returned := swapState trace.returned }

structure Executes (cfg : Config) (who : Fin 2) (before : State) (trace : Trace) : Prop where
  pop : MultiTargetGuest.pop cfg who before = some trace.entered
  registration : MultiTargetCallback.start cfg who trace.entered = some trace.registered
  observation : MultiTargetCallback.tick cfg who trace.registered = some trace.observed
  clearing : MultiTargetCallback.tick cfg who trace.observed = some trace.cleared
  finish : MultiTargetCallback.tick cfg who trace.cleared = some trace.returned
  boundaries : ∀ phase, MultiTargetInvariant.Valid cfg (trace.at phase)

/-- The real PC-1 running capsule can issue a peer request. Peer availability
is deliberately separate: another answered callback may still be parked. -/
def ObservedContinuation (cfg : Config) (target : Target) (who : Fin 2) (before current : State) : Prop :=
  ∃ cap, (current.tasks who).callback = some cap ∧ cap.target = target ∧ cap.mode = .running ∧
    cap.control.next = 1 ∧ cap.control.ticket = before.nextTicket ∧
    cap.control.invocation = some before.cells.length ∧ cap.control.arguments = [before.cells.length] ∧
    cap.control.awaitingStart = false ∧ cap.control.paused = false ∧ current.selected = who ∧
    MultiTargetCallback.associated cfg current who cap = true

theorem relabeling_keeps_the_actual_observed_request_continuation
    (cfg : Config) (target : Target) (who : Fin 2) (before current : State)
    (ready : ObservedContinuation cfg target who before current) :
    ObservedContinuation (swapConfig cfg) (swapTarget target) who (swapState before) (swapState current) := by
  obtain ⟨cap,stored,actualTarget,mode,position,ticket,invocation,arguments,registered,unpaused,selected,associated⟩ := ready
  refine ⟨swapCapsule cap,?_,congrArg swapTarget actualTarget,?_,position,ticket,invocation,arguments,registered,unpaused,selected,?_⟩
  · change (current.tasks who).callback.map swapCapsule = some (swapCapsule cap)
    rw [stored]; rfl
  · change swapMode cap.mode = .running
    rw [mode]; rfl
  · exact (current_capsule_association_is_invariant_under_target_swap cfg current who cap).trans associated

theorem relabeling_a_complete_public_trace_preserves_actual_execution_and_validity
    (cfg : Config) (who : Fin 2) (before : State) (trace : Trace)
    (executed : Executes cfg who before trace) :
    Executes (swapConfig cfg) who (swapState before) trace.relabel := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [actual_public_guest_pop_commutes_including_failure,executed.pop,Option.map_some]; rfl
  · simp only [Trace.relabel]
    rw [actual_callback_registration_commutes_including_failure,executed.registration,Option.map_some]
  · simp only [Trace.relabel]
    rw [whole_actual_callback_tick_commutes_including_failure,executed.observation,Option.map_some]
  · simp only [Trace.relabel]
    rw [whole_actual_callback_tick_commutes_including_failure,executed.clearing,Option.map_some]
  · simp only [Trace.relabel]
    rw [whole_actual_callback_tick_commutes_including_failure,executed.finish,Option.map_some]
  · intro phase
    have valid := complete_validity_is_preserved_by_logical_target_swap cfg (trace.at phase) (executed.boundaries phase)
    cases phase <;> exact valid

theorem first_target_public_default_trace_is_total_from_valid_source
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (children : List Nat)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (lastOwner : CellOwners.cellCount (cfg.handles .first) before.cells = 1)
    (inactive : (before.rows .first).active = none)
    (canonical : (before.rows .first).canonical = some children) :
    ∃ trace, Executes cfg who before trace ∧ ObservedContinuation cfg .first who before trace.observed := by
  obtain ⟨entered,drained,execution⟩ := MultiTargetGuestValidity.valid_public_default_guest_execution_preserves_all_boundaries
    cfg who before remaining outgoing children valid available removed loaded lastHolder lastOwner inactive canonical
  let source := MultiTargetSingletonEntryOwnership.releasePrefix cfg who remaining outgoing before
  let trace : Trace := {
    entered
    registered := MultiTargetSingletonInitialBody.registered source entered
    observed := MultiTargetSingletonInitialBody.observed source entered
    cleared := MultiTargetSingletonInitialBody.cleared cfg source entered
    returned := MultiTargetSingletonRetirement.retireAndReturn source drained }
  refine ⟨trace,⟨execution.entry.actual,execution.registration,execution.observation,execution.clearing,execution.finish,?_⟩,?_⟩
  · intro phase
    have valid := execution.boundaries phase
    cases phase <;> exact valid
  · have accepted := available
    simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
    have selected := of_decide_eq_true accepted.1.1.1.1.1
    have sourceSelected : source.selected = who := selected
    let cap := MultiTargetSingletonInitialBody.observedCap source
    have stored : (trace.observed.tasks who).callback = some cap := by
      simp only [trace,MultiTargetSingletonInitialBody.observed,MultiTargetCallback.setCapsule,setTask,sourceSelected,↓reduceIte]
      rfl
    have contract := MultiTargetGuestGuards.valid_source_supplies_each_actual_capsule_contract cfg trace.observed who cap
      (execution.boundaries .observed) stored
    have associated := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp contract).1).1).1
    refine ⟨cap,stored,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,?_,associated⟩
    · exact congrArg some (List.length_set)
    · exact congrArg (fun cell => [cell]) (List.length_set)
    · exact execution.entry.footprint.selected.trans sourceSelected

theorem either_target_public_default_trace_is_total_from_valid_source
    (cfg : Config) (target : Target) (who : Fin 2) (before : State)
    (remaining : List (Option Nat)) (outgoing : Nat) (children : List Nat)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles target)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (lastOwner : CellOwners.cellCount (cfg.handles target) before.cells = 1)
    (inactive : (before.rows target).active = none)
    (canonical : (before.rows target).canonical = some children) :
    ∃ trace, Executes cfg who before trace ∧ ObservedContinuation cfg target who before trace.observed := by
  cases target with
  | first => exact first_target_public_default_trace_is_total_from_valid_source cfg who before remaining outgoing children valid available removed loaded lastHolder lastOwner inactive canonical
  | second =>
    have relabeledValid := complete_validity_is_preserved_by_logical_target_swap cfg before valid
    have relabeledAvailable : MultiTargetGuest.available (swapConfig cfg) who (swapState before) = true :=
      (actual_guest_availability_is_invariant_under_target_swap cfg who before).trans available
    have relabeledHolder : OwnershipCounters.occurrences outgoing (roots (swapState before)) = 1 :=
      (swapping_rows_keeps_every_global_root_multiplicity before outgoing).trans lastHolder
    obtain ⟨renamedTrace,renamedExecution,renamedContinuation⟩ := first_target_public_default_trace_is_total_from_valid_source
      (swapConfig cfg) who (swapState before) remaining outgoing children relabeledValid relabeledAvailable removed loaded relabeledHolder lastOwner inactive canonical
    have restored := relabeling_a_complete_public_trace_preserves_actual_execution_and_validity (swapConfig cfg) who (swapState before) renamedTrace renamedExecution
    have continuation := relabeling_keeps_the_actual_observed_request_continuation (swapConfig cfg) .first who (swapState before) renamedTrace.observed renamedContinuation
    refine ⟨renamedTrace.relabel,?_,?_⟩
    · simpa only [swapping_logical_config_twice_is_identity,swapping_the_entire_state_twice_is_identity] using restored
    · simpa only [swapping_logical_config_twice_is_identity,swapping_the_entire_state_twice_is_identity,swapTarget,Trace.relabel] using continuation

end PerlLocal.MultiTargetDefaultGuest
