import PerlLocal.MultiTargetSingletonProgramBoundary
import PerlLocal.MultiTargetSingletonPop

/-! Connect the actual public initial execution to the reference default tape.
No intermediate endpoint-validity hypotheses or additional outer roots. -/
namespace PerlLocal.MultiTargetSingletonProgramCorrespondence
open MultiTargetFinalization MultiTargetSingleton MultiTargetSingletonProgram MultiTargetSingletonProgramBoundary

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def startingCap (input : Input) := entryCapsule .first .guest (localized input)
def runningCap (input : Input) :=
  { startingCap input with mode := .running,control := { (startingCap input).control with awaitingStart := false } }
def observedCap (input : Input) :=
  { runningCap input with control := { (runningCap input).control with weakArgument := some 7,next := 1 } }
def finishingCap (input : Input) :=
  { observedCap input with control := { (observedCap input).control with arguments := [],next := 2 } }

def nativeObserved (input : Input) : MixedLifetimeCallbackCursor.Cursor 2 := {
  runtime := runtime config 0 (observed input),code := [.observe,.clear,.finish],next := 1,ticket := 0,task := 0 }
def nativeCleared (input : Input) : MixedLifetimeCallbackCursor.Cursor 2 := {
  runtime := runtime config 0 (cleared input),code := [.observe,.clear,.finish],next := 2,ticket := 0,task := 0 }
def nativeFinished (input : Input) :=
  MultiTargetSingletonFinish.terminalCursor config 0 (finishingCap input) (finished input)

theorem actual_capsules_come_from_the_public_entry_and_ticks (input : Input) :
    ((entered input).tasks 0).callback = some (startingCap input) ∧
    ((started input).tasks 0).callback = some (runningCap input) ∧
    ((observed input).tasks 0).callback = some (observedCap input) ∧
    ((cleared input).tasks 0).callback = some (finishingCap input) ∧
    cursor config 0 (observed input) = some (nativeObserved input) ∧
    cursor config 0 (cleared input) = some (nativeCleared input) := by
  cases input <;> unfold finishingCap observedCap runningCap startingCap nativeObserved nativeCleared
    cleared observed started entered localized ownerSelected peerPopped peerSelected
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem public_registration_is_actual_reference_registration (input : Input) :
    MixedLifetimeCallbackCursor.start (runtime config 0 (entered input)) [.observe,.clear,.finish] =
      some (nativeStarted input) := by
  have stored := (actual_capsules_come_from_the_public_entry_and_ticks input).1
  have source := (every_instruction_is_an_actual_public_success input).2.2.2.2.2.1
  have bridge := callback_registration_commutes config 0 (entered input) (startingCap input) stored
    (by rfl) (by rfl) (by cases input <;> unfold startingCap entered localized ownerSelected peerPopped peerSelected <;> rfl)
    (by rfl) (by cases input <;> unfold entered localized ownerSelected peerPopped peerSelected <;> rfl)
    (by rfl) (by rfl) (by rfl)
  rw [source,Option.bind_some,actual_started_cursor_is_the_projection] at bridge
  exact bridge.symm

theorem public_observe_is_actual_reference_observe (input : Input) :
    MixedLifetimeCallbackCursor.tick (MultiTargetSingleton.config config) (nativeStarted input) =
      some (nativeObserved input) := by
  have stored := (actual_capsules_come_from_the_public_entry_and_ticks input).2.1
  have source := (every_instruction_is_an_actual_public_success input).2.2.2.2.2.2.1
  have bridge := callback_observe_commutes_including_missing_argument_failure config 0 (started input) (runningCap input) stored
    (by rfl) (by rfl) (by cases input <;> unfold runningCap startingCap started entered localized ownerSelected peerPopped peerSelected <;> rfl)
    (by rfl) (by cases input <;> unfold started entered localized ownerSelected peerPopped peerSelected <;> rfl)
    (by rfl) (by rfl) (by rfl)
  rw [source,Option.bind_some,(actual_capsules_come_from_the_public_entry_and_ticks input).2.2.2.2.1,
    actual_started_cursor_is_the_projection,Option.bind_some] at bridge
  exact bridge.symm

theorem public_clear_is_actual_reference_clear (input : Input) :
    MixedLifetimeCallbackCursor.tick (MultiTargetSingleton.config config) (nativeObserved input) =
      some (nativeCleared input) := by
  have stored := (actual_capsules_come_from_the_public_entry_and_ticks input).2.2.1
  have source := (every_instruction_is_an_actual_public_success input).2.2.2.2.2.2.2.1
  have two := (actual_entry_supplies_invocation_identity_and_holder_progression input).2.2.2.2.2.1
  have bridge := MultiTargetSingletonClear.default_clear_opcode_commutes config 0 (observed input) (observedCap input) 7 stored
    (by rfl) (by rfl) (by cases input <;> unfold observedCap runningCap startingCap observed started entered localized ownerSelected peerPopped peerSelected <;> rfl)
    (by rfl) (by cases input <;> unfold observed started entered localized ownerSelected peerPopped peerSelected <;> rfl)
    (by rfl) (by rfl) (by cases input <;> unfold observedCap runningCap startingCap localized ownerSelected peerPopped peerSelected <;> rfl) two
  rw [source,Option.bind_some,(actual_capsules_come_from_the_public_entry_and_ticks input).2.2.2.2.2,
    (actual_capsules_come_from_the_public_entry_and_ticks input).2.2.2.2.1,Option.bind_some] at bridge
  exact bridge.symm

theorem public_finish_is_actual_reference_finish (input : Input) :
    MixedLifetimeCallbackCursor.tick (MultiTargetSingleton.config config) (nativeCleared input) =
      some (nativeFinished input) := by
  have stored := (actual_capsules_come_from_the_public_entry_and_ticks input).2.2.2.1
  have source := (every_instruction_is_an_actual_public_success input).2.2.2.2.2.2.2.2.1
  have one := (actual_entry_supplies_invocation_identity_and_holder_progression input).2.2.2.2.2.2.1
  have bridge := MultiTargetSingletonFinish.default_finish_opcode_commutes_and_records_actual_return config 0 (cleared input) (finishingCap input) stored
    (by rfl) (by rfl) (by cases input <;> unfold finishingCap observedCap runningCap startingCap cleared observed started entered localized ownerSelected peerPopped peerSelected <;> rfl)
    (by rfl) (by cases input <;> unfold cleared observed started entered localized ownerSelected peerPopped peerSelected <;> rfl)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (by cases input <;> unfold cleared observed started entered localized ownerSelected peerPopped peerSelected <;> rfl)
    (by
      intro cell invocation
      have actual : (finishingCap input).control.invocation = some 7 := by
        cases input <;> unfold finishingCap observedCap runningCap startingCap localized ownerSelected peerPopped peerSelected <;> rfl
      rw [actual] at invocation
      cases invocation
      exact one)
    (by cases input <;> unfold cleared observed started entered localized ownerSelected peerPopped peerSelected <;> decide)
    (by
      intro ticket active
      cases input <;> unfold cleared observed started entered localized ownerSelected peerPopped peerSelected at active
      all_goals cases active; rfl)
  rw [source,Option.map_some,(actual_capsules_come_from_the_public_entry_and_ticks input).2.2.2.2.2,
    Option.bind_some] at bridge
  obtain ⟨result,executed,same⟩ := Option.map_eq_some_iff.mp bridge.symm
  have terminal := congrArg Prod.fst same
  change result = nativeFinished input at terminal
  subst result
  exact executed

/-- The public initial execution instantiates the generic default-tape totality
and preservation theorem. Its terminal cursor is the actual new finish, not a
separately chosen endpoint certificate. Outer roots are projected once. -/
theorem actual_public_execution_instantiates_generic_three_tick_totality (input : Input) :
    MixedLifetimeCallbackCursor.FramedWellFormed (MultiTargetSingleton.config config) [] (nativeFinished input) := by
  have admitted := public_initial_execution_supplies_the_full_callback_boundary input
  have waiting : (nativeStarted input).runtime.waiting = none := by
    cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals rfl
  have fresh : FramedDefaultCallback.FreshEntry (nativeStarted input) := by
    refine ⟨rfl,rfl,rfl,?_⟩
    cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals change [7] ≠ []; decide
  obtain ⟨first,second,last,firstStep,secondStep,lastStep,full,_firstDone,_secondDone,_lastDone,_code,_waiting⟩ :=
    FramedDefaultCallback.fresh_default_native_callback_returns_in_three_actual_ticks
      (MultiTargetSingleton.config config) [] (nativeStarted input) admitted rfl waiting fresh
  have sameFirst : first = nativeObserved input :=
    Option.some.inj (firstStep.symm.trans (public_observe_is_actual_reference_observe input))
  subst first
  have sameSecond : second = nativeCleared input :=
    Option.some.inj (secondStep.symm.trans (public_clear_is_actual_reference_clear input))
  subst second
  have sameLast : last = nativeFinished input :=
    Option.some.inj (lastStep.symm.trans (public_finish_is_actual_reference_finish input))
  subst last
  exact full

/-- The public pop moves the actual final positional holder into its prepared
queue, then dequeues it for dropCell. This is that transient release-debt input;
it is not independently admitted as a balanced guest boundary. -/
def releaseInput (input : Input) : State :=
  MultiTargetSingletonPop.debtInput 0 [some 6,some 1] (localized input)

theorem public_last_pop_decomposes_at_the_actual_release_debt (input : Input) :
    MultiTargetGuest.pop config 0 (localized input) = dropCell config .guest 2 (releaseInput input) ∧
    OwnershipCounters.occurrences 2 (roots (releaseInput input)) = 0 ∧
    OwnershipCounters.get config.keys (releaseInput input).holders 2 = 1 ∧
    CellOwners.lookup (releaseInput input).cells 2 = some (.strong (config.handles .first)) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact MultiTargetSingletonPop.actual_public_pop_decomposes_at_its_release_input config 0 (localized input) [some 6,some 1] 2
      (by cases input <;> unfold localized ownerSelected peerPopped peerSelected <;> rfl)
      (by cases input <;> unfold localized ownerSelected peerPopped peerSelected <;> rfl)
  all_goals cases input <;> unfold releaseInput MultiTargetSingletonPop.debtInput localized ownerSelected peerPopped peerSelected
  all_goals rfl

theorem actual_public_last_pop_enters_through_the_reference_dispatcher (input : Input) :
    MixedLifetimeFinalization.dropCell (MultiTargetSingleton.config config) 2 (runtime config 0 (releaseInput input)) =
      some (runtime config 0 (entered input)) := by
  have actualPop := (every_instruction_is_an_actual_public_success input).2.2.2.2.1
  have staged := public_last_pop_decomposes_at_the_actual_release_debt input
  rw [staged.1] at actualPop
  have aligned : (releaseInput input).selected = 0 := by
    cases input <;> unfold releaseInput MultiTargetSingletonPop.debtInput localized ownerSelected peerPopped peerSelected
    all_goals rfl
  have bridge := MultiTargetSingletonEntry.scalar_drop_commutes_including_failures config 2 (releaseInput input)
    (by
      intro _inactive
      cases input <;> unfold releaseInput MultiTargetSingletonPop.debtInput localized ownerSelected peerPopped peerSelected
      all_goals rfl)
    (by
      intro handle loaded
      rw [staged.2.2.2] at loaded
      cases loaded
      rfl)
  rw [aligned,actualPop,Option.map_some] at bridge
  exact bridge.symm

end PerlLocal.MultiTargetSingletonProgramCorrespondence
