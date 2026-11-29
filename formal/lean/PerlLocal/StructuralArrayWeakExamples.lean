import PerlLocal.StructuralArrayLifetimeExamples
import PerlLocal.StructuralArrayExecutionPreservation

/-! A stored weak observer of the removed scalar is distinct from the weak
referent observer and the finalizer's newly allocated readonly argument. -/
namespace PerlLocal.StructuralArrayWeakExamples
open StructuralArrayLifetime MixedLifetimeFinalizationLaws
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

inductive Removal where
  | pop | shift | splice | clear

def Removal.label : Removal → String
  | .pop => "pop" | .shift => "shift" | .splice => "splice" | .clear => "clear"

def initial (removal : Removal) : State := bootstrap config
  [some (.weak config.child.target),some (.strong config.child.target),some (.text removal.label)]
  [2] [some 1]
def watched (removal : Removal) := (observeScalar 0 (initial removal)).getD (initial removal)
def staged (removal : Removal) := ((match removal with
  | .pop => pop config | .shift => shift config | .splice => splicePrefix config 1 | .clear => clear config)
  (watched removal)).getD (initial removal)
def enteredExecution (removal : Removal) := (StructuralArrayLifetime.step config (.ready (staged removal))).getD (.ready (initial removal))
def entered (removal : Removal) : State :=
  match enteredExecution removal with
  | .ready state => state
  | .callback context cursor => { context,runtime := cursor.runtime }
def finished (removal : Removal) := (finish config (staged removal)).getD (initial removal)

def objectWeakAlive (state : State) : Bool :=
  match WeakSlots.observe state.runtime.memory.registry ((MixedLifetime.readParent state.runtime.memory 0).getD .undef) with
  | .undef => false | _ => true

theorem actual_removals_watch_the_selected_scalar_and_enter_real_child_callbacks (removal : Removal) :
    observeScalar 0 (initial removal) = some (watched removal) ∧
    (watched removal).context.scalarObserver = some 1 ∧
    (watched removal).runtime = (initial removal).runtime ∧
    (watched removal).context.roots = (initial removal).context.roots ∧
    weakScalarAlive (watched removal) = true ∧
    StructuralArrayLifetime.step config (.ready (staged removal)) = some (enteredExecution removal) ∧
    (match enteredExecution removal with | .callback _ _ => true | .ready _ => false) = true ∧
    (entered removal).runtime.active.isSome = true ∧
    (entered removal).runtime.invocation = some 3 ∧
    (entered removal).context.scalarObserver = some 1 := by
  cases removal <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem removed_scalar_expires_before_live_referent_finalization_then_both_are_gone (removal : Removal) :
    weakScalarAlive (entered removal) = false ∧ objectWeakAlive (entered removal) = true ∧
    finish config (staged removal) = some (finished removal) ∧
    weakScalarAlive (finished removal) = false ∧ objectWeakAlive (finished removal) = false := by
  cases removal <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

inductive Phase where
  | watched | queued | entered | finished

def atPhase (removal : Removal) : Phase → State
  | .watched => watched removal | .queued => staged removal
  | .entered => entered removal | .finished => finished removal

theorem scalar_observation_and_finalization_keep_exact_ownership (removal : Removal) (phase : Phase) :
    FramedOwnership config.child (atPhase removal phase).context.roots (atPhase removal phase).runtime := by
  have certificate : (atPhase removal phase).runtime.memory.holders = OwnershipCounters.fromKeys config.child.keys
      ((atPhase removal phase).context.roots ++ MixedLifetimeFinalization.roots (atPhase removal phase).runtime) := by
    cases removal <;> cases phase <;> rfl
  have counts : ∀ cell, OwnershipCounters.get config.child.keys (atPhase removal phase).runtime.memory.holders cell =
      OwnershipCounters.occurrences cell ((atPhase removal phase).context.roots ++ MixedLifetimeFinalization.roots (atPhase removal phase).runtime) := by
    intro cell
    rw [certificate,OwnershipCounters.initialized_table_is_exact]
  refine ⟨counts,?_,?_,?_,?_⟩
  · intro cell
    rw [counts]
    cases removal <;> cases phase <;> (rcases cell with _ | (_ | (_ | (_ | cell))) <;> rfl)
  · cases removal <;> cases phase <;> rfl
  · cases removal <;> cases phase <;> rfl
  · cases removal <;> cases phase <;> rfl

theorem all_four_actual_child_entries_derive_ownership_from_queued_state (removal : Removal) :
    StructuralArrayLifetimeLaws.Accounted config (enteredExecution removal) := by
  apply StructuralArrayLifetimeLaws.actual_ready_cleanup_step_preserves_shared_heap_ownership
    config (staged removal) (enteredExecution removal)
    (scalar_observation_and_finalization_keep_exact_ownership removal .queued)
  all_goals cases removal <;> rfl

theorem watched_scalar_bounds_admit_expired_observers (removal : Removal) (phase : Phase) :
    StructuralArrayLifetimeLaws.AdmittedLayout config (atPhase removal phase) := by
  cases removal <;> cases phase <;> exact ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem all_four_queued_removals_are_admitted_ready_inputs (removal : Removal) :
    StructuralArrayExecutionInvariant.Ready config (staged removal) := by
  refine ⟨scalar_observation_and_finalization_keep_exact_ownership removal .queued,?_,?_,?_,?_,?_,?_,?_,
    watched_scalar_bounds_admit_expired_observers removal .queued⟩
  · cases removal <;> exact ⟨by decide,by decide,by decide,by decide⟩
  · refine ⟨?_,?_,?_⟩
    · intro who
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who
      cases removal <;> rfl
    · intro who frame member
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who
      cases removal <;> cases member
    · intro who
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who
      cases removal <;> rfl
  · cases removal <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · cases removal <;> rfl
  · cases removal <;> rfl
  · intro identity impossible
    cases removal <;> cases impossible
  · cases removal <;> exact ⟨List.Pairwise.nil,True.intro⟩

theorem all_four_actual_entries_establish_the_full_running_invariant (removal : Removal) :
    StructuralArrayExecutionInvariant.Valid config (enteredExecution removal) :=
  StructuralArrayDequeuePhase.actual_ready_cleanup_step_preserves_the_full_execution_invariant
    config (staged removal) (enteredExecution removal) (all_four_queued_removals_are_admitted_ready_inputs removal)
    (actual_removals_watch_the_selected_scalar_and_enter_real_child_callbacks removal).2.2.2.2.2.1

theorem all_four_complete_removals_return_to_the_full_ready_invariant (removal : Removal) :
    StructuralArrayExecutionInvariant.Ready config (finished removal) := by
  have trace : drive config 12 (.ready (staged removal)) = some (.ready (finished removal)) := by
    cases removal <;> rfl
  exact StructuralArrayExecutionPreservation.every_successful_default_cleanup_prefix_preserves_the_full_execution_invariant
    config 12 (.ready (staged removal)) (.ready (finished removal))
    (all_four_queued_removals_are_admitted_ready_inputs removal) rfl trace

private def bit (value : Bool) : String := if value then "1" else "0"
private def event (state : State) : String := String.join (state.runtime.memory.events.map fun event =>
  match event with | .destroy _ (.text text) => "D(" ++ text ++ ")=" | _ => "unsupported")
def observations (removal : Removal) : String :=
  event (entered removal) ++ bit (weakScalarAlive (entered removal)) ++ "/" ++ bit (objectWeakAlive (entered removal)) ++
  " after=" ++ bit (weakScalarAlive (finished removal)) ++ "/" ++ bit (objectWeakAlive (finished removal)) ++ "\n"
def observations160 : String := String.join ([Removal.pop,.shift,.splice,.clear].map observations)

theorem scalar_and_referent_weak_observations_match_elaborated_probe160 : observations160 =
    "D(pop)=0/1 after=0/0\nD(shift)=0/1 after=0/0\nD(splice)=0/1 after=0/0\nD(clear)=0/1 after=0/0\n" := rfl

end PerlLocal.StructuralArrayWeakExamples
