import PerlLocal.ScalarFinalizationEntry
import PerlLocal.ScalarFinalizationDispatch
import PerlLocal.FramedFinalizationReturn
import PerlLocal.FramedFinalizationBody
import PerlLocal.FramedFinalizationHandoff
import PerlLocal.ScalarFinalizationExit
import PerlLocal.MixedLifetimeWrites
import PerlLocal.MixedLifetimeExamples

namespace PerlLocal.ScalarFinalizationEntryExamples
open MixedLifetime ScalarFinalizationEntry
open MixedLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def initial : State 1 := bootstrap config [some (.text "original"),some (.strong config.target),
  some (.text "a"),some (.text "b"),some (.text "child")]
  [2,3,4] (fun _ => { binding := 0,captured := [1] }) 0
def entered : State 1 := (enterHash config (.strong config.target) initial).getD initial
def beforePop : State 1 := (MixedLifetime.writeCaptured config 0 .undef entered).getD initial
def parentEntry : ScalarFinalizationEntry.Phase 1 := opened beforePop 0 []
def blessed (cell : Nat) : Bool := cell == 5

theorem initial_scalar_and_array_ownership_is_valid : Valid config initial := by
  have counts := MixedLifetimeLaws.canonical_inventory_certificate config initial (by rfl)
  refine ⟨counts,?_,rfl,rfl,rfl,?_,?_,?_,rfl,rfl,rfl⟩
  · intro cell
    rw [counts]
    rcases cell with _ | (_ | (_ | (_ | (_ | cell)))) <;> rfl
  · intro who
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; rfl
  · intro who
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; rfl
  · intro who frame member
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; cases member

theorem actual_source_clear_leaves_only_the_local_scalar_payload_owner : Valid config beforePop := by
  have entry := MixedLifetimePreservation.hash_entry_preserves_full_ownership config initial entered
    (.strong config.target) initial_scalar_and_array_ownership_is_valid (by rfl)
  exact MixedLifetimeWrites.captured_write_preserves_full_ownership config entered beforePop 0 .undef entry (by rfl)

theorem actual_local_pop_enters_parent_with_restored_binding_and_live_child :
    popHash config blessed beforePop = some parentEntry ∧
    readParent parentEntry.memory 0 = some (.text "original") ∧
    parentEntry.lease = some 5 ∧
    CellOwners.lookup parentEntry.memory.cells 5 = some (.strong config.target) ∧
    OwnershipCounters.get config.keys parentEntry.memory.holders 5 = 1 ∧
    MixedLifetime.owners config parentEntry.memory = 1 ∧
    parentEntry.memory.registry config.target = true ∧ parentEntry.memory.events = [] := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact actual_hash_pop_publishes_the_restored_binding_before_scalar_entry config blessed beforePop 0 []
    (by rfl) (by rfl) (by rfl) (.strong config.target) (by rfl)

theorem parent_target_lease_is_an_actual_counted_holder_without_copying_its_child :
    ScalarFinalizationEntry.Ownership config parentEntry :=
  moving_the_last_binding_holder_into_the_target_lease_preserves_ownership config beforePop 0 []
    actual_source_clear_leaves_only_the_local_scalar_payload_owner (by rfl)

def parent : ScalarFinalizationFrames.Parent 1 := { identity := 0,target := 5,task := 0,next := 0 }
def runtime : MixedLifetimeFinalization.Runtime 1 := { memory := parentEntry.memory }
def childEntered := (ScalarFinalizationDispatch.clearChild config parent runtime).getD runtime

theorem actual_parent_store_publishes_undef_before_entering_the_child :
    ScalarFinalizationDispatch.clearChild config parent runtime = some childEntered ∧
    CellOwners.lookup childEntered.memory.cells 5 = some .undef ∧
    OwnershipCounters.get config.keys childEntered.memory.holders 5 = 1 ∧
    childEntered.active.isSome = true ∧
    childEntered.invocation = some 6 ∧ childEntered.arguments = [6] ∧
    childEntered.memory.events = [.destroy config.target (.text "child")] ∧
    readParent childEntered.memory 0 = some (.text "original") := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_child_entry_counts_both_parent_lease_and_new_argument_holders :
    MixedLifetimeFinalizationLaws.FramedOwnership config (ScalarFinalizationFrames.ancestorRoots [parent]) childEntered := by
  have before := ScalarFinalizationFrames.scalar_entry_installs_its_parent_lease_without_resetting_runtime config parentEntry parent runtime
    parent_target_lease_is_an_actual_counted_holder_without_copying_its_child (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  exact ScalarFinalizationDispatch.actual_child_entry_restores_ancestor_relative_ownership config parent [] runtime childEntered
    before (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

def childCode : List MixedLifetimeCallbackCursor.Instruction := [.observe,.clear,.finish]
def childStart := (ScalarFinalizationDispatch.startChild config parent [] runtime childCode).getD {
  parents := [],child := { runtime,code := [],ticket := 0,task := 0 } }

theorem actual_child_start_consumes_registration_and_saves_the_parent_instruction :
    ScalarFinalizationDispatch.startChild config parent [] runtime childCode = some childStart ∧
    childStart.parents = [{ parent with next := 1 }] ∧
    childStart.child.next = 0 ∧ childStart.child.runtime.awaitingStart = false ∧
    childStart.child.runtime.active.isSome = true ∧
    CellOwners.lookup childStart.child.runtime.memory.cells 5 = some .undef := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def sharedParentEntry : ScalarFinalizationEntry.Phase 1 := opened entered 0 []
def sharedRuntime : MixedLifetimeFinalization.Runtime 1 := { memory := sharedParentEntry.memory }
def sharedAfterStore := (ScalarFinalizationDispatch.clearChild config parent sharedRuntime).getD sharedRuntime

theorem surviving_child_owner_continues_the_parent_with_its_actual_store :
    ScalarFinalizationDispatch.stepParentStore config parent [] sharedRuntime childCode =
      some (.parent { parent with next := 1 } [] sharedAfterStore) ∧
    CellOwners.lookup sharedAfterStore.memory.cells 5 = some .undef ∧
    sharedAfterStore.active = none ∧ sharedAfterStore.memory.registry config.target = true ∧
    OwnershipCounters.get TargetLifetime.encoding sharedAfterStore.memory.objects () = 1 ∧
    sharedAfterStore.memory.events = [] := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  exact ScalarFinalizationDispatch.a_store_without_dispatch_keeps_the_updated_runtime_and_advances_parent config parent []
    sharedRuntime sharedAfterStore childCode (by rfl) (by rfl)

def childEnd : ScalarFinalizationFrames.Nested 1 := { childStart with child :=
  (MixedLifetimeCallbackCursor.run config [.tick,.pause,.resume,.tick,.tick] childStart.child).getD childStart.child }
def parentResumed : ScalarFinalizationDispatch.StoreResult 1 :=
  (ScalarFinalizationDispatch.resumeParent (.child childEnd)).getD (.child childEnd)
def finishedRuntime : MixedLifetimeFinalization.Runtime 1 :=
  (MixedLifetimeFinalization.dropCell config 5 childEnd.child.runtime).getD runtime

theorem actual_child_return_resumes_parent_once_and_parent_return_releases_its_lease :
    MixedLifetimeCallbackCursor.run config [.tick,.pause,.resume,.tick,.tick] childStart.child = some childEnd.child ∧
    childEnd.child.done = true ∧
    CellOwners.lookup childEnd.child.runtime.memory.cells 5 = some .undef ∧
    childEnd.child.runtime.memory.registry config.target = false ∧
    ScalarFinalizationDispatch.resumeParent (.child childEnd) = some parentResumed ∧
    parentResumed = .parent { parent with next := 1 } [] childEnd.child.runtime ∧
    ScalarFinalizationDispatch.resumeParent parentResumed = none ∧
    ScalarFinalizationDispatch.finishParent config parentResumed = some (.done finishedRuntime) ∧
    CellOwners.lookup finishedRuntime.memory.cells 5 = none ∧
    readParent finishedRuntime.memory 0 = some (.text "original") := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem completed_child_keeps_exact_framed_ownership_for_the_parent :
    MixedLifetimeFinalizationLaws.FramedOwnership config
      (ScalarFinalizationFrames.ancestorRoots childEnd.parents) childEnd.child.runtime := by
  have certificate : childEnd.child.runtime.memory.holders = OwnershipCounters.fromKeys config.keys
      (ScalarFinalizationFrames.ancestorRoots childEnd.parents ++ MixedLifetimeFinalization.roots childEnd.child.runtime) := by rfl
  have counts : ∀ cell, OwnershipCounters.get config.keys childEnd.child.runtime.memory.holders cell =
      OwnershipCounters.occurrences cell
        (ScalarFinalizationFrames.ancestorRoots childEnd.parents ++ MixedLifetimeFinalization.roots childEnd.child.runtime) := by
    intro cell
    rw [certificate,OwnershipCounters.initialized_table_is_exact]
  refine ⟨counts,?_,rfl,rfl,rfl⟩
  intro cell
  rw [counts]
  rcases cell with _ | (_ | (_ | (_ | (_ | (_ | (_ | cell)))))) <;> rfl

theorem actual_nested_program_executes_from_parent_store_through_both_returns :
    ScalarFinalizationDispatch.run config childCode 6 (.parent parent [] runtime) = some (.done finishedRuntime) := by rfl

/-- These nonowning observers come from the actual outgoing lvalue and its
loaded ARRAY reference. Neither observer contributes a cell or object owner. -/
def scalarObserver : Nat := (beforePop.tasks beforePop.selected).binding
def childObserver : Option WeakSlots.Handle := do
  let .strong target ← readParent beforePop beforePop.selected | none
  some target

private def scalarAlive (runtime : MixedLifetimeFinalization.Runtime 1) : Bool :=
  (CellOwners.lookup runtime.memory.cells scalarObserver).isSome
private def childAlive (runtime : MixedLifetimeFinalization.Runtime 1) : Bool :=
  match childObserver with | none => false | some target => runtime.memory.registry target
private def bit (value : Bool) : String := if value then "1" else "0"
private def bindingText (memory : State 1) : String :=
  match readParent memory 0 with | some (.text text) => text | _ => "unsupported"
private def childClass : String :=
  match CellOwners.lookup parentEntry.memory.cells scalarObserver with
  | some (.strong target) => if target = config.target then "LocalScalarChild" else "unsupported"
  | _ => "unsupported"

/-- Source-elaborated observations of the actual prepared parent program and
child cursor. Parent readonly argument construction remains outside this model. -/
def observations156 : String :=
  "inside(parentweak=" ++ bit (scalarAlive { memory := beforePop }) ++
  ") parent(binding=" ++ bindingText parentEntry.memory ++ ",child=" ++ childClass ++
  ") child(parentweak=" ++ bit (scalarAlive childStart.child.runtime) ++
  ") parent-end(childweak=" ++ bit (childAlive childEnd.child.runtime) ++
  ") after=" ++ bindingText finishedRuntime.memory ++ "/" ++ bit (scalarAlive finishedRuntime) ++
  "/" ++ bit (childAlive finishedRuntime) ++ "\n"

theorem nested_scalar_and_array_lifetimes_match_the_elaborated_probe156 : observations156 =
    "inside(parentweak=1) parent(binding=original,child=LocalScalarChild) child(parentweak=1) parent-end(childweak=0) after=original/0/0\n" := rfl

def childClearedRuntime : MixedLifetimeFinalization.Runtime 1 :=
  ((MixedLifetimeCallbackCursor.run config [.tick,.tick] childStart.child).getD childStart.child).runtime
def childReadyRuntime : MixedLifetimeFinalization.Runtime 1 :=
  (MixedLifetimeFinalization.dropCell config 6 { childClearedRuntime with invocation := none }).getD runtime
def childTicket : MixedLifetimeFinalization.Ticket 1 := { identity := 0,task := 0,argument := 6,continuation := none }

theorem child_start_has_native_view_and_ticket_alignment :
    MixedLifetimeCallbackCursor.NativeAlignment config childStart.child.runtime ∧
    MixedLifetimeCallbackCursor.Aligned config childStart.child.runtime := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro who
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who; rfl
    · intro who frame member
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who; cases member
    · intro who
      have same : who = (0 : Fin 1) := Fin.ext (by omega)
      subst who; rfl
  · refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro pending impossible
    cases impossible

theorem actual_child_argument_clear_uses_generic_framed_body_preservation :
    MixedLifetimeFinalizationLaws.FramedOwnership config
      (ScalarFinalizationFrames.ancestorRoots childStart.parents) childClearedRuntime ∧
    MixedLifetimeCallbackDomain.Domain config childClearedRuntime ∧
    MixedLifetimeCallbackCursor.Aligned config childClearedRuntime ∧
    MixedLifetimeCallbackCursor.NativeAlignment config childClearedRuntime := by
  have enteredOwned := actual_child_entry_counts_both_parent_lease_and_new_argument_holders
  have startOwned : MixedLifetimeFinalizationLaws.FramedOwnership config
      (ScalarFinalizationFrames.ancestorRoots childStart.parents) childStart.child.runtime :=
    ⟨enteredOwned.counted,enteredOwned.occupied,enteredOwned.objects,enteredOwned.live,enteredOwned.canonical⟩
  let observed := (MixedLifetimeFinalization.observeArgument childStart.child.runtime).getD childStart.child.runtime
  have observedOwned := ScalarFinalizationFrames.actual_argument_observation_preserves_ancestor_relative_ownership config childStart.parents
    childStart.child.runtime observed startOwned (by rfl)
  have startDomain : MixedLifetimeCallbackDomain.Domain config childStart.child.runtime := ⟨by decide,by decide,by decide,by decide⟩
  have observation := MixedLifetimeCallbackContext.actual_argument_observation_preserves_context_and_domain config
    childStart.child.runtime observed startDomain (by rfl)
  have observedAligned := MixedLifetimeCallbackContext.framed_retained_body_context_preserves_ticket_alignment config
    (ScalarFinalizationFrames.ancestorRoots childStart.parents) childStart.child.runtime observed observation.1 observedOwned
    observation.2.1 (by rfl) child_start_has_native_view_and_ticket_alignment.2
  have observedNative := MixedLifetimeCallbackContext.unchanged_context_preserves_native_view_alignment config
    childStart.child.runtime observed observation.1 child_start_has_native_view_and_ticket_alignment.1
  have post := FramedFinalizationBody.actual_framed_argument_clear_preserves_the_running_phase config childStart.parents
    observed childClearedRuntime observedOwned observation.2.2 observedAligned observedNative (by rfl) (by rfl)
  exact ⟨post.1,post.2.1,post.2.2.1,post.2.2.2.1⟩

theorem actual_child_invocation_removal_instantiates_generic_framed_release :
    MixedLifetimeFinalizationLaws.FramedOwnership config
      (ScalarFinalizationFrames.ancestorRoots childStart.parents) childReadyRuntime := by
  have owned := actual_child_argument_clear_uses_generic_framed_body_preservation.1
  have domain := actual_child_argument_clear_uses_generic_framed_body_preservation.2.1
  rcases FramedFinalizationReturn.framed_invocation_removal_is_total_and_preserves_ancestor_ownership config childStart.parents
    childClearedRuntime 6 owned domain (by rfl) (by rfl) with ⟨result,executed,post⟩
  have same : result = childReadyRuntime := Option.some.inj (executed.symm.trans (by rfl))
  subst result
  exact post

theorem actual_child_completion_instantiates_generic_framed_retirement :
    MixedLifetimeFinalizationLaws.FramedOwnership config
      (ScalarFinalizationFrames.ancestorRoots childEnd.parents) childEnd.child.runtime ∧
    CellOwners.lookup childEnd.child.runtime.memory.cells parent.target = some .undef := by
  have stagedDomain := MixedLifetimeCallbackReturn.invocation_removal_keeps_the_supported_domain config childClearedRuntime 6
    actual_child_argument_clear_uses_generic_framed_body_preservation.2.1 (by rfl)
  have context := MixedLifetimeCallbackContext.framed_active_cell_release_preserves_the_callback_context config
    (ScalarFinalizationFrames.ancestorRoots childStart.parents) { childClearedRuntime with invocation := none }
    childReadyRuntime 6 (by rfl) (by rfl)
  have domain := context.2.2.2 stagedDomain actual_child_invocation_removal_instantiates_generic_framed_release
  rcases FramedFinalizationReturn.zero_owner_child_completion_is_total_and_keeps_ancestor_ownership config childStart.parents
    childReadyRuntime childTicket actual_child_invocation_removal_instantiates_generic_framed_release domain
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) with ⟨result,executed,post⟩
  have same : result = childEnd.child.runtime := Option.some.inj (executed.symm.trans (by rfl))
  subst result
  refine ⟨post.1,?_⟩
  exact FramedFinalizationReturn.retained_parent_payload_is_unchanged_after_framed_child_completion config childStart.parents
    childReadyRuntime childEnd.child.runtime post.1 post.2.2.2.2.2.1 { parent with next := 1 }
    (by exact List.mem_cons_self) .undef (by rfl)

def childBeforeFinish := (MixedLifetimeCallbackCursor.run config [.tick,.tick] childStart.child).getD childStart.child

theorem actual_finish_and_parent_resumption_instantiate_the_generic_handoff :
    ScalarFinalizationDispatch.resumeParent (.child childEnd) =
      some (.parent { parent with next := 1 } [] childEnd.child.runtime) ∧
    MixedLifetimeFinalizationLaws.FramedOwnership config (ScalarFinalizationFrames.ancestorRoots childEnd.parents) childEnd.child.runtime := by
  have phase := actual_child_argument_clear_uses_generic_framed_body_preservation
  have noPrivate : ∀ ticket, childBeforeFinish.runtime.active = some ticket → ticket.continuation = none := by
    intro ticket active
    have same : childTicket = ticket := Option.some.inj ((show childBeforeFinish.runtime.active = some childTicket from rfl).symm.trans active)
    subst ticket; rfl
  have post := FramedFinalizationHandoff.actual_finished_child_resumes_the_saved_parent_with_framed_ownership config
    { childStart with child := childBeforeFinish } childEnd.child { parent with next := 1 } [] phase.1 phase.2.1
    phase.2.2.2 phase.2.2.1 (by rfl) noPrivate (by rfl) (by rfl) (by rfl)
  exact ⟨post.1,post.2.1⟩

theorem actual_child_completion_preserves_domain_and_native_alignment :
    MixedLifetimeCallbackDomain.Domain config childEnd.child.runtime ∧
      MixedLifetimeCallbackCursor.NativeAlignment config childEnd.child.runtime := by
  have phase := actual_child_argument_clear_uses_generic_framed_body_preservation
  rcases MixedLifetimeCallbackReturn.balanced_framed_callback_can_remove_its_internal_holders config
    (ScalarFinalizationFrames.ancestorRoots childStart.parents) childClearedRuntime phase.1 phase.2.1
    phase.2.2.2 phase.2.2.1 (by rfl) (by rfl) with ⟨ticket,cleared,released,active,clearedAll,invocation,dropped,ready⟩
  have sameTicket : ticket = childTicket := Option.some.inj (active.symm.trans (by rfl))
  subst ticket
  have sameCleared : cleared = childClearedRuntime := Option.some.inj (clearedAll.symm.trans (by rfl))
  subst cleared
  have sameReleased : released = childReadyRuntime := Option.some.inj (dropped.symm.trans (by rfl))
  subst released
  exact FramedFinalizationHandoff.actual_relative_ready_completion_preserves_domain_and_native_alignment config childStart.parents
    childReadyRuntime childEnd.child.runtime childTicket ready (by rfl)
    actual_finish_and_parent_resumption_instantiate_the_generic_handoff.2 (by rfl)

theorem actual_parent_return_instantiates_generic_native_reentry :
    ScalarFinalizationExit.Exited config childEnd.child.runtime finishedRuntime { parent with next := 1 } := by
  have phase := actual_child_completion_preserves_domain_and_native_alignment
  rcases ScalarFinalizationExit.cleared_singleton_parent_release_is_total_and_recovers_native_validity config { parent with next := 1 }
    childEnd.child.runtime actual_finish_and_parent_resumption_instantiate_the_generic_handoff.2 phase.1 phase.2
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) actual_child_completion_instantiates_generic_framed_retirement.2 with
      ⟨after,completed,post⟩
  have same : after = finishedRuntime := Option.some.inj (completed.symm.trans (by rfl))
  subst after
  exact post

theorem final_parent_return_recovers_native_validity : Valid config finishedRuntime.memory :=
  actual_parent_return_instantiates_generic_native_reentry.valid

end PerlLocal.ScalarFinalizationEntryExamples
