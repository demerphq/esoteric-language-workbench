import PerlLocal.ScalarFinalizationEntryExamples

/-! A real nested child clears @_ while an argument local remains pending,
pauses, then finishes through the same ancestor-framed unwind kernel. -/
namespace PerlLocal.ScalarFinalizationLocalExamples
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackCursor MixedLifetimeCallbackContext MixedLifetimeCallbackDomain
open ScalarFinalizationFrames ScalarFinalizationDispatch
open ScalarFinalizationEntryExamples (parent runtime childTicket)
open MixedLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def code : List Instruction := [.observe,.local "temporary",.clear,.finish]
def start : Nested 1 := (startChild config parent [] runtime code).getD ScalarFinalizationEntryExamples.childStart
def observed : Runtime 1 := (observeArgument start.child.runtime).getD runtime
def localized : Runtime 1 := (localArgument config "temporary" observed).getD runtime
def beforeFinish : Nested 1 := { start with child :=
  (MixedLifetimeCallbackCursor.run config [.tick,.tick,.tick] start.child).getD start.child }
def finished : Nested 1 := { beforeFinish with child :=
  (MixedLifetimeCallbackCursor.run config [.pause,.resume,.tick] beforeFinish.child).getD beforeFinish.child }

theorem actual_nested_local_and_argument_clear_leave_a_pending_saved_holder :
    startChild config parent [] runtime code = some start ∧
    MixedLifetimeCallbackCursor.run config [.tick,.tick,.tick] start.child = some beforeFinish.child ∧
    beforeFinish.child.runtime.arguments = [] ∧ beforeFinish.child.runtime.argumentFrames = [6] ∧
    weakArgumentAlive beforeFinish.child.runtime = true ∧
    CellOwners.lookup beforeFinish.child.runtime.memory.cells 5 = some .undef ∧
    tick config (pause beforeFinish.child) = none ∧
    MixedLifetimeCallbackCursor.run config [.pause,.resume,.tick] beforeFinish.child = some finished.child ∧
    finished.child.done = true ∧ finished.child.runtime.argumentFrames = [] ∧
    weakArgumentAlive finished.child.runtime = false ∧ finished.child.runtime.memory.registry config.target = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem before_finish_inherits_generic_framed_entry_local_and_clear_preservation :
    FramedOwnership config (ancestorRoots beforeFinish.parents) beforeFinish.child.runtime ∧
    Domain config beforeFinish.child.runtime ∧ Aligned config beforeFinish.child.runtime ∧
    NativeAlignment config beforeFinish.child.runtime := by
  have entry := ScalarFinalizationEntryExamples.actual_child_entry_counts_both_parent_lease_and_new_argument_holders
  have owned : FramedOwnership config (ancestorRoots start.parents) start.child.runtime :=
    ⟨entry.counted,entry.occupied,entry.objects,entry.live,entry.canonical⟩
  have domain : Domain config start.child.runtime := ⟨by decide,by decide,by decide,by decide⟩
  have observation := actual_argument_observation_preserves_context_and_domain config start.child.runtime observed domain (by rfl)
  have observedOwned := actual_argument_observation_preserves_ancestor_relative_ownership config start.parents
    start.child.runtime observed owned (by rfl)
  have observedAligned := framed_retained_body_context_preserves_ticket_alignment config (ancestorRoots start.parents)
    start.child.runtime observed observation.1 observedOwned observation.2.1 (by rfl)
    ScalarFinalizationEntryExamples.child_start_has_native_view_and_ticket_alignment.2
  have observedNative := unchanged_context_preserves_native_view_alignment config start.child.runtime observed observation.1
    ScalarFinalizationEntryExamples.child_start_has_native_view_and_ticket_alignment.1
  have localOwned := MixedLifetimeCallbackPreservation.framed_local_argument_rebinding_preserves_exact_ownership config
    (ancestorRoots start.parents) observed localized "temporary" observedOwned (by rfl)
  have localFacts := actual_local_argument_preserves_context_and_domain config observed localized "temporary" observation.2.2 (by rfl)
  have localAligned := framed_retained_body_context_preserves_ticket_alignment config (ancestorRoots start.parents)
    observed localized localFacts.1 localOwned localFacts.2.1 (by rfl) observedAligned
  have localNative := unchanged_context_preserves_native_view_alignment config observed localized localFacts.1 observedNative
  have post := FramedFinalizationBody.actual_framed_argument_clear_preserves_the_running_phase config start.parents
    localized beforeFinish.child.runtime localOwned localFacts.2.2 localAligned localNative (by rfl) (by rfl)
  exact ⟨post.1,post.2.1,post.2.2.1,post.2.2.2.1⟩

theorem nested_local_finish_and_parent_resumption_use_generic_unwind :
    resumeParent (.child finished) = some (.parent { parent with next := 1 } [] finished.child.runtime) ∧
    FramedOwnership config (ancestorRoots finished.parents) finished.child.runtime := by
  have phase := before_finish_inherits_generic_framed_entry_local_and_clear_preservation
  have noPrivate : ∀ ticket, beforeFinish.child.runtime.active = some ticket → ticket.continuation = none := by
    intro ticket active
    have same : childTicket = ticket := Option.some.inj ((show beforeFinish.child.runtime.active = some childTicket from rfl).symm.trans active)
    subst ticket; rfl
  have post := FramedFinalizationHandoff.actual_finished_child_resumes_the_saved_parent_with_framed_ownership config
    beforeFinish finished.child { parent with next := 1 } [] phase.1 phase.2.1 phase.2.2.2 phase.2.2.1
    noPrivate (by rfl) (by rfl) (by rfl)
  exact ⟨post.1,post.2.1⟩

def returned : Runtime 1 := (dropCell config parent.target finished.child.runtime).getD runtime

theorem nested_local_final_parent_release_recovers_native_validity : Valid config returned.memory := by
  have phase := before_finish_inherits_generic_framed_entry_local_and_clear_preservation
  have owned := nested_local_finish_and_parent_resumption_use_generic_unwind.2
  have post := FramedFinalizationHandoff.actual_unwinding_child_return_preserves_domain_and_native_alignment config beforeFinish.parents
    beforeFinish.child.runtime finished.child.runtime childTicket phase.1 phase.2.1 phase.2.2.2 phase.2.2.1
    (by rfl) (by rfl) owned (by rfl)
  rcases ScalarFinalizationExit.cleared_singleton_parent_release_is_total_and_recovers_native_validity config { parent with next := 1 }
    finished.child.runtime owned post.1 post.2 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) with
      ⟨after,completed,exited⟩
  have same : after = returned := Option.some.inj (completed.symm.trans (by rfl))
  subst after
  exact exited.valid

private def bit (value : Bool) : String := if value then "1" else "0"
private def parentAlive (runtime : Runtime 1) : Bool :=
  (CellOwners.lookup runtime.memory.cells ScalarFinalizationEntryExamples.scalarObserver).isSome
private def childAlive (runtime : Runtime 1) : Bool :=
  match ScalarFinalizationEntryExamples.childObserver with | none => false | some target => runtime.memory.registry target
private def bindingText (runtime : Runtime 1) : String :=
  match readParent runtime.memory 0 with | some (.text text) => text | _ => "unsupported"

def observations157 : String :=
  "inside=" ++ bit (parentAlive { memory := ScalarFinalizationEntryExamples.beforePop }) ++
  " parent=" ++ bindingText runtime ++
  " child=" ++ bit (parentAlive beforeFinish.child.runtime) ++ "/" ++ bit (weakArgumentAlive beforeFinish.child.runtime) ++
  "/" ++ toString beforeFinish.child.runtime.arguments.length ++
  " returned=" ++ bit (parentAlive finished.child.runtime) ++ "/" ++ bit (childAlive finished.child.runtime) ++
  "/" ++ bit (weakArgumentAlive finished.child.runtime) ++
  " after=" ++ bindingText returned ++ "/" ++ bit (parentAlive returned) ++ "/" ++ bit (childAlive returned) ++ "\n"

theorem nested_child_local_unwind_matches_elaborated_probe157 : observations157 =
    "inside=1 parent=original child=1/1/0 returned=1/0/0 after=original/0/0\n" := rfl

end PerlLocal.ScalarFinalizationLocalExamples
