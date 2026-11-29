import PerlLocal.FramedFinalizationBody
import PerlLocal.ScalarFinalizationDispatch

/-! Compose the actual balanced child return through a relative ready phase.
The ticket's pending retirement identity remains explicit after argument and
invocation roots disappear. Private retirement and framed local unwind remain
outside this first complete handoff. -/
namespace PerlLocal.FramedFinalizationHandoff
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackDomain MixedLifetimeCallbackContext MixedLifetimeCallbackCursor
open MixedLifetimeCallbackReturn ScalarFinalizationFrames FramedFinalizationReturn

theorem actual_completion_without_private_retirement_keeps_runtime_sidecars (cfg : Config)
    (before after : Runtime size) (ticket : Ticket size) (continuation : ticket.continuation = none)
    (completed : completeEpisode cfg ticket before = some after) :
    ∃ memory, after = { before with memory,active := none,awaitingStart := false,waiting := none } := by
  simp only [completeEpisode] at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    rcases completed with ⟨children,canonical,memory,released,completed⟩
    simp only [continuation,finishPrivate] at completed
    cases completed
    exact ⟨memory,rfl⟩
  · simp only [continuation,finishPrivate] at completed
    cases completed
    exact ⟨before.memory,rfl⟩

theorem balanced_child_return_without_private_retirement_is_total (cfg : Config)
    (parents : List (Parent size)) (before : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active = some ticket) (continuation : ticket.continuation = none)
    (frames : before.argumentFrames = []) :
    ∃ after, returnFromCallback cfg before = some after ∧ FramedOwnership cfg (ancestorRoots parents) after ∧
      after.active = none ∧
      (∃ memory, after = { before with
        memory,active := none,awaitingStart := false,invocation := none,arguments := [],waiting := none }) := by
  have activeFlag : before.active.isSome = true := by rw [active]; rfl
  rcases balanced_framed_callback_can_remove_its_internal_holders cfg (ancestorRoots parents) before
    ownership domain native aligned activeFlag frames with ⟨actual,cleared,released,ticketEq,clearedAll,invocation,dropped,ready⟩
  have sameTicket : actual = ticket := Option.some.inj (ticketEq.symm.trans active)
  subst actual
  have retiredIdentity : released.waiting = none := ready.continuation.symm.trans continuation
  rcases child_completion_without_private_retirement_preserves_ancestors_with_or_without_rescue cfg parents released ticket
    ready.ownership ready.domain ready.active continuation ready.invocation ready.arguments ready.frames with
      ⟨after,completed,owned,subheap,finished⟩
  refine ⟨after,?_,owned,finished,?_⟩
  · simp only [returnFromCallback,active,frames,↓reduceIte,Bind.bind,clearedAll,Option.bind_some,invocation,dropped]
    exact completed
  · rcases actual_completion_without_private_retirement_keeps_runtime_sidecars cfg released after ticket continuation completed with
      ⟨memory,completeEq⟩
    rcases active_argument_clear_changes_only_arguments_and_memory cfg _ before cleared activeFlag clearedAll with
      ⟨clearMemory,clearEq⟩
    have clearedActive : cleared.active.isSome = true := by
      rw [clearEq]; exact activeFlag
    rcases MixedLifetimeCallbackPreservation.active_cell_release_changes_only_memory cfg
      { cleared with invocation := none } released ticket.argument clearedActive dropped with ⟨releaseMemory,releaseEq⟩
    refine ⟨memory,?_⟩
    rw [completeEq,releaseEq,clearEq]

theorem balanced_unwinding_return_is_the_balanced_native_return (cfg : Config) (runtime : Runtime size)
    (frames : runtime.argumentFrames = []) : returnWithArgumentUnwind cfg runtime = returnFromCallback cfg runtime := by
  simp only [returnWithArgumentUnwind,frames,List.length_nil,unwindArgumentLocals,↓reduceIte,Bind.bind,Option.bind_some]

theorem actual_balanced_child_finish_keeps_framed_ownership (cfg : Config)
    (parents : List (Parent size)) (cursor after : Cursor size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) cursor.runtime) (domain : Domain cfg cursor.runtime)
    (native : NativeAlignment cfg cursor.runtime) (aligned : Aligned cfg cursor.runtime)
    (frames : cursor.runtime.argumentFrames = [])
    (noPrivate : ∀ ticket, cursor.runtime.active = some ticket → ticket.continuation = none)
    (finished : after.done = true) (completed : tick cfg cursor = some after) :
    FramedOwnership cfg (ancestorRoots parents) after.runtime ∧ after.runtime.active = none := by
  unfold tick at completed
  split at completed
  · cases completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    rcases completed with ⟨ticket,active,completed⟩
    split at completed
    · simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨instruction,loaded,runtime,executed,same⟩
      cases same
      change instruction.isFinish = true at finished
      cases instruction <;> first | cases finished | skip
      change returnWithArgumentUnwind cfg cursor.runtime = some runtime at executed
      rw [balanced_unwinding_return_is_the_balanced_native_return cfg cursor.runtime frames] at executed
      rcases balanced_child_return_without_private_retirement_is_total cfg parents cursor.runtime ticket ownership domain
        native aligned active (noPrivate ticket active) frames with ⟨expected,returned,owned,inactive,metadata⟩
      have sameRuntime : expected = runtime := Option.some.inj (returned.symm.trans executed)
      subst runtime
      exact ⟨⟨owned.counted,owned.occupied,owned.objects,owned.live,owned.canonical⟩,inactive⟩
    · cases completed

theorem actual_finished_child_resumes_the_saved_parent_with_framed_ownership (cfg : Config)
    (nested : Nested size) (after : Cursor size) (parent : Parent size) (older : List (Parent size))
    (ownership : nested.Owned cfg) (domain : Domain cfg nested.child.runtime)
    (native : NativeAlignment cfg nested.child.runtime) (aligned : Aligned cfg nested.child.runtime)
    (frames : nested.child.runtime.argumentFrames = [])
    (noPrivate : ∀ ticket, nested.child.runtime.active = some ticket → ticket.continuation = none)
    (saved : nested.parents = parent :: older) (finished : after.done = true)
    (completed : tick cfg nested.child = some after) :
    ScalarFinalizationDispatch.resumeParent (.child { nested with child := after }) =
      some (.parent parent older after.runtime) ∧
      FramedOwnership cfg (ancestorRoots (parent :: older)) after.runtime ∧
      ScalarFinalizationDispatch.resumeParent (.parent parent older after.runtime) = none := by
  have post := actual_balanced_child_finish_keeps_framed_ownership cfg nested.parents nested.child after ownership domain
    native aligned frames noPrivate finished completed
  have inactive : after.runtime.active.isSome = false := by rw [post.2]; rfl
  have resumed := ScalarFinalizationDispatch.parent_resumption_consumes_the_child_control_once
    { nested with child := after } parent older finished inactive saved
  refine ⟨resumed.1,?_,resumed.2⟩
  rw [← saved]
  exact post.1

end PerlLocal.FramedFinalizationHandoff
