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

theorem actual_completion_without_private_retirement_preserves_guest_storage (cfg : Config)
    (before after : Runtime size) (ticket : Ticket size) (continuation : ticket.continuation = none)
    (completed : completeEpisode cfg ticket before = some after) :
    after.memory.tasks = before.memory.tasks ∧ after.memory.selected = before.memory.selected ∧
      (after.memory.canonical = before.memory.canonical ∨ after.memory.canonical = none) ∧
      CellArenaLaws.Subheap before.memory.cells after.memory.cells ∧
      after.memory.cells.length = before.memory.cells.length := by
  simp only [completeEpisode] at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    rcases completed with ⟨children,canonical,memory,released,completed⟩
    simp only [continuation,finishPrivate] at completed
    cases completed
    have control := MixedLifetimeLaws.plain_batch_keeps_control cfg children (retiredCanonical cfg before.memory) memory released
    exact ⟨control.1,control.2.2.2.2.1,Or.inr control.2.2.2.1,
      MixedLifetimeRelease.plain_batch_is_a_subheap cfg children (retiredCanonical cfg before.memory) memory released,
      plain_batch_release_keeps_arena_length cfg children (retiredCanonical cfg before.memory) memory released⟩
  · simp only [continuation,finishPrivate] at completed
    cases completed
    exact ⟨rfl,rfl,Or.inl rfl,fun _ _ loaded => loaded,rfl⟩

theorem raw_actual_relative_ready_completion_preserves_domain_and_native_alignment (cfg : Config)
    (ancestors : List Nat) (before after : Runtime size) (ticket : Ticket size)
    (ready : FramedReturnReady cfg ancestors before ticket)
    (continuation : ticket.continuation = none)
    (ownership : FramedOwnership cfg ancestors after)
    (completed : completeEpisode cfg ticket before = some after) : Domain cfg after ∧ NativeAlignment cfg after := by
  have storage := actual_completion_without_private_retirement_preserves_guest_storage cfg before after ticket continuation completed
  rcases actual_completion_without_private_retirement_keeps_runtime_sidecars cfg before after ticket continuation completed with
    ⟨memory,metadata⟩
  have parentsSame : parentRoles after = parentRoles before := by
    unfold parentRoles parentCells continuationRoots
    rw [storage.1,metadata]
  have domain : Domain cfg after := by
    apply framed_erasure_preserves_the_supported_callback_domain cfg ancestors before after ready.domain ownership storage.2.2.2.1
    · intro cell member; rw [parentsSame] at member; exact member
    · intro cell member
      exact MixedLifetimeScopes.retired_canonical_inventory_has_no_new_child_capability before.memory after.memory
        storage.1 storage.2.2.1 cell member
    · intro cell member
      rw [metadata] at member
      exact member
    · exact Nat.le_of_eq storage.2.2.2.2.symm
  have native : NativeAlignment cfg after := by
    refine ⟨?_,?_,?_⟩
    · intro who
      rw [storage.1]; exact ready.native.depths who
    · intro who frame member
      rw [storage.1] at member
      exact ready.native.targets who frame member
    · intro who
      have previous := ready.native.views who
      have waiting : before.waiting = none := ready.continuation.symm.trans continuation
      rw [waiting] at previous
      change (match after.waiting with
        | none => (after.memory.tasks who).view.isSome = decide (0 < (after.memory.tasks who).arrayDepth)
        | some pending => if who = pending.task then
            (after.memory.tasks who).arrayDepth = 0 ∧ (after.memory.tasks who).view = some pending.cells
          else (after.memory.tasks who).view.isSome = decide (0 < (after.memory.tasks who).arrayDepth))
      have cleared : after.waiting = none := by rw [metadata]
      rw [cleared,storage.1]
      exact previous
  exact ⟨domain,native⟩

theorem actual_relative_ready_completion_preserves_domain_and_native_alignment (cfg : Config)
    (parents : List (Parent size)) (before after : Runtime size) (ticket : Ticket size)
    (ready : FramedReturnReady cfg (ancestorRoots parents) before ticket)
    (continuation : ticket.continuation = none)
    (ownership : FramedOwnership cfg (ancestorRoots parents) after)
    (completed : completeEpisode cfg ticket before = some after) : Domain cfg after ∧ NativeAlignment cfg after :=
  raw_actual_relative_ready_completion_preserves_domain_and_native_alignment cfg (ancestorRoots parents) before after ticket ready continuation ownership completed

theorem raw_balanced_child_return_without_private_retirement_is_total (cfg : Config)
    (ancestors : List Nat) (before : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active = some ticket) (continuation : ticket.continuation = none)
    (frames : before.argumentFrames = []) :
    ∃ after, returnFromCallback cfg before = some after ∧ FramedOwnership cfg ancestors after ∧
      after.active = none ∧
      (∃ memory, after = { before with
        memory,active := none,awaitingStart := false,invocation := none,arguments := [],waiting := none }) := by
  have activeFlag : before.active.isSome = true := by rw [active]; rfl
  rcases balanced_framed_callback_can_remove_its_internal_holders cfg ancestors before
    ownership domain native aligned activeFlag frames with ⟨actual,cleared,released,ticketEq,clearedAll,invocation,dropped,ready⟩
  have sameTicket : actual = ticket := Option.some.inj (ticketEq.symm.trans active)
  subst actual
  have retiredIdentity : released.waiting = none := ready.continuation.symm.trans continuation
  rcases raw_child_completion_without_private_retirement_preserves_ancestors_with_or_without_rescue cfg ancestors released ticket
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

theorem balanced_child_return_without_private_retirement_is_total (cfg : Config)
    (parents : List (Parent size)) (before : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active = some ticket) (continuation : ticket.continuation = none)
    (frames : before.argumentFrames = []) :
    ∃ after, returnFromCallback cfg before = some after ∧ FramedOwnership cfg (ancestorRoots parents) after ∧
      after.active = none ∧
      (∃ memory, after = { before with
        memory,active := none,awaitingStart := false,invocation := none,arguments := [],waiting := none }) :=
  raw_balanced_child_return_without_private_retirement_is_total cfg (ancestorRoots parents) before ticket ownership domain native aligned active continuation frames

theorem balanced_unwinding_return_is_the_balanced_native_return (cfg : Config) (runtime : Runtime size)
    (frames : runtime.argumentFrames = []) : returnWithArgumentUnwind cfg runtime = returnFromCallback cfg runtime := by
  simp only [returnWithArgumentUnwind,frames,List.length_nil,unwindArgumentLocals,↓reduceIte,Bind.bind,Option.bind_some]

theorem raw_actual_balanced_child_return_preserves_domain_and_native_alignment (cfg : Config)
    (ancestors : List Nat) (before after : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active = some ticket) (continuation : ticket.continuation = none)
    (frames : before.argumentFrames = []) (owned : FramedOwnership cfg ancestors after)
    (completed : returnFromCallback cfg before = some after) : Domain cfg after ∧ NativeAlignment cfg after := by
  have activeFlag : before.active.isSome = true := by rw [active]; rfl
  rcases balanced_framed_callback_can_remove_its_internal_holders cfg ancestors before
    ownership domain native aligned activeFlag frames with ⟨actual,cleared,released,ticketEq,clearedAll,invocation,dropped,ready⟩
  have sameTicket : actual = ticket := Option.some.inj (ticketEq.symm.trans active)
  subst actual
  have returned := completed
  simp only [returnFromCallback,active,frames,↓reduceIte,Bind.bind,clearedAll,Option.bind_some,invocation,dropped] at returned
  exact raw_actual_relative_ready_completion_preserves_domain_and_native_alignment cfg ancestors released after ticket ready continuation owned returned

theorem actual_balanced_child_return_preserves_domain_and_native_alignment (cfg : Config)
    (parents : List (Parent size)) (before after : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active = some ticket) (continuation : ticket.continuation = none)
    (frames : before.argumentFrames = []) (owned : FramedOwnership cfg (ancestorRoots parents) after)
    (completed : returnFromCallback cfg before = some after) : Domain cfg after ∧ NativeAlignment cfg after :=
  raw_actual_balanced_child_return_preserves_domain_and_native_alignment cfg (ancestorRoots parents) before after ticket ownership domain native aligned active continuation frames owned completed

theorem raw_actual_unwinding_child_return_preserves_domain_and_native_alignment (cfg : Config)
    (ancestors : List Nat) (before after : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active = some ticket) (continuation : ticket.continuation = none)
    (owned : FramedOwnership cfg ancestors after)
    (completed : returnWithArgumentUnwind cfg before = some after) : Domain cfg after ∧ NativeAlignment cfg after := by
  have activeFlag : before.active.isSome = true := by rw [active]; rfl
  rcases MixedLifetimeCallbackUnwind.framed_finite_actual_argument_unwind_is_total_and_preserves_the_callback cfg
    ancestors before.argumentFrames.length before ownership domain activeFlag rfl with
      ⟨restored,unwound,restoredOwned,admitted,context,support,empty⟩
  have returned := completed
  simp only [returnWithArgumentUnwind,Bind.bind,unwound,Option.bind_some] at returned
  have restoredNative := unchanged_context_preserves_native_view_alignment cfg before restored context native
  have restoredAligned := framed_retained_body_context_preserves_ticket_alignment cfg ancestors
    before restored context restoredOwned support activeFlag aligned
  exact raw_actual_balanced_child_return_preserves_domain_and_native_alignment cfg ancestors restored after ticket restoredOwned admitted
    restoredNative restoredAligned (context.active.trans active) continuation empty owned returned

theorem actual_unwinding_child_return_preserves_domain_and_native_alignment (cfg : Config)
    (parents : List (Parent size)) (before after : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active = some ticket) (continuation : ticket.continuation = none)
    (owned : FramedOwnership cfg (ancestorRoots parents) after)
    (completed : returnWithArgumentUnwind cfg before = some after) : Domain cfg after ∧ NativeAlignment cfg after :=
  raw_actual_unwinding_child_return_preserves_domain_and_native_alignment cfg (ancestorRoots parents) before after ticket ownership domain native aligned active continuation owned completed

theorem raw_child_return_with_argument_unwind_preserves_the_framed_boundary (cfg : Config)
    (ancestors : List Nat) (before : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active = some ticket) (continuation : ticket.continuation = none) :
    ∃ after, returnWithArgumentUnwind cfg before = some after ∧
      FramedOwnership cfg ancestors after ∧ Domain cfg after ∧ NativeAlignment cfg after ∧
      after.active = none ∧ Aligned cfg after ∧ after.dispatched = before.dispatched ∧
      after.nextTicket = before.nextTicket ∧ after.awaitingStart = false := by
  have activeFlag : before.active.isSome = true := by rw [active]; rfl
  rcases MixedLifetimeCallbackUnwind.framed_finite_actual_argument_unwind_is_total_and_preserves_the_callback cfg
    ancestors before.argumentFrames.length before ownership domain activeFlag rfl with
      ⟨restored,unwound,owned,admitted,context,support,empty⟩
  have restoredNative := unchanged_context_preserves_native_view_alignment cfg before restored context native
  have restoredAligned := framed_retained_body_context_preserves_ticket_alignment cfg ancestors
    before restored context owned support activeFlag aligned
  have restoredActive : restored.active = some ticket := context.active.trans active
  rcases raw_balanced_child_return_without_private_retirement_is_total cfg ancestors restored ticket owned admitted
    restoredNative restoredAligned restoredActive continuation empty with ⟨after,completed,afterOwned,finished,metadata⟩
  have post := raw_actual_balanced_child_return_preserves_domain_and_native_alignment cfg ancestors restored after ticket
    owned admitted restoredNative restoredAligned restoredActive continuation empty afterOwned completed
  rcases metadata with ⟨memory,shape⟩
  refine ⟨after,?_,afterOwned,post.1,post.2,finished,?_,?_,?_,?_⟩
  · simp only [returnWithArgumentUnwind,Bind.bind,unwound,Option.bind_some]
    exact completed
  · simp only [Aligned,shape]
    exact ⟨True.intro,True.intro,empty,True.intro⟩
  · rw [shape]
    exact context.dispatched
  · rw [shape]
    exact context.nextTicket
  · rw [shape]


theorem actual_no_private_finish_tick_preserves_the_framed_boundary (cfg : Config)
    (retained : List Nat) (cursor after : MixedLifetimeCallbackCursor.Cursor size)
    (valid : FramedWellFormed cfg retained cursor) (finished : after.done = true)
    (waiting : cursor.runtime.waiting = none)
    (completed : MixedLifetimeCallbackCursor.tick cfg cursor = some after) :
    FramedWellFormed cfg retained after := by
  unfold MixedLifetimeCallbackCursor.tick at completed
  split at completed
  · cases completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨ticket,active,completed⟩ := completed
    split at completed
    · simp only [Option.bind_eq_some_iff] at completed
      obtain ⟨instruction,loaded,runtime,executed,same⟩ := completed
      cases same
      change instruction.isFinish = true at finished
      cases instruction <;> first | cases finished | skip
      change returnWithArgumentUnwind cfg cursor.runtime = some runtime at executed
      have alignment := valid.alignment
      simp only [Aligned,active] at alignment
      have continuation : ticket.continuation = none := alignment.2.2.2.2.1.trans waiting
      obtain ⟨expected,returned,owned,domain,native,ended,aligned,history,nextTicket,_registered⟩ :=
        raw_child_return_with_argument_unwind_preserves_the_framed_boundary cfg retained cursor.runtime ticket
          valid.ownership valid.domain valid.native valid.alignment active continuation
      have actual : expected = runtime := Option.some.inj (returned.symm.trans executed)
      subst runtime
      let marked : Runtime size := { expected with awaitingStart := false }
      have markedOwned : FramedOwnership cfg retained marked :=
        ⟨owned.counted,owned.occupied,owned.objects,owned.live,owned.canonical⟩
      have markedDomain : Domain cfg marked :=
        ⟨domain.admitted,domain.children,domain.separated,domain.readonlyBounded⟩
      have markedNative : NativeAlignment cfg marked := ⟨native.depths,native.targets,native.views⟩
      have markedHistory : FreshHistory marked := by
        intro identity member
        change identity ∈ expected.dispatched at member
        rw [history] at member
        change identity < expected.nextTicket
        rw [nextTicket]
        exact valid.history identity member
      have published : PublishedHistory marked := by
        change expected.dispatched.Nodup ∧ (match expected.active with
          | none => True
          | some current => current.identity ∈ expected.dispatched ∧ current.identity + 1 = expected.nextTicket)
        rw [ended,history]
        exact ⟨valid.publication.1,True.intro⟩
      exact ⟨markedOwned,markedDomain,markedNative,aligned,markedHistory,published,
        Nat.succ_le_of_lt (selected_instruction_is_inside_the_code cursor.code cursor.next .finish loaded),ended,rfl⟩
    · cases completed

theorem raw_child_return_with_argument_unwind_preserves_framed_ownership (cfg : Config)
    (ancestors : List Nat) (before : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active = some ticket) (continuation : ticket.continuation = none) :
    ∃ after, returnWithArgumentUnwind cfg before = some after ∧
      FramedOwnership cfg ancestors after ∧ after.active = none := by
  obtain ⟨after,returned,owned,_domain,_native,finished,_post⟩ :=
    raw_child_return_with_argument_unwind_preserves_the_framed_boundary cfg ancestors before ticket
      ownership domain native aligned active continuation
  exact ⟨after,returned,owned,finished⟩

theorem child_return_with_argument_unwind_preserves_framed_ownership (cfg : Config)
    (parents : List (Parent size)) (before : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active = some ticket) (continuation : ticket.continuation = none) :
    ∃ after, returnWithArgumentUnwind cfg before = some after ∧
      FramedOwnership cfg (ancestorRoots parents) after ∧ after.active = none :=
  raw_child_return_with_argument_unwind_preserves_framed_ownership cfg (ancestorRoots parents) before ticket ownership domain native aligned active continuation

theorem actual_child_finish_keeps_framed_ownership (cfg : Config)
    (parents : List (Parent size)) (cursor after : Cursor size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) cursor.runtime) (domain : Domain cfg cursor.runtime)
    (native : NativeAlignment cfg cursor.runtime) (aligned : Aligned cfg cursor.runtime)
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
      rcases child_return_with_argument_unwind_preserves_framed_ownership cfg parents cursor.runtime ticket ownership domain
        native aligned active (noPrivate ticket active) with ⟨expected,returned,owned,inactive⟩
      have sameRuntime : expected = runtime := Option.some.inj (returned.symm.trans executed)
      subst runtime
      exact ⟨⟨owned.counted,owned.occupied,owned.objects,owned.live,owned.canonical⟩,inactive⟩
    · cases completed

theorem actual_balanced_child_finish_keeps_framed_ownership (cfg : Config)
    (parents : List (Parent size)) (cursor after : Cursor size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) cursor.runtime) (domain : Domain cfg cursor.runtime)
    (native : NativeAlignment cfg cursor.runtime) (aligned : Aligned cfg cursor.runtime)
    (_frames : cursor.runtime.argumentFrames = [])
    (noPrivate : ∀ ticket, cursor.runtime.active = some ticket → ticket.continuation = none)
    (finished : after.done = true) (completed : tick cfg cursor = some after) :
    FramedOwnership cfg (ancestorRoots parents) after.runtime ∧ after.runtime.active = none :=
  actual_child_finish_keeps_framed_ownership cfg parents cursor after ownership domain native aligned noPrivate finished completed

theorem actual_finished_child_resumes_the_saved_parent_with_framed_ownership (cfg : Config)
    (nested : Nested size) (after : Cursor size) (parent : Parent size) (older : List (Parent size))
    (ownership : nested.Owned cfg) (domain : Domain cfg nested.child.runtime)
    (native : NativeAlignment cfg nested.child.runtime) (aligned : Aligned cfg nested.child.runtime)
    (noPrivate : ∀ ticket, nested.child.runtime.active = some ticket → ticket.continuation = none)
    (saved : nested.parents = parent :: older) (finished : after.done = true)
    (completed : tick cfg nested.child = some after) :
    ScalarFinalizationDispatch.resumeParent (.child { nested with child := after }) =
      some (.parent parent older after.runtime) ∧
      FramedOwnership cfg (ancestorRoots (parent :: older)) after.runtime ∧
      ScalarFinalizationDispatch.resumeParent (.parent parent older after.runtime) = none := by
  have post := actual_child_finish_keeps_framed_ownership cfg nested.parents nested.child after ownership domain
    native aligned noPrivate finished completed
  have inactive : after.runtime.active.isSome = false := by rw [post.2]; rfl
  have resumed := ScalarFinalizationDispatch.parent_resumption_consumes_the_child_control_once
    { nested with child := after } parent older finished inactive saved
  refine ⟨resumed.1,?_,resumed.2⟩
  rw [← saved]
  exact post.1

end PerlLocal.FramedFinalizationHandoff
