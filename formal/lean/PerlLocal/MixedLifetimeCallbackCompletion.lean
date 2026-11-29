import PerlLocal.MixedLifetimeCallbackUnwind

/-! Postconditions of normal completion. Deferred private retirement removes
the phase-view exception before native ownership invariants are reentered. -/
namespace PerlLocal.MixedLifetimeCallbackCompletion
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackCursor MixedLifetimeCallbackDomain MixedLifetimeCallbackContext
open MixedLifetimeCallbackReturn
open MixedLifetimeCallbackUnwind

structure Completed (cfg : Config) (runtime : Runtime size) : Prop where
  boundary : MixedLifetimeRelease.Boundary cfg runtime.memory
  domain : Domain cfg runtime
  native : NativeAlignment cfg runtime
  active : runtime.active = none
  invocation : runtime.invocation = none
  arguments : runtime.arguments = []
  frames : runtime.argumentFrames = []
  waiting : runtime.waiting = none
  registered : runtime.awaitingStart = false

def withoutPrivateView (runtime : Runtime size) : Runtime size :=
  { runtime with memory := setTask runtime.memory { runtime.memory.tasks runtime.memory.selected with view := none }, waiting := none }

theorem removing_selected_view_adds_no_child_capability (state : State size) (cell : Nat)
    (member : cell ∈ childCells (setTask state { state.tasks state.selected with view := none })) : cell ∈ childCells state := by
  simp only [childCells,List.mem_append,List.mem_flatMap] at member
  rcases member with canonical | ⟨who,present,member⟩
  · exact List.mem_append.mpr (Or.inl canonical)
  · refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨who,present,?_⟩))
    by_cases selected : who = state.selected
    · subst who
      simp only [setTask,↓reduceIte,Option.getD_none,List.not_mem_nil,false_or] at member
      exact List.mem_append.mpr (Or.inr member)
    · simp only [setTask,ite_eq_right selected] at member
      exact List.mem_append.mpr member

theorem matching_view_removal_restores_native_alignment (cfg : Config)
    (before : Runtime size) (pending : PrivateRetirement size) (native : NativeAlignment cfg before)
    (waiting : before.waiting = some pending) (caller : pending.task = before.memory.selected) :
    NativeAlignment cfg (withoutPrivateView before) := by
  let next : MixedLifetime.Task := { before.memory.tasks before.memory.selected with view := none }
  have depth := MixedLifetimePreservation.updated_task_keeps_a_field before.memory next (·.arrayDepth) rfl
  have frames := MixedLifetimePreservation.updated_task_keeps_a_field before.memory next (·.frameOwners) rfl
  have stack := MixedLifetimePreservation.updated_task_keeps_a_field before.memory next (·.pending) rfl
  have original := native.views pending.task
  rw [waiting] at original
  simp only [↓reduceIte] at original
  refine ⟨?_,?_,?_⟩
  · intro who
    change ((setTask before.memory next).tasks who).arrayDepth = ((setTask before.memory next).tasks who).frameOwners
    rw [depth who,frames who]; exact native.depths who
  · intro who frame member
    change frame ∈ ((setTask before.memory next).tasks who).pending at member
    rw [stack who] at member; exact native.targets who frame member
  · intro who
    change ((setTask before.memory next).tasks who).view.isSome = decide (0 < ((setTask before.memory next).tasks who).arrayDepth)
    by_cases selected : who = before.memory.selected
    · subst who
      simp only [setTask,↓reduceIte,next,Option.isSome_none]
      rw [← caller,original.1]; rfl
    · simp only [setTask,ite_eq_right selected]
      have different : who ≠ pending.task := by intro same; exact selected (same.trans caller)
      have previous := native.views who
      rw [waiting] at previous
      exact (ite_eq_right different).mp previous


theorem private_retirement_preserves_the_completed_boundary (cfg : Config)
    (before after : Runtime size) (boundary : MixedLifetimeRelease.Boundary cfg before.memory)
    (domain : Domain cfg before) (native : NativeAlignment cfg before)
    (active : before.active = none) (invocation : before.invocation = none)
    (arguments : before.arguments = []) (frames : before.argumentFrames = [])
    (registered : before.awaitingStart = false)
    (caller : ∀ pending, before.waiting = some pending → pending.task = before.memory.selected)
    (completed : finishPrivate cfg before = some after) :
    Completed cfg after ∧ (∃ memory, after = { before with memory, waiting := none }) ∧
      after.memory.selected = before.memory.selected := by
  cases waiting : before.waiting with
  | none =>
      simp only [finishPrivate,waiting] at completed
      cases completed
      refine ⟨⟨boundary,domain,native,active,invocation,arguments,frames,waiting,registered⟩,⟨before.memory,?_⟩,rfl⟩
      rw [← waiting]
  | some pending =>
      have selected := caller pending waiting
      have original := native.views pending.task
      rw [waiting] at original
      simp only [↓reduceIte] at original
      have selectedView : (before.memory.tasks before.memory.selected).view = some pending.cells := by rw [← selected]; exact original.2
      simp only [finishPrivate,waiting,selected,MixedLifetime.select,Bind.bind,Option.bind_eq_some_iff] at completed
      rcases completed with ⟨memory,released,same⟩
      cases same
      let stagedMemory := setTask before.memory { before.memory.tasks before.memory.selected with view := none }
      let result : Runtime size := { before with memory, waiting := none }
      have nextBoundary := MixedLifetimeRelease.selected_inventory_retirement_restores_boundary cfg before.memory memory pending.cells boundary selectedView released
      have control := MixedLifetimeLaws.plain_batch_keeps_control cfg pending.cells stagedMemory memory released
      have subheap := MixedLifetimeRelease.plain_batch_is_a_subheap cfg pending.cells stagedMemory memory released
      have length := plain_batch_release_keeps_arena_length cfg pending.cells stagedMemory memory released
      have ownership : Ownership cfg result := ordinary_boundary_with_empty_internal_roots_has_exact_ownership cfg result nextBoundary.1
        active invocation arguments frames
      have nextDomain : Domain cfg result := by
        apply erasure_preserves_the_supported_callback_domain cfg before result domain ownership subheap
        · intro cell member
          have sameParents : parentRoles result = parentRoles before := by
            unfold parentRoles
            change parentCells memory ++ continuationRoots before = _
            have nativeParents : parentCells memory = parentCells before.memory := by
              unfold parentCells
              rw [control.1]
              exact task_update_keeps_parent_inventory before.memory _ rfl
            rw [nativeParents]
          rw [sameParents] at member
          exact member
        · intro cell member
          have sameChildren : childCells memory = childCells stagedMemory := by
            unfold childCells
            rw [control.1,control.2.2.2.1]
          rw [sameChildren] at member
          exact removing_selected_view_adds_no_child_capability before.memory cell member
        · intro cell member; exact member
        · exact Nat.le_of_eq length.symm
      let staged := withoutPrivateView before
      have stagedNative := matching_view_removal_restores_native_alignment cfg before pending native waiting selected
      have context : Context staged result :=
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,control.2.2.2.2.1,control.2.2.1,control.2.2.2.1,
          fun who => by rw [control.1] <;> rfl⟩
      have nextNative := unchanged_context_preserves_native_view_alignment cfg staged result context stagedNative
      exact ⟨⟨nextBoundary.1,nextDomain,nextNative,active,invocation,arguments,frames,rfl,registered⟩,
        ⟨memory,rfl⟩,nextBoundary.2.2⟩


theorem ready_completion_returns_a_completed_runtime (cfg : Config)
    (before : Runtime size) (ticket : Ticket size) (ready : ReturnReady cfg before ticket) :
    ∃ after, completeEpisode cfg ticket before = some after ∧ Completed cfg after ∧
      (∃ memory, after = { before with memory, active := none, awaitingStart := false, waiting := none }) ∧
      after.memory.selected = before.memory.selected := by
  by_cases zero : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = 0
  · rcases zero_owner_ready_can_retire_its_canonical_inventory cfg before ticket ready zero with
      ⟨cells,memory,canonical,released,boundary,domain,native⟩
    let staged : Runtime size := { before with memory, active := none, awaitingStart := false }
    have control := MixedLifetimeLaws.plain_batch_keeps_control cfg cells (retiredCanonical cfg before.memory) memory released
    have caller : ∀ pending, staged.waiting = some pending → pending.task = staged.memory.selected := by
      intro pending waiting
      exact ((ready.retirement pending (ready.continuation.trans waiting)).trans ready.task).trans control.2.2.2.2.1.symm
    rcases matching_private_retirement_is_total cfg staged boundary domain native caller with ⟨after,completed⟩
    have post := private_retirement_preserves_the_completed_boundary cfg staged after boundary domain native rfl
      ready.invocation ready.arguments ready.frames rfl caller completed
    refine ⟨after,?_,post.1,?_,post.2.2.trans control.2.2.2.2.1⟩
    · simp only [completeEpisode,zero,↓reduceIte,canonical,Bind.bind,Option.bind_some]
      change (releasePlainMany cfg cells (retiredCanonical cfg before.memory)).bind _ = _
      rw [released]
      simpa only [Option.bind_some,ready.continuation] using completed
    · rcases post.2.1 with ⟨lastMemory,same⟩
      exact ⟨lastMemory,same⟩
  · have active : before.active.isSome = true := by rw [ready.active]; rfl
    have alive : before.memory.registry cfg.target = true := ready.ownership.live.trans (decide_eq_true (Or.inr active))
    have positive : 0 < MixedLifetime.owners cfg before.memory := by rw [← ready.ownership.objects]; omega
    have boundary : MixedLifetimeRelease.Boundary cfg before.memory :=
      ⟨ready_cell_counts_are_the_native_inventory cfg before ticket ready,ready.ownership.occupied,
        ready.ownership.objects,alive.trans (decide_eq_true positive).symm,ready.ownership.canonical⟩
    let staged : Runtime size := { before with active := none, awaitingStart := false }
    have domain : Domain cfg staged :=
      ⟨ready.domain.admitted,ready.domain.children,ready.domain.separated,ready.domain.readonlyBounded⟩
    have native : NativeAlignment cfg staged := ⟨ready.native.depths,ready.native.targets,ready.native.views⟩
    have caller : ∀ pending, staged.waiting = some pending → pending.task = staged.memory.selected := by
      intro pending waiting
      exact (ready.retirement pending (ready.continuation.trans waiting)).trans ready.task
    rcases matching_private_retirement_is_total cfg staged boundary domain native caller with ⟨after,completed⟩
    have post := private_retirement_preserves_the_completed_boundary cfg staged after boundary domain native rfl
      ready.invocation ready.arguments ready.frames rfl caller completed
    refine ⟨after,?_,post.1,?_,post.2.2⟩
    · simpa only [completeEpisode,zero,↓reduceIte,ready.continuation] using completed
    · rcases post.2.1 with ⟨memory,same⟩
      exact ⟨memory,same⟩

theorem actual_ready_completion_preserves_the_completed_boundary (cfg : Config)
    (before after : Runtime size) (ticket : Ticket size) (ready : ReturnReady cfg before ticket)
    (completed : completeEpisode cfg ticket before = some after) :
    Completed cfg after ∧
      (∃ memory, after = { before with memory, active := none, awaitingStart := false, waiting := none }) ∧
      after.memory.selected = before.memory.selected := by
  rcases ready_completion_returns_a_completed_runtime cfg before ticket ready with ⟨expected,executed,post⟩
  have same : expected = after := Option.some.inj (executed.symm.trans completed)
  subst after
  exact post


theorem normal_return_produces_the_completed_runtime (cfg : Config)
    (before : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active.isSome = true) (frames : before.argumentFrames = []) :
    ∃ after, returnFromCallback cfg before = some after ∧ Completed cfg after ∧
      (∃ memory, after = { before with
        memory, active := none, awaitingStart := false
        invocation := none, arguments := [], waiting := none }) ∧ after.memory.selected = before.memory.selected := by
  rcases balanced_callback_can_remove_its_internal_holders cfg before ownership domain native aligned active frames with
    ⟨ticket,cleared,released,ticketEq,clearedAll,invocation,dropped,ready⟩
  rcases ready_completion_returns_a_completed_runtime cfg released ticket ready with ⟨after,completed,post,metadata,selected⟩
  have clearContext := actual_argument_clearing_preserves_context_and_domain cfg _ before cleared ownership domain active clearedAll
  have clearedActive : cleared.active.isSome = true := by rw [clearContext.1.active]; exact active
  have dropContext := active_cell_release_preserves_the_callback_context cfg { cleared with invocation := none } released ticket.argument clearedActive dropped
  refine ⟨after,?_,post,?_,selected.trans (dropContext.1.selected.trans clearContext.1.selected)⟩
  · simp only [returnFromCallback,ticketEq,frames,↓reduceIte,Bind.bind,clearedAll,Option.bind_some,invocation,dropped]
    exact completed
  · rcases metadata with ⟨memory,same⟩
    rcases active_argument_clear_changes_only_arguments_and_memory cfg _ before cleared active clearedAll with ⟨clearMemory,clearEq⟩
    rcases MixedLifetimeCallbackPreservation.active_cell_release_changes_only_memory cfg { cleared with invocation := none } released ticket.argument clearedActive dropped with
      ⟨releasedMemory,releaseEq⟩
    refine ⟨memory,?_⟩
    rw [same,releaseEq,clearEq]

theorem actual_normal_return_preserves_the_completed_boundary (cfg : Config)
    (before after : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active.isSome = true) (frames : before.argumentFrames = [])
    (completed : returnFromCallback cfg before = some after) :
    Completed cfg after ∧
      (∃ memory, after = { before with
        memory, active := none, awaitingStart := false
        invocation := none, arguments := [], waiting := none }) ∧ after.memory.selected = before.memory.selected := by
  rcases normal_return_produces_the_completed_runtime cfg before ownership domain native aligned active frames with
    ⟨expected,executed,post⟩
  have same : expected = after := Option.some.inj (executed.symm.trans completed)
  subst after
  exact post


theorem return_with_argument_unwind_is_total_and_preserves_completion (cfg : Config)
    (before : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active.isSome = true) :
    ∃ after, returnWithArgumentUnwind cfg before = some after ∧ Completed cfg after ∧
      after.dispatched = before.dispatched ∧ after.nextTicket = before.nextTicket ∧
      after.memory.selected = before.memory.selected ∧ after.readonly = before.readonly := by
  rcases finite_actual_argument_unwind_is_total_and_preserves_the_callback cfg before.argumentFrames.length
    before ownership domain active rfl with ⟨restored,unwound,owned,admitted,context,support,empty⟩
  have restoredNative := unchanged_context_preserves_native_view_alignment cfg before restored context native
  have restoredAligned := retained_body_context_preserves_ticket_alignment cfg before restored context owned support active aligned
  have restoredActive : restored.active.isSome = true := by rw [context.active]; exact active
  rcases normal_return_produces_the_completed_runtime cfg restored owned admitted restoredNative restoredAligned restoredActive empty with
    ⟨after,returned,post⟩
  rcases post.2.1 with ⟨memory,metadata⟩
  refine ⟨after,?_,post.1,?_,?_,post.2.2.trans context.selected,?_⟩
  · simp only [returnWithArgumentUnwind,Bind.bind,unwound,Option.bind_some]; exact returned
  · rw [metadata]; exact context.dispatched
  · rw [metadata]; exact context.nextTicket
  · rw [metadata]; exact context.readonly

theorem actual_return_with_argument_unwind_preserves_completion (cfg : Config)
    (before after : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active.isSome = true) (completed : returnWithArgumentUnwind cfg before = some after) :
    Completed cfg after ∧ after.dispatched = before.dispatched ∧ after.nextTicket = before.nextTicket ∧
      after.memory.selected = before.memory.selected ∧ after.readonly = before.readonly := by
  rcases return_with_argument_unwind_is_total_and_preserves_completion cfg before ownership domain native aligned active with
    ⟨expected,executed,post⟩
  have same : expected = after := Option.some.inj (executed.symm.trans completed)
  subst after
  exact post

theorem actual_finish_tick_preserves_the_public_boundary (cfg : Config)
    (cursor after : Cursor size) (valid : WellFormed cfg cursor)
    (finished : after.done = true)
    (completed : tick cfg cursor = some after) : WellFormed cfg after := by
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
      have activeFlag : cursor.runtime.active.isSome = true := by rw [active]; rfl
      have post := actual_return_with_argument_unwind_preserves_completion cfg cursor.runtime runtime
        valid.ownership valid.domain valid.native valid.alignment activeFlag executed
      let marked : Runtime size := { runtime with awaitingStart := false }
      have owned : Ownership cfg marked := ordinary_boundary_with_empty_internal_roots_has_exact_ownership cfg marked
        post.1.boundary post.1.active post.1.invocation post.1.arguments post.1.frames
      have domain : Domain cfg marked :=
        ⟨post.1.domain.admitted,post.1.domain.children,post.1.domain.separated,post.1.domain.readonlyBounded⟩
      have native : NativeAlignment cfg marked := ⟨post.1.native.depths,post.1.native.targets,post.1.native.views⟩
      have aligned : Aligned cfg marked := by
        change Aligned cfg runtime
        simp only [Aligned,post.1.active]
        exact ⟨post.1.invocation,post.1.arguments,post.1.frames,post.1.waiting⟩
      have history : FreshHistory marked := by
        intro identity member
        change identity ∈ runtime.dispatched at member
        rw [post.2.1] at member
        change identity < runtime.nextTicket
        rw [post.2.2.1]
        exact valid.history identity member
      have publication : PublishedHistory marked := by
        unfold PublishedHistory
        change runtime.dispatched.Nodup ∧ (match runtime.active with
          | none => True
          | some ticket => ticket.identity ∈ runtime.dispatched ∧ ticket.identity + 1 = runtime.nextTicket)
        rw [post.1.active,post.2.1]
        exact ⟨valid.publication.1,True.intro⟩
      exact ⟨owned,domain,native,aligned,history,publication,
        Nat.succ_le_of_lt (selected_instruction_is_inside_the_code cursor.code cursor.next .finish loaded),post.1.active,rfl⟩
    · cases completed

theorem every_successful_tick_preserves_the_public_boundary (cfg : Config)
    (cursor after : Cursor size) (valid : WellFormed cfg cursor)
    (completed : tick cfg cursor = some after) : WellFormed cfg after := by
  cases flag : after.done with
  | false => exact actual_callback_body_tick_preserves_the_public_boundary cfg cursor after valid flag completed
  | true => exact actual_finish_tick_preserves_the_public_boundary cfg cursor after valid flag completed

theorem finish_instruction_is_total (cfg : Config)
    (cursor : Cursor size) (valid : WellFormed cfg cursor)
    (running : cursor.done = false) (unpaused : cursor.paused = false)
    (loaded : ArrayLocal.getAt cursor.code cursor.next = some .finish) :
    ∃ after, tick cfg cursor = some after ∧ after.done = true ∧ WellFormed cfg after := by
  have phase := valid.phase
  rw [running] at phase
  rcases phase with ⟨ticket,active,identity,task⟩
  have aligned := valid.alignment
  simp only [Aligned,active] at aligned
  have activeFlag : cursor.runtime.active.isSome = true := by rw [active]; rfl
  rcases return_with_argument_unwind_is_total_and_preserves_completion cfg cursor.runtime
    valid.ownership valid.domain valid.native valid.alignment activeFlag with ⟨runtime,returned,_⟩
  let after : Cursor size := { cursor with
    runtime := { runtime with awaitingStart := false }
    next := cursor.next + 1, done := true }
  have completed : tick cfg cursor = some after := by
    simp only [tick,valid.registered,unpaused,running,Bool.false_eq_true,false_or,↓reduceIte,
      active,Bind.bind,Option.bind_some,identity,task,← aligned.1,Instruction.isFinish,loaded,execute,returned,
      and_self,after]
  exact ⟨after,completed,rfl,actual_finish_tick_preserves_the_public_boundary cfg cursor after valid rfl completed⟩

theorem every_successful_callback_schedule_preserves_the_public_boundary (cfg : Config)
    (commands : List MixedLifetimeCallbackCursor.Command) (cursor after : Cursor size) (valid : WellFormed cfg cursor)
    (completed : run cfg commands cursor = some after) : WellFormed cfg after := by
  induction commands generalizing cursor with
  | nil => cases completed; exact valid
  | cons command rest ih =>
      simp only [run,Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next,first,completed⟩
      have nextValid : WellFormed cfg next := by
        cases command with
        | tick => exact every_successful_tick_preserves_the_public_boundary cfg cursor next valid first
        | pause => cases first; exact scheduler_pause_preserves_callback_boundary cfg cursor valid
        | resume => cases first; exact scheduler_resume_preserves_callback_boundary cfg cursor valid
      exact ih next nextValid completed

end PerlLocal.MixedLifetimeCallbackCompletion
