import PerlLocal.FramedFinalizationFootprint

/-! The finite native callback needs no outer ARRAY. These helpers use actual
external roots and the existing VM cursor, not a fabricated access context. -/
namespace PerlLocal.FramedDefaultCallback
open MixedLifetimeFinalization MixedLifetimeFinalizationLaws MixedLifetimeCallbackCursor
open MixedLifetimeCallbackContext MixedLifetimeCallbackDomain

structure FreshEntry (cursor : Cursor size) : Prop where
  zero : cursor.next = 0
  unpaused : cursor.paused = false
  unfinished : cursor.done = false
  argument : cursor.runtime.arguments ≠ []

theorem default_code_selects_only_admitted_body_instructions
    (code : List Instruction) (index : Nat) (instruction : Instruction)
    (defaultCode : code = [.observe,.clear,.finish])
    (loaded : ArrayLocal.getAt code index = some instruction) (nonreturn : instruction.isFinish = false) :
    instruction = .observe ∨ instruction = .clear := by
  rw [defaultCode] at loaded
  rcases index with _ | (_ | (_ | next))
  · cases loaded; exact Or.inl rfl
  · cases loaded; exact Or.inr rfl
  · cases loaded; cases nonreturn
  · cases loaded

theorem retained_nonempty_argument_observation_is_total (cfg : MixedLifetime.Config)
    (retained : List Nat) (runtime : Runtime size)
    (ownership : FramedOwnership cfg retained runtime) (nonempty : runtime.arguments ≠ []) :
    ∃ after, observeArgument runtime = some after := by
  cases arguments : runtime.arguments with
  | nil => exact False.elim (nonempty arguments)
  | cons cell rest =>
      have argument : cell ∈ runtime.arguments := by rw [arguments]; exact List.mem_cons_self
      have continuation : cell ∈ continuationRoots runtime :=
        List.mem_append_left _ (List.mem_append_right _ argument)
      have member : cell ∈ roots runtime := List.mem_append_right _ continuation
      obtain ⟨value,loaded⟩ := framed_retained_extended_root_has_an_actual_payload cfg retained runtime ownership cell member
      refine ⟨{ runtime with weakArgument := some cell },?_⟩
      simp only [observeArgument,arguments,ArrayLocal.getAt,Bind.bind,Option.bind_some,loaded]

theorem available_instruction_tick_is_total (cfg : MixedLifetime.Config) (retained : List Nat)
    (cursor : Cursor size) (instruction : Instruction) (valid : FramedWellFormed cfg retained cursor)
    (unfinished : cursor.done = false) (unpaused : cursor.paused = false)
    (loaded : ArrayLocal.getAt cursor.code cursor.next = some instruction)
    (execution : ∃ runtime, execute cfg instruction cursor.runtime = some runtime) :
    ∃ after, tick cfg cursor = some after ∧ after.next = cursor.next + 1 ∧
      after.paused = false ∧ after.done = instruction.isFinish := by
  have phase := valid.phase
  rw [unfinished] at phase
  obtain ⟨ticket,active,identity,task⟩ := phase
  have aligned := valid.alignment
  simp only [Aligned,active] at aligned
  have selected : cursor.runtime.memory.selected = cursor.task := aligned.1.symm.trans task
  obtain ⟨runtime,executed⟩ := execution
  let after : Cursor size := { cursor with runtime := { runtime with awaitingStart := false },next := cursor.next + 1,done := instruction.isFinish }
  refine ⟨after,?_,rfl,unpaused,rfl⟩
  simp only [tick,valid.registered,unfinished,unpaused,Bool.false_eq_true,or_self,↓reduceIte,Bind.bind,
    active,Option.bind_some,identity,task,selected,and_self,loaded,executed]
  simp only [after,unpaused]

theorem actual_default_tick_preserves_the_native_framed_boundary
    (cfg : MixedLifetime.Config) (retained : List Nat) (cursor after : Cursor size)
    (valid : FramedWellFormed cfg retained cursor) (code : cursor.code = [.observe,.clear,.finish])
    (waiting : cursor.runtime.waiting = none) (completed : tick cfg cursor = some after) :
    FramedWellFormed cfg retained after ∧ after.code = [.observe,.clear,.finish] ∧ after.runtime.waiting = none := by
  have sameCode := (completed_tick_advances_exactly_once cfg cursor after completed).2.1
  cases finished : after.done with
  | false =>
      have active := successful_tick_has_an_active_input cfg cursor after completed
      have post : FramedWellFormed cfg retained after ∧ Context cursor.runtime after.runtime := by
        apply actual_framed_callback_body_tick_preserves_boundary_and_context cfg retained cursor after valid finished _ completed
        intro instruction runtime loaded nonreturn executed
        rcases default_code_selects_only_admitted_body_instructions
          _ _ instruction code loaded nonreturn with observing | clearing
        · subst instruction
          have owned := MixedLifetimeCallbackPreservation.framed_observing_the_actual_argument_adds_no_ownership
            cfg retained cursor.runtime runtime valid.ownership executed
          have observed := actual_argument_observation_preserves_context_and_domain cfg cursor.runtime runtime valid.domain executed
          exact ⟨owned,observed⟩
        · subst instruction
          have cleared := FramedFinalizationBody.raw_actual_framed_argument_clear_preserves_ownership_domain_and_context
            cfg retained cursor.runtime runtime valid.ownership valid.domain active executed
          exact ⟨cleared.1,cleared.2.2.1,cleared.2.2.2,cleared.2.1⟩
      exact ⟨post.1,sameCode.trans code,post.2.waiting.trans waiting⟩
  | true =>
      have post := FramedFinalizationHandoff.actual_no_private_finish_tick_preserves_the_framed_boundary
        cfg retained cursor after valid finished waiting completed
      have ended : after.runtime.active = none := by simpa only [finished,↓reduceIte] using post.phase
      have aligned := post.alignment
      simp only [Aligned,ended] at aligned
      exact ⟨post,sameCode.trans code,aligned.2.2.2⟩

theorem fresh_default_native_callback_returns_in_three_actual_ticks
    (cfg : MixedLifetime.Config) (retained : List Nat) (cursor : Cursor size)
    (valid : FramedWellFormed cfg retained cursor) (code : cursor.code = [.observe,.clear,.finish])
    (waiting : cursor.runtime.waiting = none) (entry : FreshEntry cursor) :
    ∃ first second finished, tick cfg cursor = some first ∧ tick cfg first = some second ∧
      tick cfg second = some finished ∧ FramedWellFormed cfg retained finished ∧
      first.done = false ∧ second.done = false ∧ finished.done = true ∧
      finished.code = [.observe,.clear,.finish] ∧ finished.runtime.waiting = none := by
  have observeCode : ArrayLocal.getAt cursor.code cursor.next = some .observe := by rw [code,entry.zero]; rfl
  obtain ⟨first,observed,firstPC,firstUnpaused,firstDone⟩ := available_instruction_tick_is_total cfg retained
    cursor .observe valid entry.unfinished entry.unpaused observeCode
      (retained_nonempty_argument_observation_is_total cfg retained cursor.runtime valid.ownership entry.argument)
  obtain ⟨firstValid,firstCode,firstWaiting⟩ := actual_default_tick_preserves_the_native_framed_boundary
    cfg retained cursor first valid code waiting observed
  have firstAt : first.next = 1 := by rw [firstPC,entry.zero]
  have clearCode : ArrayLocal.getAt first.code first.next = some .clear := by rw [firstCode,firstAt]; rfl
  have firstActive : first.runtime.active.isSome = true := by
    have phase := firstValid.phase
    rw [firstDone] at phase
    obtain ⟨ticket,active,_⟩ := phase
    rw [active]; rfl
  have clearExecution := MixedLifetimeCallbackReturn.framed_clearing_all_admitted_arguments_is_total cfg retained
    first.runtime.arguments.length first.runtime firstValid.ownership firstValid.domain firstActive rfl
  obtain ⟨second,cleared,secondPC,secondUnpaused,secondDone⟩ := available_instruction_tick_is_total cfg retained
    first .clear firstValid firstDone firstUnpaused clearCode clearExecution
  obtain ⟨secondValid,secondCode,secondWaiting⟩ := actual_default_tick_preserves_the_native_framed_boundary
    cfg retained first second firstValid firstCode firstWaiting cleared
  have secondAt : second.next = 2 := by rw [secondPC,firstAt]
  have finishCode : ArrayLocal.getAt second.code second.next = some .finish := by rw [secondCode,secondAt]; rfl
  have phase := secondValid.phase
  rw [secondDone] at phase
  obtain ⟨ticket,active,_identity,_task⟩ := phase
  have aligned := secondValid.alignment
  simp only [Aligned,active] at aligned
  have continuation : ticket.continuation = none := aligned.2.2.2.2.1.trans secondWaiting
  obtain ⟨runtime,returned,_⟩ := FramedFinalizationHandoff.raw_child_return_with_argument_unwind_preserves_framed_ownership
    cfg retained second.runtime ticket secondValid.ownership secondValid.domain secondValid.native secondValid.alignment active continuation
  obtain ⟨finished,returnedTick,_pc,_unpaused,done⟩ := available_instruction_tick_is_total cfg retained
    second .finish secondValid secondDone secondUnpaused finishCode ⟨runtime,returned⟩
  obtain ⟨finishedValid,finishedCode,finishedWaiting⟩ := actual_default_tick_preserves_the_native_framed_boundary
    cfg retained second finished secondValid secondCode secondWaiting returnedTick
  exact ⟨first,second,finished,observed,cleared,returnedTick,finishedValid,firstDone,secondDone,done,finishedCode,finishedWaiting⟩

theorem actual_default_tick_preserves_storage_roles_and_selected_task
    (cfg : MixedLifetime.Config) (retained : List Nat) (cursor after : Cursor size)
    (valid : FramedWellFormed cfg retained cursor) (code : cursor.code = [.observe,.clear,.finish])
    (waiting : cursor.runtime.waiting = none) (completed : tick cfg cursor = some after) :
    after.runtime.memory.cells.length = cursor.runtime.memory.cells.length ∧
      (∀ cell, cell ∈ MixedLifetime.childCells after.runtime.memory → cell ∈ MixedLifetime.childCells cursor.runtime.memory) ∧
      after.runtime.memory.selected = cursor.runtime.memory.selected := by
  unfold tick at completed
  split at completed
  · cases completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨ticket,active,completed⟩ := completed
    split at completed
    · simp only [Option.bind_eq_some_iff] at completed
      obtain ⟨instruction,loaded,runtime,executed,same⟩ := completed
      cases same
      have activeFlag : cursor.runtime.active.isSome = true := by rw [active]; rfl
      cases finished : instruction.isFinish with
      | false =>
          rcases default_code_selects_only_admitted_body_instructions _ _ instruction code loaded finished with observing | clearing
          · subst instruction
            simp only [execute,observeArgument,Bind.bind,Option.bind_eq_some_iff] at executed
            obtain ⟨cell,_argument,value,_loaded,sameRuntime⟩ := executed
            cases sameRuntime
            exact ⟨rfl,(fun _ member => member),rfl⟩
          · subst instruction
            have cleared := FramedFinalizationFootprint.active_argument_clear_preserves_context_and_arena_length
              cfg _ cursor.runtime runtime activeFlag executed
            refine ⟨cleared.2,?_,cleared.1.selected⟩
            intro cell member
            rw [unchanged_context_keeps_the_exact_child_inventory cursor.runtime runtime cleared.1] at member
            exact member
      | true =>
          cases instruction <;> first | cases finished | skip
          have aligned := valid.alignment
          simp only [Aligned,active] at aligned
          have continuation : ticket.continuation = none := aligned.2.2.2.2.1.trans waiting
          exact FramedFinalizationFootprint.no_private_unwinding_return_preserves_storage_roles_and_selected_task
            cfg cursor.runtime runtime ticket active continuation executed
    · cases completed

end PerlLocal.FramedDefaultCallback
