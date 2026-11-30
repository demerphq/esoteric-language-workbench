import PerlLocal.StructuralArrayExecutionPreservation

/-! Progress starts from Ready, not an arbitrary paused or exhausted callback
cursor. The admitted fixed callback is finite; general guest methods need not be. -/
namespace PerlLocal.StructuralArrayCleanupTotality
open StructuralArrayLifetime StructuralArrayLifetimeLaws StructuralArrayExecutionInvariant
open StructuralArrayExecutionPreservation MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackCursor MixedLifetimeCallbackDomain
open MixedLifetimeCallbackReturn MixedLifetimeFinalizationOwnership

theorem actual_ready_head_release_is_total {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (before : State size) (head : Nat) (tail : List Nat) (valid : Ready cfg before retained)
    (queued : before.context.releases = head :: tail) :
    ∃ after, MixedLifetimeFinalization.dropCell cfg.child head before.runtime = some after := by
  have member : head ∈ before.context.roots := by
    apply List.mem_append_right
    rw [queued]
    exact List.mem_cons_self
  have nonzero : OwnershipCounters.occurrences head
      ((retained ++ before.context.roots) ++ MixedLifetimeFinalization.roots before.runtime) ≠ 0 := by
    intro zero
    exact (OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero (List.mem_append_left _ (List.mem_append_right _ member))
  have positive : 0 < OwnershipCounters.get cfg.child.keys before.runtime.memory.holders head := by
    rw [valid.ownership.counted]
    omega
  obtain ⟨memory,old,detached,supported⟩ := admitted_positive_cell_detachment_is_total cfg.child before.runtime head
    valid.ownership.occupied positive valid.ownership.objects valid.domain.admitted
  have releasedCell : MixedLifetimeFinalization.dropCell cfg.child head before.runtime = (match old with
      | none => some { before.runtime with memory }
      | some value => MixedLifetimeFinalization.dispatch cfg.child value { before.runtime with memory }) := by
    simp only [MixedLifetimeFinalization.dropCell,Bind.bind,detached,Option.bind_some]
    cases old <;> rfl
  cases old with
  | none => exact ⟨_,by rw [releasedCell]⟩
  | some value =>
      cases value with
      | undef | text _ | weak _ => exact ⟨_,by rw [releasedCell]; rfl⟩
      | strong target =>
          obtain ⟨correct,objectPositive⟩ := supported target rfl
          subst target
          have control := MixedLifetimeLaws.scalar_detachment_keeps_control cfg.child head before.runtime.memory memory (some (.strong cfg.child.target)) detached
          have alive : memory.registry cfg.child.target = true := by
            rw [control.2.2.1,valid.ownership.live]
            apply decide_eq_true
            apply Or.inl
            rw [control.2.1,valid.ownership.objects] at objectPositive
            exact objectPositive
          have empty := valid.alignment
          simp only [Aligned,valid.inactive] at empty
          cases released : OwnershipCounters.release TargetLifetime.encoding memory.objects () with
          | none =>
              have zero := (OwnershipCounters.release_fails_exactly_at_zero TargetLifetime.encoding memory.objects ()).mp released
              have impossible : False := by omega
              exact False.elim impossible
          | some pair =>
              obtain ⟨counter,last⟩ := pair
              let consumed : MixedLifetimeFinalization.Runtime size := { before.runtime with memory := { memory with objects := counter } }
              cases last with
              | false =>
                  refine ⟨consumed,?_⟩
                  rw [releasedCell]
                  simp only [MixedLifetimeFinalization.dispatch,↓reduceIte,Bind.bind,released,Option.bind_some,Bool.false_eq_true]
                  rfl
              | true =>
                  refine ⟨opened cfg.child consumed,?_⟩
                  rw [releasedCell]
                  simp only [MixedLifetimeFinalization.dispatch,↓reduceIte,Bind.bind,released,Option.bind_some,
                    valid.inactive,Option.isSome_none,Bool.false_eq_true]
                  simpa only [consumed,valid.inactive] using
                    available_live_episode_entry_is_total cfg.child consumed valid.inactive empty.1 empty.2.1 empty.2.2.1 alive

theorem actual_episode_registers_a_fresh_unpaused_cursor_at_zero (cfg : MixedLifetime.Config)
    (before after : MixedLifetimeFinalization.Runtime size) (code : List Instruction)
    (completed : MixedLifetimeFinalization.beginEpisode cfg before = some after) :
    ∃ cursor, MixedLifetimeCallbackCursor.start after code = some cursor ∧
      cursor.next = 0 ∧ cursor.paused = false ∧ cursor.done = false ∧ cursor.runtime.arguments ≠ [] := by
  have shape := actual_episode_has_the_concrete_ownership_publication cfg before after completed
  rw [shape]
  let cursor : Cursor size := {
    runtime := { opened cfg before with awaitingStart := false }
    code,ticket := before.nextTicket,task := before.memory.selected }
  refine ⟨cursor,?_,rfl,rfl,rfl,?_⟩
  · simp only [MixedLifetimeCallbackCursor.start,opened,↓reduceIte,Bind.bind,Option.bind_some]
    rfl
  · intro impossible
    cases impossible

structure FreshEntry (cursor : Cursor size) : Prop where
  zero : cursor.next = 0
  unpaused : cursor.paused = false
  unfinished : cursor.done = false
  argument : cursor.runtime.arguments ≠ []

def EnteredAtZero : Execution size → Prop
  | .ready _ => True
  | .callback _ cursor => FreshEntry cursor

theorem actual_ready_cleanup_step_is_total_with_fresh_entry {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (before : State size) (head : Nat) (tail : List Nat) (valid : Ready cfg before retained)
    (queued : before.context.releases = head :: tail) :
    ∃ after, StructuralArrayLifetime.step cfg (.ready before) = some after ∧
      Valid cfg after retained ∧ EnteredAtZero after ∧ contextOf after = { before.context with releases := tail } := by
  obtain ⟨runtime,released⟩ := actual_ready_head_release_is_total cfg before head tail valid queued
  have inactive : before.runtime.active.isSome = false := by rw [valid.inactive]; rfl
  cases active : runtime.active.isSome with
  | false =>
      let after : Execution size := .ready { context := { before.context with releases := tail },runtime }
      have stepped : StructuralArrayLifetime.step cfg (.ready before) = some after := by
        simp only [StructuralArrayLifetime.step,queued,Bind.bind,released,Option.bind_some,enterRuntime,active,Bool.false_eq_true,↓reduceIte]
        rfl
      exact ⟨after,stepped,StructuralArrayDequeuePhase.actual_ready_cleanup_step_preserves_the_full_execution_invariant cfg before after valid stepped,True.intro,rfl⟩
  | true =>
      obtain ⟨staged,began⟩ := inactive_cell_release_entering_a_callback_has_an_actual_episode cfg.child before.runtime runtime head inactive active released
      obtain ⟨cursor,registered,zero,unpaused,unfinished,argument⟩ :=
        actual_episode_registers_a_fresh_unpaused_cursor_at_zero cfg.child staged runtime cfg.callback began
      let after : Execution size := .callback { before.context with releases := tail } cursor
      have stepped : StructuralArrayLifetime.step cfg (.ready before) = some after := by
        simp only [StructuralArrayLifetime.step,queued,Bind.bind,released,Option.bind_some,enterRuntime,active,↓reduceIte,registered]
        rfl
      exact ⟨after,stepped,StructuralArrayDequeuePhase.actual_ready_cleanup_step_preserves_the_full_execution_invariant cfg before after valid stepped,
        ⟨zero,unpaused,unfinished,argument⟩,rfl⟩

theorem retained_nonempty_argument_observation_is_total (cfg : MixedLifetime.Config)
    (retained : List Nat) (runtime : MixedLifetimeFinalization.Runtime size)
    (ownership : FramedOwnership cfg retained runtime) (nonempty : runtime.arguments ≠ []) :
    ∃ after, MixedLifetimeFinalization.observeArgument runtime = some after := by
  cases arguments : runtime.arguments with
  | nil => exact False.elim (nonempty arguments)
  | cons cell rest =>
      have argument : cell ∈ runtime.arguments := by rw [arguments]; exact List.mem_cons_self
      have continuation : cell ∈ MixedLifetimeFinalization.continuationRoots runtime :=
        List.mem_append_left _ (List.mem_append_right _ argument)
      have member : cell ∈ MixedLifetimeFinalization.roots runtime := List.mem_append_right _ continuation
      obtain ⟨value,loaded⟩ := framed_retained_extended_root_has_an_actual_payload cfg retained runtime ownership cell member
      refine ⟨{ runtime with weakArgument := some cell },?_⟩
      simp only [MixedLifetimeFinalization.observeArgument,arguments,ArrayLocal.getAt,Bind.bind,Option.bind_some,loaded]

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

theorem fresh_default_callback_returns_to_ready_in_four_steps {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (context : StructuralArrayLifetime.Context) (cursor : Cursor size) (valid : Running cfg context cursor retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish]) (entry : FreshEntry cursor) :
    ∃ after : State size, drive cfg 4 (.callback context cursor) = some (.ready after) ∧ Ready cfg after retained ∧ after.context = context := by
  have observeCode : ArrayLocal.getAt cursor.code cursor.next = some .observe := by
    rw [valid.code,defaultCode,entry.zero]; rfl
  obtain ⟨first,observed,firstPC,firstUnpaused,firstDone⟩ := available_instruction_tick_is_total cfg.child (retained ++ context.roots)
    cursor .observe valid.boundary entry.unfinished entry.unpaused observeCode
    (retained_nonempty_argument_observation_is_total cfg.child (retained ++ context.roots) cursor.runtime valid.boundary.ownership entry.argument)
  have firstValid := actual_default_callback_tick_preserves_full_running cfg context cursor first valid defaultCode observed
  have firstAt : first.next = 1 := by rw [firstPC,entry.zero]
  have clearCode : ArrayLocal.getAt first.code first.next = some .clear := by
    rw [firstValid.code,defaultCode,firstAt]; rfl
  have firstActive : first.runtime.active.isSome = true := by
    have phase := firstValid.boundary.phase
    rw [firstDone] at phase
    obtain ⟨ticket,active,_⟩ := phase
    rw [active]; rfl
  have clearExecution := framed_clearing_all_admitted_arguments_is_total cfg.child (retained ++ context.roots) first.runtime.arguments.length
    first.runtime firstValid.boundary.ownership firstValid.boundary.domain firstActive rfl
  obtain ⟨second,cleared,secondPC,secondUnpaused,secondDone⟩ := available_instruction_tick_is_total cfg.child (retained ++ context.roots)
    first .clear firstValid.boundary firstDone firstUnpaused clearCode clearExecution
  have secondValid := actual_default_callback_tick_preserves_full_running cfg context first second firstValid defaultCode cleared
  have secondAt : second.next = 2 := by rw [secondPC,firstAt]
  have finishCode : ArrayLocal.getAt second.code second.next = some .finish := by
    rw [secondValid.code,defaultCode,secondAt]; rfl
  have phase := secondValid.boundary.phase
  rw [secondDone] at phase
  obtain ⟨ticket,active,_identity,_task⟩ := phase
  have aligned := secondValid.boundary.alignment
  simp only [Aligned,active] at aligned
  have continuation : ticket.continuation = none := aligned.2.2.2.2.1.trans secondValid.noPrivate
  obtain ⟨runtime,returned,_⟩ := FramedFinalizationHandoff.raw_child_return_with_argument_unwind_preserves_framed_ownership
    cfg.child (retained ++ context.roots) second.runtime ticket secondValid.boundary.ownership secondValid.boundary.domain
    secondValid.boundary.native secondValid.boundary.alignment active continuation
  obtain ⟨third,finished,_thirdPC,_thirdUnpaused,thirdDone⟩ := available_instruction_tick_is_total cfg.child (retained ++ context.roots)
    second .finish secondValid.boundary secondDone secondUnpaused finishCode ⟨runtime,returned⟩
  have thirdValid := actual_default_callback_tick_preserves_full_running cfg context second third secondValid defaultCode finished
  let after : State size := { context,runtime := third.runtime }
  have readyStep : StructuralArrayLifetime.step cfg (.callback context third) = some (.ready after) := by
    simp only [StructuralArrayLifetime.step,thirdDone,Instruction.isFinish,↓reduceIte]
    rfl
  have ready := (actual_completed_child_returns_to_ready_with_its_entire_tail cfg context third (.ready after)
    thirdValid thirdDone readyStep).1
  refine ⟨after,?_,ready,rfl⟩
  simp only [drive,Execution.quiescent,Option.isSome_none,Bool.false_eq_true,↓reduceIte,StructuralArrayLifetime.step,
    entry.unfinished,firstDone,secondDone,thirdDone,Instruction.isFinish,observed,cleared,finished,
    Option.map_some,Option.bind_some]
  rfl

theorem one_actual_head_finishes_within_five_steps {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (before : State size) (head : Nat) (tail : List Nat) (valid : Ready cfg before retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish]) (queued : before.context.releases = head :: tail) :
    ∃ fuel after, drive cfg fuel (.ready before) = some (.ready after) ∧ Ready cfg after retained ∧
      after.context = { before.context with releases := tail } ∧ fuel ≤ 5 := by
  have notQuiet : (Execution.ready before).quiescent = none := by
    simp [Execution.quiescent,valid.inactive,queued]
  obtain ⟨execution,stepped,post,fresh,contextEq⟩ := actual_ready_cleanup_step_is_total_with_fresh_entry cfg before head tail valid queued
  cases execution with
  | ready after =>
      refine ⟨1,after,?_,post,contextEq,by decide⟩
      simp only [drive,notQuiet,Option.isSome_none,Bool.false_eq_true,↓reduceIte,stepped,Option.bind_some]
  | callback context cursor =>
      obtain ⟨after,returned,ready,sameContext⟩ := fresh_default_callback_returns_to_ready_in_four_steps cfg context cursor post defaultCode fresh
      refine ⟨5,after,?_,ready,sameContext.trans contextEq,by decide⟩
      simp only [drive,notQuiet,Option.isSome_none,Bool.false_eq_true,↓reduceIte,stepped,Option.bind_some]
      exact returned

theorem driver_is_idle_after_quiescence (cfg : StructuralArrayLifetime.Config)
    (fuel : Nat) (execution : Execution size) (quiet : execution.quiescent.isSome = true) :
    drive cfg fuel execution = some execution := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [drive,quiet,↓reduceIte]

theorem driver_fuel_composes (cfg : StructuralArrayLifetime.Config) (first last : Nat) (before : Execution size) :
    drive cfg (first + last) before = (drive cfg first before).bind (drive cfg last) := by
  induction first generalizing before with
  | zero => simp only [Nat.zero_add,drive,Option.bind_some]
  | succ first ih =>
      rw [Nat.succ_add]
      simp only [drive]
      by_cases quiet : before.quiescent.isSome = true
      · simp only [quiet,↓reduceIte,Option.bind_some]
        exact (driver_is_idle_after_quiescence cfg last before quiet).symm
      · simp only [quiet,Bool.false_eq_true,↓reduceIte]
        cases stepped : StructuralArrayLifetime.step cfg before with
        | none => simp only [Option.bind_none]
        | some next =>
            simp only [Option.bind_some]
            exact ih next

theorem finite_ready_drain_exists_with_five_steps_per_holder {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (count : Nat) (before : State size) (valid : Ready cfg before retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish]) (length : before.context.releases.length = count) :
    ∃ fuel after, drive cfg fuel (.ready before) = some (.ready after) ∧ Ready cfg after retained ∧
      after.context.releases = [] ∧ fuel ≤ 5 * count := by
  induction count generalizing before with
  | zero =>
      have empty : before.context.releases = [] := List.length_eq_zero_iff.mp length
      exact ⟨0,before,rfl,valid,empty,Nat.le_refl 0⟩
  | succ count ih =>
      cases queued : before.context.releases with
      | nil => simp only [queued,List.length_nil] at length; cases length
      | cons head tail =>
          obtain ⟨prefixFuel,next,prefixTrace,nextReady,contextEq,prefixBound⟩ :=
            one_actual_head_finishes_within_five_steps cfg before head tail valid defaultCode queued
          have nextLength : next.context.releases.length = count := by
            rw [contextEq]
            change tail.length = count
            rw [queued,List.length_cons] at length
            omega
          obtain ⟨suffixFuel,after,suffixTrace,afterReady,empty,suffixBound⟩ := ih next nextReady nextLength
          refine ⟨prefixFuel + suffixFuel,after,?_,afterReady,empty,?_⟩
          · rw [driver_fuel_composes,prefixTrace,Option.bind_some]
            exact suffixTrace
          · omega

theorem actual_finish_is_total_from_admitted_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (before : State size) (valid : Ready cfg before retained) (defaultCode : cfg.callback = [.observe,.clear,.finish]) :
    ∃ after, finish cfg before = some after ∧ Ready cfg after retained ∧ after.context.releases = [] := by
  obtain ⟨fuel,after,trace,ready,empty,bound⟩ := finite_ready_drain_exists_with_five_steps_per_holder
    cfg before.context.releases.length before valid defaultCode rfl
  let available := (before.context.releases.length + 1) * (cfg.callback.length + 3)
  have codeLength : cfg.callback.length = 3 := by rw [defaultCode]; rfl
  have enough : fuel ≤ available := by dsimp only [available]; rw [codeLength]; omega
  have quiet : (Execution.ready after).quiescent = some after :=
    (inactive_ready_cleanup_is_guest_quiescent_exactly_when_its_queue_is_empty cfg after ready).mpr empty
  have idle : drive cfg (available - fuel) (.ready after) = some (.ready after) :=
    driver_is_idle_after_quiescence cfg _ _ (by rw [quiet]; rfl)
  have fullTrace : drive cfg available (.ready before) = some (.ready after) := by
    have same : fuel + (available - fuel) = available := by omega
    rw [← same,driver_fuel_composes,trace,Option.bind_some]
    exact idle
  refine ⟨after,?_,ready,empty⟩
  change (drive cfg available (.ready before)).bind Execution.quiescent = some after
  rw [fullTrace,Option.bind_some]
  exact quiet

end PerlLocal.StructuralArrayCleanupTotality
