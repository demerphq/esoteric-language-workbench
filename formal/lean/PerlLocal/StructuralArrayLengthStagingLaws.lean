import PerlLocal.StructuralArrayLengthStaging
import PerlLocal.StructuralArrayGuestPublication

namespace PerlLocal.StructuralArrayLengthStagingLaws
open StructuralArrayLengthStaging StructuralArrayLifetimeLaws

theorem physical_markers_count_only_actual_occupied_positions (cells : List (Option Nat)) :
    (prefixMarkers cells).length = (cells.filterMap id).length := by
  induction cells with
  | nil => rfl
  | cons head rest ih => cases head <;> simp only [prefixMarkers,List.filterMap_cons,id,List.length_cons,ih]

theorem every_nonfinal_physical_prefix_contributes_only_old_length_markers
    (front suffix : List (Option Nat)) (nonempty : suffix ≠ []) :
    prefixMarkers (front ++ suffix) =
      List.replicate (front.filterMap id).length false ++ prefixMarkers suffix := by
  induction front with
  | nil => rfl
  | cons head rest ih =>
      have notEmpty : (rest ++ suffix).isEmpty = false := by
        cases rest with
        | cons _ _ => rfl
        | nil =>
            cases suffix with
            | nil => exact False.elim (nonempty rfl)
            | cons _ _ => rfl
      cases head <;> simp only [List.cons_append,prefixMarkers,notEmpty,ih,
        List.filterMap_cons,id,List.length_cons,List.replicate_succ]

theorem only_an_occupied_final_physical_position_gets_the_new_length_marker
    (front : List (Option Nat)) (cell : Nat) :
    prefixMarkers (front ++ [some cell]) = List.replicate (front.filterMap id).length false ++ [true] ∧
      prefixMarkers (front ++ [none]) = List.replicate (front.filterMap id).length false := by
  constructor
  · exact every_nonfinal_physical_prefix_contributes_only_old_length_markers front [some cell] (by intro impossible; cases impossible)
  · have marked := every_nonfinal_physical_prefix_contributes_only_old_length_markers front [none] (by intro impossible; cases impossible)
    simpa only [prefixMarkers,List.append_nil] using marked

theorem successful_publication_derives_marker_alignment
    (cfg : StructuralArrayLifetime.Config) (operation : Operation)
    (before : StructuralArrayLifetime.State) (after : State)
    (completed : StructuralArrayLengthStaging.publish cfg operation before = some after) : Marked after := by
  cases operation with
  | clear =>
      simp only [StructuralArrayLengthStaging.publish,Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨published,cleared,same⟩ := completed
      cases same
      unfold StructuralArrayLifetime.clear at cleared
      split at cleared
      · cases cleared
        change (List.replicate _ false).length = _
        rw [List.length_replicate]
        simp only [List.filterMap_reverse,contextOf,List.length_reverse]
      · cases cleared
  | «prefix» count =>
      simp only [StructuralArrayLengthStaging.publish,Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨published,spliced,same⟩ := completed
      cases same
      unfold StructuralArrayLifetime.splicePrefix at spliced
      split at spliced
      · cases spliced
        exact physical_markers_count_only_actual_occupied_positions _
      · cases spliced

theorem every_successful_staged_step_projects_to_the_existing_executor
    (cfg : StructuralArrayLifetime.Config) (before after : State)
    (completed : StructuralArrayLengthStaging.step cfg before = some after) :
    StructuralArrayLifetime.step cfg before.execution = some after.execution := by
  cases execution : before.execution with
  | ready state =>
      cases markers : before.plan.pending with
      | nil => simp only [StructuralArrayLengthStaging.step,execution,markers] at completed; cases completed
      | cons marker rest =>
          simp only [StructuralArrayLengthStaging.step,execution,markers,Bind.bind,Option.bind_eq_some_iff] at completed
          obtain ⟨next,stepped,same⟩ := completed
          cases next <;> cases same <;> exact stepped
  | callback context cursor =>
      simp only [StructuralArrayLengthStaging.step,execution,Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨next,stepped,same⟩ := completed
      cases same
      exact stepped

theorem every_actual_step_lifts_with_the_same_queue_markers
    (cfg : StructuralArrayLifetime.Config) (before : State) (next : StructuralArrayLifetime.Execution)
    (marked : Marked before) (completed : StructuralArrayLifetime.step cfg before.execution = some next) :
    ∃ after, StructuralArrayLengthStaging.step cfg before = some after ∧ after.execution = next ∧ Marked after := by
  cases execution : before.execution with
  | ready state =>
      rw [execution] at completed
      cases queued : state.context.releases with
      | nil => simp only [execution,StructuralArrayLifetime.step,queued] at completed; cases completed
      | cons head tail =>
          have lengths : before.plan.pending.length = tail.length + 1 := by
            simpa only [Marked,execution,contextOf,queued,List.length_cons] using marked
          have context := actual_dequeue_keeps_the_exact_untouched_tail cfg state head tail next queued
            (by simpa only [execution] using completed)
          cases markers : before.plan.pending with
          | nil =>
              have impossible : False := by simp only [markers,List.length_nil] at lengths; omega
              exact False.elim impossible
          | cons marker rest =>
              have length : rest.length = tail.length := by
                simp only [markers,List.length_cons] at lengths
                omega
              let staged : State := { before with execution := next,plan := { before.plan with pending := rest,currentNew := marker } }
              have aligned : Marked staged := by change rest.length = (contextOf next).releases.length; rw [context]; exact length
              cases next with
              | ready state =>
                  refine ⟨staged,?_,rfl,aligned⟩
                  simp only [StructuralArrayLengthStaging.step,execution,markers,Bind.bind,completed,Option.bind_some]
                  rfl
              | callback context cursor =>
                  refine ⟨{ staged with entries := before.entries ++ [visibleLength staged] },?_,rfl,aligned⟩
                  simp only [StructuralArrayLengthStaging.step,execution,markers,Bind.bind,completed,Option.bind_some]
                  rfl
  | callback context cursor =>
      rw [execution] at completed
      let after : State := { before with execution := next }
      refine ⟨after,?_,rfl,?_⟩
      · simp only [StructuralArrayLengthStaging.step,execution,Bind.bind,completed,Option.bind_some]
        rfl
      · change before.plan.pending.length = (contextOf next).releases.length
        rw [every_child_tick_or_return_keeps_the_entire_outer_context cfg context cursor next
          (by simpa only [execution] using completed)]
        simpa only [Marked,execution,contextOf] using marked

theorem successful_staged_steps_preserve_the_full_existing_execution_invariant
    {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before after : State)
    (valid : StructuralArrayExecutionInvariant.Valid cfg before.execution retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : StructuralArrayLengthStaging.step cfg before = some after) :
    StructuralArrayExecutionInvariant.Valid cfg after.execution retained :=
  StructuralArrayExecutionPreservation.actual_default_cleanup_step_preserves_the_full_execution_invariant
    cfg before.execution after.execution valid defaultCode
    (every_successful_staged_step_projects_to_the_existing_executor cfg before after completed)

theorem every_actual_driver_prefix_lifts_with_the_same_runtime_steps
    (cfg : StructuralArrayLifetime.Config) (fuel : Nat) (before : State)
    (next : StructuralArrayLifetime.Execution) (marked : Marked before)
    (completed : StructuralArrayLifetime.drive cfg fuel before.execution = some next) :
    ∃ after, StructuralArrayLengthStaging.drive cfg fuel before = some after ∧
      after.execution = next ∧ Marked after := by
  induction fuel generalizing before with
  | zero => cases completed; exact ⟨before,rfl,rfl,marked⟩
  | succ fuel ih =>
      simp only [StructuralArrayLifetime.drive] at completed
      split at completed
      · rename_i quiet
        cases completed
        refine ⟨{ before with plan := { before.plan with completed := true } },?_,rfl,marked⟩
        simp only [StructuralArrayLengthStaging.drive,quiet,↓reduceIte]
      · rename_i notQuiet
        simp only [Option.bind_eq_some_iff] at completed
        obtain ⟨middle,stepped,rest⟩ := completed
        obtain ⟨staged,lifted,projection,aligned⟩ := every_actual_step_lifts_with_the_same_queue_markers cfg before middle marked stepped
        obtain ⟨after,driven,projectionAfter,markedAfter⟩ := ih staged aligned (by simpa only [projection] using rest)
        refine ⟨after,?_,projectionAfter,markedAfter⟩
        simp only [StructuralArrayLengthStaging.drive,notQuiet,↓reduceIte,lifted,Option.bind_some]
        exact driven

theorem an_existing_callback_keeps_its_length_marker_and_prior_entry_samples
    (cfg : StructuralArrayLifetime.Config) (before after : State)
    (context : StructuralArrayLifetime.Context) (cursor : MixedLifetimeCallbackCursor.Cursor 1)
    (callback : before.execution = .callback context cursor)
    (completed : StructuralArrayLengthStaging.step cfg before = some after) :
    after.plan = before.plan ∧ after.entries = before.entries ∧ visibleLength after = visibleLength before := by
  have actual := every_successful_staged_step_projects_to_the_existing_executor cfg before after completed
  have shape := every_cleanup_step_keeps_the_published_shape_and_restoration_stack cfg before.execution after.execution actual
  simp only [StructuralArrayLengthStaging.step,callback,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨next,_stepped,same⟩ := completed
  cases same
  refine ⟨rfl,rfl,?_⟩
  simp only [visibleLength,shape.1]

theorem completed_mutation_exposes_the_ordinary_current_length (state : State)
    (completed : state.plan.completed = true) : visibleLength state = (contextOf state.execution).cells.length := by
  simp only [visibleLength,completed,Bool.true_or,↓reduceIte]

theorem actual_callback_entry_samples_its_current_release_marker
    (cfg : StructuralArrayLifetime.Config) (before after : State)
    (source : StructuralArrayLifetime.State) (context : StructuralArrayLifetime.Context)
    (cursor : MixedLifetimeCallbackCursor.Cursor 1) (ready : before.execution = .ready source)
    (entered : after.execution = .callback context cursor)
    (completed : StructuralArrayLengthStaging.step cfg before = some after) :
    after.entries = before.entries ++ [visibleLength after] := by
  cases markers : before.plan.pending with
  | nil => simp only [StructuralArrayLengthStaging.step,ready,markers] at completed; cases completed
  | cons marker rest =>
      simp only [StructuralArrayLengthStaging.step,ready,markers,Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨next,_actual,same⟩ := completed
      cases next with
      | ready state => cases same; cases entered
      | callback context cursor => cases same; rfl

theorem suspension_keeps_length_metadata_and_entry_samples (state : State) :
    (pause state).plan = state.plan ∧ (StructuralArrayLengthStaging.resume state).plan = state.plan ∧
      (pause state).entries = state.entries ∧ (StructuralArrayLengthStaging.resume state).entries = state.entries ∧
      visibleLength (pause state) = visibleLength state ∧ visibleLength (StructuralArrayLengthStaging.resume state) = visibleLength state := by
  cases execution : state.execution <;>
    simp [pause,StructuralArrayLengthStaging.resume,execution,visibleLength,contextOf]

theorem successful_staged_finish_has_a_quiescent_completed_execution
    (cfg : StructuralArrayLifetime.Config) (before after : State)
    (completed : StructuralArrayLengthStaging.finish cfg before = some after) :
    after.execution.quiescent.isSome = true ∧ after.plan.completed = true := by
  simp only [StructuralArrayLengthStaging.finish,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨driven,_prefix,raw,quiet,same⟩ := completed
  cases same
  exact ⟨by rw [quiet]; rfl,rfl⟩

theorem a_trailing_hole_is_not_a_final_occupied_release_marker (cell : Nat) :
    prefixMarkers [some cell,none] = [false] ∧ prefixMarkers [none,some cell] = [true] := ⟨rfl,rfl⟩

theorem duplicate_scalar_identity_does_not_collapse_physical_markers (cell : Nat) :
    prefixMarkers [some cell,some cell] = [false,true] := rfl

theorem successful_publication_establishes_the_existing_ready_boundary
    {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (operation : Operation)
    (before : StructuralArrayLifetime.State) (after : State)
    (valid : StructuralArrayExecutionInvariant.Ready cfg before retained)
    (completed : StructuralArrayLengthStaging.publish cfg operation before = some after) :
    ∃ published, after.execution = .ready published ∧ StructuralArrayExecutionInvariant.Ready cfg published retained := by
  cases operation with
  | clear =>
      simp only [StructuralArrayLengthStaging.publish,Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨published,cleared,same⟩ := completed
      cases same
      exact ⟨published,rfl,StructuralArrayGuestPublication.actual_clear_publishes_ready cfg before published valid cleared⟩
  | «prefix» count =>
      simp only [StructuralArrayLengthStaging.publish,Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨published,spliced,same⟩ := completed
      cases same
      exact ⟨published,rfl,StructuralArrayGuestPublication.actual_prefix_splice_publishes_ready cfg before published count valid spliced⟩

theorem admitted_publication_has_total_staged_cleanup_on_the_actual_runtime
    {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (operation : Operation)
    (before : StructuralArrayLifetime.State) (published : State)
    (valid : StructuralArrayExecutionInvariant.Ready cfg before retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (publication : StructuralArrayLengthStaging.publish cfg operation before = some published) :
    ∃ after, StructuralArrayLengthStaging.finish cfg published = some after ∧
      StructuralArrayExecutionInvariant.Valid cfg after.execution retained ∧ Marked after ∧
      after.plan.completed = true ∧ visibleLength after = (contextOf after.execution).cells.length := by
  obtain ⟨raw,projection,ready⟩ := successful_publication_establishes_the_existing_ready_boundary
    cfg operation before published valid publication
  have marked := successful_publication_derives_marker_alignment cfg operation before published publication
  obtain ⟨finished,completed,finishedReady,_empty⟩ := StructuralArrayCleanupTotality.actual_finish_is_total_from_admitted_ready
    cfg raw ready defaultCode
  simp only [StructuralArrayLifetime.finish,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨execution,driven,quiet⟩ := completed
  obtain ⟨staged,lifted,same,aligned⟩ := every_actual_driver_prefix_lifts_with_the_same_runtime_steps
    cfg _ published execution marked (by simpa only [projection] using driven)
  have executionReady : execution = .ready finished := by
    cases execution with
    | callback _ _ => cases quiet
    | ready state =>
        simp only [StructuralArrayLifetime.Execution.quiescent] at quiet
        split at quiet
        · cases quiet
        · cases quiet; rfl
  let after : State := { staged with plan := { staged.plan with completed := true } }
  refine ⟨after,?_,?_,aligned,rfl,completed_mutation_exposes_the_ordinary_current_length after rfl⟩
  · simp only [StructuralArrayLengthStaging.finish,projection,contextOf,Bind.bind,lifted,Option.bind_some,same,quiet]
    simp only [after,same]
  · change StructuralArrayExecutionInvariant.Valid cfg staged.execution retained
    rw [same,executionReady]
    exact finishedReady

end PerlLocal.StructuralArrayLengthStagingLaws
