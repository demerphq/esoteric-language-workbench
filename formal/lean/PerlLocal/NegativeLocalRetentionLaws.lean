import PerlLocal.NegativeLocalRetention
import PerlLocal.StructuralArrayTaskFraming

namespace PerlLocal.NegativeLocalRetentionLaws
open NegativeLocalRetention StructuralArrayLifetimeLaws MixedLifetimeFinalizationLaws

theorem actual_underflow_identifies_the_captured_negative_head
    (context : StructuralArrayLifetime.Context) (previous : Nat) (rest : List MixedLifetime.Frame)
    (selected : underflow context = some (previous,rest)) :
    ∃ target distance, context.pending = .array target (.fromEnd distance) previous :: rest ∧
      target = context.object ∧ 0 < distance ∧ context.cells.length < distance := by
  cases pending : context.pending with
  | nil => simp only [underflow,pending] at selected; cases selected
  | cons frame tail =>
      cases frame with
      | hash old => simp only [underflow,pending] at selected; cases selected
      | array target selector old =>
          cases selector with
          | fromStart index => simp only [underflow,pending] at selected; cases selected
          | fromEnd distance =>
              simp only [underflow,pending] at selected
              split at selected
              · rename_i admitted
                cases selected
                exact ⟨target,distance,rfl,admitted⟩
              · cases selected

theorem moving_the_saved_scalar_to_the_carrier_preserves_every_holder_occurrence
    (before : State) (context : StructuralArrayLifetime.Context) (previous : Nat)
    (rest : List MixedLifetime.Frame) (outer : before.outer = some context)
    (selected : underflow context = some (previous,rest)) (cell : Nat) :
    OwnershipCounters.occurrences cell
      (roots { before with outer := some { context with pending := rest },retained := previous :: before.retained }) =
      OwnershipCounters.occurrences cell (roots before) := by
  obtain ⟨target,distance,head,_⟩ := actual_underflow_identifies_the_captured_negative_head context previous rest selected
  simp only [roots,outer,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    StructuralArrayLifetime.Context.roots,head,List.map_cons,MixedLifetime.Frame.cell,
    CounterRelease.occurrences_append,OwnershipCounters.occurrences]
  omega

theorem transferring_one_underflowed_frame_preserves_full_validity
    (cfg : StructuralArrayLifetime.Config) (before : State) (context : StructuralArrayLifetime.Context)
    (previous : Nat) (rest : List MixedLifetime.Frame) (valid : Valid cfg before)
    (outer : before.outer = some context) (selected : underflow context = some (previous,rest)) :
    Valid cfg { before with outer := some { context with pending := rest },retained := previous :: before.retained } := by
  obtain ⟨target,distance,head,_⟩ := actual_underflow_identifies_the_captured_negative_head context previous rest selected
  have layout := valid.layouts context outer
  refine ⟨⟨?_,valid.ownership.occupied,valid.ownership.objects,valid.ownership.live,valid.ownership.canonical⟩,
    valid.domain,valid.native,valid.alignment,valid.inactive,valid.registered,valid.history,valid.publication,?_,valid.observerBounded⟩
  · intro cell
    rw [CounterRelease.occurrences_append,moving_the_saved_scalar_to_the_carrier_preserves_every_holder_occurrence
      before context previous rest outer selected,← CounterRelease.occurrences_append]
    exact valid.ownership.counted cell
  · intro current same
    have currentEq : { context with pending := rest } = current := Option.some.inj same
    subst current
    refine ⟨layout.distinct,layout.retained,?_,?_,layout.observerBounded⟩
    · have frames := layout.frames
      rw [head] at frames
      exact ((Bool.and_eq_true _ _).mp frames).2
    · apply List.all_eq_true.mpr
      intro cell member
      have prior : cell ∈ context.roots := by
        have nonzero : OwnershipCounters.occurrences cell
            ({ context with pending := rest } : StructuralArrayLifetime.Context).roots ≠ 0 := by
          intro zero
          exact (OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero member
        have balance : OwnershipCounters.occurrences cell context.roots =
            OwnershipCounters.occurrences cell ({ context with pending := rest } : StructuralArrayLifetime.Context).roots +
              if cell = previous then 1 else 0 := by
          simp only [StructuralArrayLifetime.Context.roots,head,List.map_cons,MixedLifetime.Frame.cell,
            CounterRelease.occurrences_append,OwnershipCounters.occurrences]
          omega
        apply OwnershipCounters.positive_occurrences_witness_membership
        omega
      exact List.all_eq_true.mp layout.separated cell prior

theorem observed_policy_pops_only_the_actual_head_and_keeps_the_entire_runtime
    (cfg : StructuralArrayLifetime.Config) (before : State) (context : StructuralArrayLifetime.Context)
    (previous : Nat) (rest : List MixedLifetime.Frame) (outer : before.outer = some context)
    (available : StructuralArrayLifetime.available { context,runtime := before.runtime } = true)
    (selected : underflow context = some (previous,rest)) :
    NegativeLocalRetention.leave cfg .observed544 before = some
      { before with outer := some { context with pending := rest },retained := previous :: before.retained } := by
  simp only [NegativeLocalRetention.leave,outer,Bind.bind,Option.bind_some,available,↓reduceIte,selected]

theorem unsupported_policy_keeps_underflow_explicitly_unsupported
    (cfg : StructuralArrayLifetime.Config) (before : State) (context : StructuralArrayLifetime.Context)
    (previous : Nat) (rest : List MixedLifetime.Frame) (outer : before.outer = some context)
    (available : StructuralArrayLifetime.available { context,runtime := before.runtime } = true)
    (selected : underflow context = some (previous,rest)) :
    NegativeLocalRetention.leave cfg .unsupported before = none := by
  simp only [NegativeLocalRetention.leave,outer,Bind.bind,Option.bind_some,available,↓reduceIte,selected]

theorem an_admitted_structural_source_initializes_the_carrier_boundary
    (cfg : StructuralArrayLifetime.Config) (before : StructuralArrayLifetime.State)
    (valid : StructuralArrayExecutionInvariant.Ready cfg before) : Valid cfg (fromStructural before) := by
  refine ⟨?_,valid.domain,valid.native,valid.alignment,valid.inactive,valid.registered,valid.history,valid.publication,?_,rfl⟩
  · simpa only [roots,fromStructural,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append] using valid.ownership
  · intro context same
    have current : before.context = context := Option.some.inj same
    subst context
    exact valid.layout

theorem actual_outer_context_recovers_the_existing_focused_ready_boundary
    (cfg : StructuralArrayLifetime.Config) (before : State) (context : StructuralArrayLifetime.Context)
    (valid : Valid cfg before) (outer : before.outer = some context) :
    StructuralArrayExecutionInvariant.Ready cfg { context,runtime := before.runtime } before.retained := by
  refine ⟨?_,valid.domain,valid.native,valid.alignment,valid.inactive,valid.registered,valid.history,valid.publication,valid.layouts context outer⟩
  simpa only [roots,outer,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] using valid.ownership

theorem committing_existing_ready_with_a_monotone_arena_preserves_the_carrier_boundary
    (cfg : StructuralArrayLifetime.Config) (before : State) (after : StructuralArrayLifetime.State)
    (valid : Valid cfg before) (ready : StructuralArrayExecutionInvariant.Ready cfg after before.retained)
    (length : before.runtime.memory.cells.length ≤ after.runtime.memory.cells.length) : Valid cfg (commit before after) := by
  refine ⟨?_,ready.domain,ready.native,ready.alignment,ready.inactive,ready.registered,ready.history,ready.publication,?_,?_⟩
  · simpa only [roots,commit,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] using ready.ownership
  · intro context same
    have current : after.context = context := Option.some.inj same
    subst context
    exact ready.layout
  · change (match before.scalarObserver with
      | none => true | some cell => decide (cell < after.runtime.memory.cells.length)) = true
    cases observed : before.scalarObserver with
    | none => rfl
    | some cell =>
        have bounded := valid.observerBounded
        rw [observed] at bounded
        have old : cell < before.runtime.memory.cells.length := of_decide_eq_true bounded
        change decide (cell < after.runtime.memory.cells.length) = true
        exact decide_eq_true (Nat.lt_of_lt_of_le old length)

theorem forgetting_an_empty_outer_access_context_preserves_the_owning_carrier
    (cfg : StructuralArrayLifetime.Config) (before after : State) (valid : Valid cfg before)
    (completed : forgetEmptyOuter before = some after) :
    Valid cfg after ∧ after.retained = before.retained ∧ after.runtime = before.runtime ∧ after.scalarObserver = before.scalarObserver := by
  simp only [forgetEmptyOuter,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨context,outer,completed⟩ := completed
  split at completed
  · rename_i empty
    cases completed
    have sameRoots : roots { before with outer := none } = roots before := by
      simp only [roots,outer,Option.toList_none,Option.toList_some,List.flatMap_nil,List.flatMap_cons,
        List.append_nil,StructuralArrayLifetime.Context.roots,empty.1,empty.2.1,empty.2.2.1,
        List.filterMap_nil,List.map_nil,List.nil_append]
    refine ⟨⟨?_,valid.domain,valid.native,valid.alignment,valid.inactive,valid.registered,valid.history,valid.publication,?_,valid.observerBounded⟩,rfl,rfl,rfl⟩
    · rw [sameRoots]; exact valid.ownership
    · intro _ impossible; cases impossible
  · cases completed

theorem selecting_an_actual_scalar_weak_observer_preserves_full_validity
    (cfg : StructuralArrayLifetime.Config) (index : Nat) (before after : State)
    (valid : Valid cfg before) (completed : NegativeLocalRetention.observeScalar index before = some after) : Valid cfg after := by
  simp only [NegativeLocalRetention.observeScalar,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨context,_outer,selected,_position,completed⟩ := completed
  cases selected with
  | none => cases completed
  | some cell =>
      simp only [Option.bind_eq_some_iff] at completed
      obtain ⟨value,loaded,same⟩ := completed
      cases same
      exact ⟨valid.ownership,valid.domain,valid.native,valid.alignment,valid.inactive,valid.registered,
        valid.history,valid.publication,valid.layouts,decide_eq_true (CellOwners.occupied_location_is_within_table _ cell value loaded)⟩

theorem ordinary_resolved_structural_leave_keeps_the_runtime
    (cfg : StructuralArrayLifetime.Config) (before after : StructuralArrayLifetime.State)
    (completed : StructuralArrayLifetime.leave cfg before = some after) : after.runtime = before.runtime := by
  unfold StructuralArrayLifetime.leave at completed
  split at completed
  · cases pending : before.context.pending with
    | nil => simp only [pending] at completed; cases completed
    | cons frame rest =>
        cases frame with
        | hash previous => simp only [pending] at completed; cases completed
        | array target selector previous =>
            simp only [pending] at completed
            split at completed
            · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
              obtain ⟨index,_resolved,same⟩ := completed
              cases same; rfl
            · cases completed
  · cases completed

theorem every_successful_policy_leave_preserves_full_validity_and_an_outer_context
    (cfg : StructuralArrayLifetime.Config) (policy : Policy) (before after : State)
    (valid : Valid cfg before) (completed : NegativeLocalRetention.leave cfg policy before = some after) :
    Valid cfg after ∧ ∃ context, after.outer = some context := by
  simp only [NegativeLocalRetention.leave,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨context,outer,completed⟩ := completed
  split at completed
  · cases selected : underflow context with
    | none =>
        simp only [selected,Option.map_eq_some_iff] at completed
        obtain ⟨published,publication,same⟩ := completed
        cases same
        have ready := StructuralArrayGuestPublication.actual_resolved_leave_publishes_ready cfg
          { context,runtime := before.runtime } published
          (actual_outer_context_recovers_the_existing_focused_ready_boundary cfg before context valid outer) publication
        have sameRuntime := ordinary_resolved_structural_leave_keeps_the_runtime cfg _ published publication
        refine ⟨committing_existing_ready_with_a_monotone_arena_preserves_the_carrier_boundary cfg before published valid ready ?_,published.context,rfl⟩
        rw [sameRuntime]
        exact Nat.le_refl _
    | some pair =>
        obtain ⟨previous,rest⟩ := pair
        simp only [selected] at completed
        cases policy with
        | unsupported => cases completed
        | observed544 =>
            cases completed
            exact ⟨transferring_one_underflowed_frame_preserves_full_validity cfg before context previous rest valid outer selected,_,rfl⟩
  · cases completed

theorem current_cleanup_is_total_from_the_admitted_carrier_boundary
    (cfg : StructuralArrayLifetime.Config) (before : State) (context : StructuralArrayLifetime.Context)
    (valid : Valid cfg before) (outer : before.outer = some context)
    (defaultCode : cfg.callback = [.observe,.clear,.finish]) :
    ∃ after, finishCurrent cfg before = some after ∧ Valid cfg after ∧
      ∃ current, after.outer = some current ∧ current.releases = [] := by
  let source : StructuralArrayLifetime.State := { context,runtime := before.runtime }
  have ready := actual_outer_context_recovers_the_existing_focused_ready_boundary cfg before context valid outer
  obtain ⟨finished,completed,post,empty,footprint⟩ :=
    StructuralArrayTaskFraming.admitted_ready_drain_is_total_with_fixed_peer_roots_and_releasing_task
      cfg source ready defaultCode
  refine ⟨commit before finished,?_,committing_existing_ready_with_a_monotone_arena_preserves_the_carrier_boundary
    cfg before finished valid post footprint.length,finished.context,rfl,empty⟩
  simp only [finishCurrent,outer,Bind.bind,Option.bind_some]
  rw [completed]
  rfl

theorem admitted_policy_leave_has_total_valid_cleanup
    (cfg : StructuralArrayLifetime.Config) (policy : Policy) (before published : State)
    (valid : Valid cfg before) (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (publication : NegativeLocalRetention.leave cfg policy before = some published) :
    ∃ after, leaveAndDrain cfg policy before = some after ∧ Valid cfg after ∧
      ∃ context, after.outer = some context ∧ context.releases = [] := by
  obtain ⟨post,context,outer⟩ := every_successful_policy_leave_preserves_full_validity_and_an_outer_context
    cfg policy before published valid publication
  obtain ⟨after,completed,ready,quiet⟩ := current_cleanup_is_total_from_the_admitted_carrier_boundary
    cfg published context post outer defaultCode
  refine ⟨after,?_,ready,quiet⟩
  simp only [leaveAndDrain,publication,Option.bind_some,completed]

theorem every_actual_retention_holder_resolves_to_an_occupied_scalar
    (cfg : StructuralArrayLifetime.Config) (state : State) (valid : Valid cfg state)
    (cell : Nat) (retained : cell ∈ state.retained) :
    ∃ value, CellOwners.lookup state.runtime.memory.cells cell = some value := by
  have member : cell ∈ roots state ++ MixedLifetimeFinalization.roots state.runtime :=
    List.mem_append_left _ (List.mem_append_left _ retained)
  have nonzero : OwnershipCounters.occurrences cell (roots state ++ MixedLifetimeFinalization.roots state.runtime) ≠ 0 := by
    intro zero
    exact (OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero member
  have positive : 0 < OwnershipCounters.get cfg.child.keys state.runtime.memory.holders cell := by
    rw [valid.ownership.counted]
    omega
  have occupied := (valid.ownership.occupied cell).trans (decide_eq_true positive)
  cases loaded : CellOwners.lookup state.runtime.memory.cells cell with
  | none => rw [loaded] at occupied; cases occupied
  | some value => exact ⟨value,rfl⟩

theorem retained_scalar_weak_identity_survives_without_an_outer_access_context
    (cfg : StructuralArrayLifetime.Config) (state : State) (valid : Valid cfg state)
    (cell : Nat) (observer : state.scalarObserver = some cell) (retained : cell ∈ state.retained) :
    scalarAlive state = true := by
  obtain ⟨value,loaded⟩ := every_actual_retention_holder_resolves_to_an_occupied_scalar cfg state valid cell retained
  simp only [scalarAlive,observer,loaded,Option.isSome_some]

theorem every_guest_scope_exit_uses_the_selected_underflow_policy
    (cfg : StructuralArrayLifetime.Config) (policy : Policy) (before : State) :
    NegativeLocalRetention.executeAndDrain cfg policy .leave before = leaveAndDrain cfg policy before := rfl

theorem admitted_nonexit_guest_publication_has_total_carrier_cleanup
    (cfg : StructuralArrayLifetime.Config) (policy : Policy) (command : StructuralArrayGuestPublication.Command)
    (before : State) (context : StructuralArrayLifetime.Context) (published : StructuralArrayLifetime.State)
    (valid : Valid cfg before) (outer : before.outer = some context)
    (nonexit : command ≠ .leave) (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (publication : StructuralArrayGuestPublication.executeGuest cfg command { context,runtime := before.runtime } = some published)
    (length : before.runtime.memory.cells.length ≤ published.runtime.memory.cells.length) :
    ∃ after, NegativeLocalRetention.executeAndDrain cfg policy command before = some after ∧
      Valid cfg after ∧ ∃ current, after.outer = some current ∧ current.releases = [] := by
  let source : StructuralArrayLifetime.State := { context,runtime := before.runtime }
  have ready := actual_outer_context_recovers_the_existing_focused_ready_boundary cfg before context valid outer
  have post := StructuralArrayGuestPublication.every_successful_guest_publication_preserves_ready
    cfg command source published ready publication
  obtain ⟨finished,completed,finishedReady,empty,footprint⟩ :=
    StructuralArrayTaskFraming.admitted_ready_drain_is_total_with_fixed_peer_roots_and_releasing_task
      cfg published post defaultCode
  have body : StructuralArrayGuestPublication.executeAndDrain cfg command source = some finished := by
    simp only [StructuralArrayGuestPublication.executeAndDrain,source,publication,Option.bind_some,completed]
  dsimp only [source] at body
  refine ⟨commit before finished,?_,committing_existing_ready_with_a_monotone_arena_preserves_the_carrier_boundary
    cfg before finished valid finishedReady (Nat.le_trans length footprint.length),finished.context,rfl,empty⟩
  cases command <;> first
    | exact False.elim (nonexit rfl)
    | simp only [NegativeLocalRetention.executeAndDrain,outer,Bind.bind,Option.bind_some,body]

end PerlLocal.NegativeLocalRetentionLaws
