import PerlLocal.TaskStructuralCleanup

/-! Guest publication establishes the pool cleanup boundary rather than
assuming that cleanup's endpoint is valid. Peer roots remain a pure projection. -/
namespace PerlLocal.TaskStructuralPublication
open TaskStructuralViews TaskStructuralCleanup StructuralArrayLifetime
open StructuralArrayExecutionInvariant StructuralArrayTaskFraming
open MixedLifetimeFinalizationLaws MixedLifetimeCallbackCursor

theorem plain_scalar_text_assignment_preserves_focused_readiness
    {retained : List Nat} (cfg : Config) (before : State size)
    (cell : Nat) (old : WeakSlots.Value) (text : String) (valid : Ready cfg before retained)
    (loaded : CellOwners.lookup before.runtime.memory.cells cell = some old)
    (plain : MixedLifetime.noStrongPayload (some old) = true) :
    Ready cfg { before with runtime := { before.runtime with memory := { before.runtime.memory with
      cells := before.runtime.memory.cells.set cell (some (.text text)) } } } retained := by
  refine ⟨MixedLifetimeCallbackPreservation.framed_replacing_an_actual_plain_payload_with_text_preserves_ownership
    cfg.child (retained ++ before.context.roots) before.runtime cell old text valid.ownership loaded plain,
    MixedLifetimeCallbackDomain.plain_text_assignment_preserves_the_supported_domain
      cfg.child before.runtime cell old text valid.domain loaded,?_,?_,valid.inactive,valid.registered,
    valid.history,valid.publication,?_⟩
  · exact ⟨valid.native.depths,valid.native.targets,valid.native.views⟩
  · have aligned := valid.alignment
    simp only [Aligned,valid.inactive] at aligned ⊢
    exact aligned
  · exact StructuralArrayExecutionPreservation.unchanged_outer_context_preserves_layout_under_reduced_children_and_monotone_arena
      cfg before.context before.runtime _ valid.layout (fun _ member => member)
      (by simp only [List.length_set]; exact Nat.le_refl _)

theorem actual_focused_guest_publication_preserves_ready
    {retained : List Nat} (cfg : Config) (command : TaskStructuralViews.Command)
    (before after : State 2) (valid : Ready cfg before retained)
    (completed : executeFocused cfg command before = some after) : Ready cfg after retained := by
  cases command with
  | localize selector text =>
      exact StructuralArrayGuestPublication.actual_text_local_entry_publishes_ready cfg before after selector text valid completed
  | shift => exact StructuralArrayGuestPublication.actual_shift_publishes_ready cfg before after valid completed
  | leave => exact StructuralArrayGuestPublication.actual_resolved_leave_publishes_ready cfg before after valid completed
  | pop => exact StructuralArrayGuestPublication.actual_pop_publishes_ready cfg before after valid completed
  | push text => exact StructuralArrayGuestPublication.actual_text_push_publishes_ready cfg before after text valid completed
  | observe index => exact StructuralArrayGuestPublication.actual_scalar_observation_publishes_ready cfg before after index valid completed
  | write index text =>
      change writePlain index text before = some after at completed
      unfold writePlain at completed
      split at completed
      · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
        obtain ⟨selected,_position,completed⟩ := completed
        cases selected with
        | none => cases completed
        | some cell =>
            simp only [Option.bind_eq_some_iff] at completed
            obtain ⟨old,loaded,completed⟩ := completed
            split at completed
            · rename_i allowed
              cases completed
              exact plain_scalar_text_assignment_preserves_focused_readiness cfg before cell old text valid loaded allowed.1
            · cases completed
      · cases completed

theorem actual_focused_guest_publication_preserves_task_and_peer_layout
    (cfg : Config) (command : TaskStructuralViews.Command) (before after : State 2)
    (completed : executeFocused cfg command before = some after) : Footprint before.runtime after.runtime := by
  cases command with
  | localize selector text =>
      change enter cfg selector text before = some after at completed
      unfold enter at completed
      split at completed
      · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
        obtain ⟨index,_resolved,selected,_position,completed⟩ := completed
        cases selected with
        | none => cases completed
        | some previous =>
            simp only [Option.bind_eq_some_iff] at completed
            obtain ⟨old,_loaded,memory,freshened,same⟩ := completed
            cases same
            rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication
              cfg.child before.runtime.memory memory (.text text) freshened]
            exact ⟨rfl,by simp only [List.length_append,List.length_singleton]; omega,fun _ member => member⟩
      · cases completed
  | push text =>
      change push cfg text before = some after at completed
      unfold push at completed
      split at completed
      · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
        obtain ⟨memory,freshened,same⟩ := completed
        cases same
        rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication
          cfg.child before.runtime.memory memory (.text text) freshened]
        exact ⟨rfl,by simp only [List.length_append,List.length_singleton]; omega,fun _ member => member⟩
      · cases completed
  | shift =>
      change shift cfg before = some after at completed
      unfold shift at completed
      split at completed
      · cases cells : before.context.cells <;> simp only [cells] at completed <;>
          cases completed <;> exact footprint_is_reflexive _
      · cases completed
  | pop =>
      change pop cfg before = some after at completed
      unfold pop at completed
      split at completed
      · cases removed : removeLast before.context.cells with
        | none => simp only [removed] at completed; cases completed; exact footprint_is_reflexive _
        | some pair =>
            obtain ⟨remaining,last⟩ := pair
            simp only [removed] at completed
            cases completed
            exact footprint_is_reflexive _
      · cases completed
  | leave =>
      change leave cfg before = some after at completed
      unfold leave at completed
      split at completed
      · cases stack : before.context.pending with
        | nil => simp only [stack] at completed; cases completed
        | cons frame rest =>
            cases frame with
            | hash previous => simp only [stack] at completed; cases completed
            | array target selector previous =>
                simp only [stack] at completed
                split at completed
                · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
                  obtain ⟨index,_resolved,same⟩ := completed
                  cases same
                  exact footprint_is_reflexive _
                · cases completed
      · cases completed
  | observe index =>
      change observeScalar index before = some after at completed
      unfold observeScalar at completed
      split at completed
      · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
        obtain ⟨selected,_position,completed⟩ := completed
        cases selected with
        | none => cases completed
        | some cell =>
            simp only [Option.bind_eq_some_iff] at completed
            obtain ⟨old,_loaded,same⟩ := completed
            cases same
            exact footprint_is_reflexive _
      · cases completed
  | write index text =>
      change writePlain index text before = some after at completed
      unfold writePlain at completed
      split at completed
      · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
        obtain ⟨selected,_position,completed⟩ := completed
        cases selected with
        | none => cases completed
        | some cell =>
            simp only [Option.bind_eq_some_iff] at completed
            obtain ⟨old,_loaded,completed⟩ := completed
            split at completed
            · cases completed
              exact ⟨rfl,by simp only [List.length_set]; exact Nat.le_refl _,fun _ member => member⟩
            · cases completed
      · cases completed

theorem successful_guest_publication_establishes_full_pool_readiness
    (cfg : Config) (command : TaskStructuralViews.Command) (before after : Pool)
    (valid : ReadyPool cfg before) (completed : publish cfg command before = some after) :
    ReadyPool cfg after ∧ Owned cfg after ∧ after.runtime.memory.selected = before.runtime.memory.selected := by
  simp only [publish,Option.map_eq_some_iff] at completed
  obtain ⟨focused,executed,same⟩ := completed
  cases same
  have ready := actual_focused_guest_publication_preserves_ready cfg command (focus before) focused valid.focused executed
  have footprint := actual_focused_guest_publication_preserves_task_and_peer_layout cfg command (focus before) focused executed
  have post := actual_focused_publication_recomposes_full_pool_readiness cfg before focused valid ready footprint
  exact ⟨post.1,post.2,footprint.selected⟩

theorem successful_guest_publication_has_total_protected_pool_cleanup
    (cfg : Config) (command : TaskStructuralViews.Command) (before published : Pool)
    (valid : ReadyPool cfg before) (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (publication : publish cfg command before = some published) :
    ∃ after, TaskStructuralViews.executeAndDrain cfg command before = some after ∧
      ReadyPool cfg after ∧ (focus after).context.releases = [] ∧ Owned cfg after ∧
      after.runtime.memory.selected = before.runtime.memory.selected ∧
      (∀ who, who ≠ before.runtime.memory.selected → after.contexts who = before.contexts who) := by
  simp only [publish,Option.map_eq_some_iff] at publication
  obtain ⟨focused,executed,same⟩ := publication
  cases same
  have ready := actual_focused_guest_publication_preserves_ready cfg command (focus before) focused valid.focused executed
  have guestFootprint := actual_focused_guest_publication_preserves_task_and_peer_layout cfg command (focus before) focused executed
  obtain ⟨finished,drained,post,empty,drainFootprint⟩ :=
    StructuralArrayTaskFraming.admitted_ready_drain_is_total_with_fixed_peer_roots_and_releasing_task
      cfg focused ready defaultCode
  have footprint := footprint_is_transitive _ _ _ guestFootprint drainFootprint
  obtain ⟨poolReady,quiet,owned⟩ := actual_protected_drain_recomposes_full_pool_readiness
    cfg before finished valid post empty footprint
  refine ⟨commit before finished,?_,poolReady,quiet,owned,footprint.selected,?_⟩
  · simp only [TaskStructuralViews.executeAndDrain,executed,drained,Bind.bind,Option.bind_some]
  · intro who unselected
    exact TaskStructuralViewLaws.selected_commit_preserves_every_unselected_context before finished who unselected

end PerlLocal.TaskStructuralPublication
