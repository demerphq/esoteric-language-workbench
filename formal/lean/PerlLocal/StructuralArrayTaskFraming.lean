import PerlLocal.StructuralArrayCleanupTotality

/-! One protected drain keeps its releasing task selected. Ambient roots are
fixed structural occurrences; native roots already include every native task.
This is not a protocol for interleaving independent active callbacks. -/
namespace PerlLocal.StructuralArrayTaskFraming
open StructuralArrayLifetime StructuralArrayLifetimeLaws StructuralArrayExecutionInvariant
open StructuralArrayExecutionPreservation StructuralArrayCleanupTotality
open MixedLifetimeFinalizationLaws MixedLifetimeCallbackCursor

def runtimeOf : Execution size → MixedLifetimeFinalization.Runtime size
  | .ready state => state.runtime
  | .callback _ cursor => cursor.runtime

structure Footprint (before after : MixedLifetimeFinalization.Runtime size) : Prop where
  selected : after.memory.selected = before.memory.selected
  length : before.memory.cells.length ≤ after.memory.cells.length
  children : ∀ cell, cell ∈ MixedLifetime.childCells after.memory →
    cell ∈ MixedLifetime.childCells before.memory

theorem footprint_is_reflexive (runtime : MixedLifetimeFinalization.Runtime size) :
    Footprint runtime runtime := ⟨rfl,Nat.le_refl _,fun _ member => member⟩

theorem footprint_is_transitive (first middle last : MixedLifetimeFinalization.Runtime size)
    (earlier : Footprint first middle) (suffix : Footprint middle last) : Footprint first last :=
  ⟨suffix.selected.trans earlier.selected,Nat.le_trans earlier.length suffix.length,
    fun cell member => earlier.children cell (suffix.children cell member)⟩

theorem actual_inactive_queue_release_preserves_task_and_peer_capabilities
    (cfg : StructuralArrayLifetime.Config) (before after : MixedLifetimeFinalization.Runtime size)
    (cell : Nat) (inactive : before.active.isSome = false)
    (completed : MixedLifetimeFinalization.dropCell cfg.child cell before = some after) :
    Footprint before after := by
  unfold MixedLifetimeFinalization.dropCell at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨⟨memory,old⟩,detached,dispatched⟩ := completed
  have control := MixedLifetimeLaws.scalar_detachment_keeps_control
    cfg.child cell before.memory memory old detached
  have length := MixedLifetimeCallbackContext.native_detachment_keeps_arena_length
    cfg.child before.memory memory cell old detached
  let staged : MixedLifetimeFinalization.Runtime size := { before with memory }
  have sameChildren : MixedLifetime.childCells memory = MixedLifetime.childCells before.memory := by
    simp only [MixedLifetime.childCells,control.1,control.2.2.2.1]
  cases old with
  | none =>
      cases dispatched
      exact ⟨control.2.2.2.2.1,Nat.le_of_eq length.symm,fun _ member => sameChildren ▸ member⟩
  | some value =>
      cases active : after.active.isSome with
      | false =>
          obtain ⟨counter,same,_⟩ := dispatch_without_callback_keeps_referent_liveness
            cfg.child staged after value inactive active dispatched
          subst after
          exact ⟨control.2.2.2.2.1,Nat.le_of_eq length.symm,fun _ member => sameChildren ▸ member⟩
      | true =>
          cases value with
          | undef | text _ | weak _ =>
              cases dispatched
              change before.active.isSome = true at active
              rw [inactive] at active
              cases active
          | strong target =>
              obtain ⟨_correct,_one,counter,_released,began⟩ :=
                callback_entry_requires_an_actual_last_owner_decrement
                  cfg.child staged after target inactive active dispatched
              rw [MixedLifetimeFinalizationOwnership.actual_episode_has_the_concrete_ownership_publication
                cfg.child _ after began]
              refine ⟨control.2.2.2.2.1,?_,fun _ member => sameChildren ▸ member⟩
              change before.memory.cells.length ≤ (memory.cells ++ [some (WeakSlots.Value.strong cfg.child.target)]).length
              simp only [List.length_append,List.length_singleton,length]
              omega

theorem actual_mode_registration_preserves_the_memory
    (cfg : StructuralArrayLifetime.Config) (context : StructuralArrayLifetime.Context)
    (runtime : MixedLifetimeFinalization.Runtime size) (after : Execution size)
    (completed : enterRuntime cfg context runtime = some after) :
    (runtimeOf after).memory = runtime.memory := by
  unfold enterRuntime at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨cursor,registered,same⟩ := completed
    cases same
    obtain ⟨shape,_code⟩ := MixedLifetimeCallbackCursor.actual_registration_keeps_the_runtime_and_supplied_code
      runtime cfg.callback cursor registered
    change cursor.runtime.memory = runtime.memory
    rw [shape]
  · cases completed; rfl

theorem actual_default_cleanup_step_preserves_releasing_task_and_peer_layout
    {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (before after : Execution size) (valid : Valid cfg before retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : StructuralArrayLifetime.step cfg before = some after) :
    Footprint (runtimeOf before) (runtimeOf after) := by
  cases before with
  | ready state =>
      cases queued : state.context.releases with
      | nil => simp only [StructuralArrayLifetime.step,queued] at completed; cases completed
      | cons head tail =>
          simp only [StructuralArrayLifetime.step,queued,Bind.bind,Option.bind_eq_some_iff] at completed
          obtain ⟨runtime,released,entered⟩ := completed
          have inactive : state.runtime.active.isSome = false := by rw [valid.inactive]; rfl
          have earlier := actual_inactive_queue_release_preserves_task_and_peer_capabilities
            cfg state.runtime runtime head inactive released
          have same := actual_mode_registration_preserves_the_memory cfg _ runtime after entered
          change Footprint state.runtime (runtimeOf after)
          exact ⟨same ▸ earlier.selected,same ▸ earlier.length,fun cell member => earlier.children cell (same ▸ member)⟩
  | callback context cursor =>
      cases done : cursor.done with
      | true =>
          simp only [StructuralArrayLifetime.step,done,↓reduceIte] at completed
          cases completed
          exact footprint_is_reflexive cursor.runtime
      | false =>
          simp only [StructuralArrayLifetime.step,done,Bool.false_eq_true,↓reduceIte,Option.map_eq_some_iff] at completed
          obtain ⟨next,ticked,same⟩ := completed
          cases same
          have post := actual_default_callback_tick_preserves_storage_roles_and_selected_task
            cfg context cursor next valid defaultCode ticked
          exact ⟨post.2.2,Nat.le_of_eq post.1.symm,post.2.1⟩

theorem actual_default_driver_preserves_releasing_task_and_peer_layout
    {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (fuel : Nat)
    (before after : Execution size) (valid : Valid cfg before retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : drive cfg fuel before = some after) :
    Footprint (runtimeOf before) (runtimeOf after) := by
  induction fuel generalizing before with
  | zero => cases completed; exact footprint_is_reflexive _
  | succ fuel ih =>
      simp only [drive] at completed
      split at completed
      · cases completed; exact footprint_is_reflexive _
      · simp only [Option.bind_eq_some_iff] at completed
        obtain ⟨next,stepped,completed⟩ := completed
        have earlier := actual_default_cleanup_step_preserves_releasing_task_and_peer_layout
          cfg before next valid defaultCode stepped
        have nextValid := actual_default_cleanup_step_preserves_the_full_execution_invariant
          cfg before next valid defaultCode stepped
        exact footprint_is_transitive _ _ _ earlier (ih next nextValid completed)

theorem actual_default_finish_preserves_releasing_task_and_peer_layout
    {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before after : State size)
    (valid : Ready cfg before retained) (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (completed : finish cfg before = some after) : Footprint before.runtime after.runtime := by
  simp only [finish,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨execution,driven,quiet⟩ := completed
  have post := actual_default_driver_preserves_releasing_task_and_peer_layout
    cfg _ (.ready before) execution valid defaultCode driven
  cases execution with
  | callback _ _ => cases quiet
  | ready state =>
      simp only [Execution.quiescent] at quiet
      split at quiet
      · cases quiet
      · cases quiet; exact post

theorem admitted_ready_drain_is_total_with_fixed_peer_roots_and_releasing_task
    {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before : State size)
    (valid : Ready cfg before retained) (defaultCode : cfg.callback = [.observe,.clear,.finish]) :
    ∃ after, finish cfg before = some after ∧ Ready cfg after retained ∧
      after.context.releases = [] ∧ Footprint before.runtime after.runtime := by
  obtain ⟨after,finished,ready,empty⟩ := actual_finish_is_total_from_admitted_ready
    cfg before valid defaultCode
  exact ⟨after,finished,ready,empty,actual_default_finish_preserves_releasing_task_and_peer_layout
    cfg before after valid defaultCode finished⟩

end PerlLocal.StructuralArrayTaskFraming
