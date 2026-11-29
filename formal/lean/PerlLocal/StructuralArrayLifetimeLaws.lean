import PerlLocal.StructuralArrayLifetime

/-! Structural publication precedes cleanup. These laws describe actual
control/root transfers without enumerating a shadow canonical outer array. -/
namespace PerlLocal.StructuralArrayLifetimeLaws
open StructuralArrayLifetime
open MixedLifetimeFinalizationLaws

def contextOf : Execution → Context
  | .ready state => state.context
  | .callback context _ => context

structure AdmittedLayout (cfg : Config) (state : State) : Prop where
  distinct : state.context.object ≠ cfg.child.target
  retained : 0 < state.context.aliases
  frames : state.context.pending.all (fun frame => match frame with
    | .array target _ _ => decide (target = state.context.object)
    | .hash _ => false) = true
  separated : state.context.roots.all (fun outer => (MixedLifetime.childCells state.runtime.memory).all
    (fun child => decide (outer ≠ child))) = true
  observerBounded : (match state.context.scalarObserver with
    | none => true
    | some cell => decide (cell < state.runtime.memory.cells.length)) = true

theorem actual_outer_holdings_resolve_in_the_same_shared_arena (cfg : Config) (state : State)
    (ownership : FramedOwnership cfg.child state.context.roots state.runtime)
    (cell : Nat) (member : cell ∈ state.context.roots) :
    ∃ value, CellOwners.lookup state.runtime.memory.cells cell = some value := by
  have nonzero : OwnershipCounters.occurrences cell
      (state.context.roots ++ MixedLifetimeFinalization.roots state.runtime) ≠ 0 := by
    intro zero
    exact (OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero (List.mem_append.mpr (Or.inl member))
  have positive : 0 < OwnershipCounters.get cfg.child.keys state.runtime.memory.holders cell := by
    rw [ownership.counted]; omega
  have occupied := (ownership.occupied cell).trans (decide_eq_true positive)
  cases loaded : CellOwners.lookup state.runtime.memory.cells cell with
  | none => rw [loaded] at occupied; cases occupied
  | some value => exact ⟨value,rfl⟩

theorem outer_aliases_preserve_the_same_positional_inventory_and_child_heap (state : State) :
    (aliasOuter state).context.roots = state.context.roots ∧
      (aliasOuter state).runtime = state.runtime ∧
      (aliasOuter state).context.object = state.context.object := ⟨rfl,rfl,rfl⟩

theorem weak_scalar_observation_selects_a_real_slot_without_acquiring_ownership (index : Nat)
    (before after : State) (completed : observeScalar index before = some after) :
    ∃ cell, ArrayLocal.getAt before.context.cells index = some (some cell) ∧
      after.context.scalarObserver = some cell ∧ after.runtime = before.runtime ∧
      after.context.roots = before.context.roots := by
  unfold observeScalar at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    rcases completed with ⟨selected,position,completed⟩
    cases selected with
    | none => cases completed
    | some cell =>
        simp only [Option.bind_eq_some_iff] at completed
        rcases completed with ⟨value,loaded,same⟩
        cases same
        exact ⟨cell,position,rfl,rfl,rfl⟩
  · cases completed

theorem outer_aliases_preserve_relative_ownership (cfg : Config) (state : State)
    (ownership : FramedOwnership cfg.child state.context.roots state.runtime) :
    FramedOwnership cfg.child (aliasOuter state).context.roots (aliasOuter state).runtime := ownership

theorem removing_a_head_moves_its_actual_holder_into_the_cleanup_queue (cfg : Config)
    (state : State) (head : Option Nat) (tail : List (Option Nat))
    (ready : available state = true) (empty : state.context.releases = []) (cells : state.context.cells = head :: tail) :
    shift cfg state = some { state with context := { state.context with cells := tail,releases := head.toList } } ∧
      (∀ cell, OwnershipCounters.occurrences cell
        ({ state.context with cells := tail,releases := head.toList } : Context).roots =
        OwnershipCounters.occurrences cell state.context.roots) := by
  refine ⟨?_,?_⟩
  · simp only [shift,ready,↓reduceIte,cells]
  · intro cell
    cases head <;> simp only [Context.roots,cells,empty,List.filterMap_cons,id,Option.toList_none,Option.toList_some,
      List.append_nil,CounterRelease.occurrences_append,OwnershipCounters.occurrences] <;> omega

theorem a_published_head_removal_still_has_exact_relative_ownership (cfg : Config)
    (state : State) (head : Option Nat) (tail : List (Option Nat))
    (ownership : FramedOwnership cfg.child state.context.roots state.runtime)
    (ready : available state = true) (empty : state.context.releases = []) (cells : state.context.cells = head :: tail) :
    FramedOwnership cfg.child ({ state.context with cells := tail,releases := head.toList } : Context).roots state.runtime := by
  have transfer := (removing_a_head_moves_its_actual_holder_into_the_cleanup_queue cfg state head tail ready empty cells).2
  refine ⟨?_,ownership.occupied,ownership.objects,ownership.live,ownership.canonical⟩
  intro cell
  rw [CounterRelease.occurrences_append,transfer,← CounterRelease.occurrences_append]
  exact ownership.counted cell

theorem starting_a_child_carries_the_published_outer_context (cfg : Config) (context : Context)
    (runtime : MixedLifetimeFinalization.Runtime 1) (after : Execution)
    (completed : enterRuntime cfg context runtime = some after) : contextOf after = context := by
  unfold enterRuntime at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    rcases completed with ⟨cursor,started,same⟩
    cases same; rfl
  · cases completed; rfl

theorem every_cleanup_step_keeps_the_published_shape_and_restoration_stack (cfg : Config)
    (before after : Execution) (completed : StructuralArrayLifetime.step cfg before = some after) :
    (contextOf after).cells = (contextOf before).cells ∧
      (contextOf after).pending = (contextOf before).pending ∧
      (contextOf after).object = (contextOf before).object ∧
      (contextOf after).aliases = (contextOf before).aliases := by
  cases before with
  | ready state =>
      cases pending : state.context.releases with
      | nil => simp only [StructuralArrayLifetime.step,pending] at completed; cases completed
      | cons cell rest =>
          simp only [StructuralArrayLifetime.step,pending,Bind.bind,Option.bind_eq_some_iff] at completed
          rcases completed with ⟨runtime,released,entered⟩
          have carried := starting_a_child_carries_the_published_outer_context cfg { state.context with releases := rest } runtime after entered
          rw [carried]
          exact ⟨rfl,rfl,rfl,rfl⟩
  | callback context cursor =>
      cases flag : cursor.done with
      | true =>
          simp only [StructuralArrayLifetime.step,flag,↓reduceIte] at completed
          cases completed; exact ⟨rfl,rfl,rfl,rfl⟩
      | false =>
          simp only [StructuralArrayLifetime.step,flag,Bool.false_eq_true,↓reduceIte,Option.map_eq_some_iff] at completed
          rcases completed with ⟨next,ticked,same⟩
          cases same; exact ⟨rfl,rfl,rfl,rfl⟩

theorem every_completed_cleanup_prefix_keeps_the_published_outer_state (cfg : Config)
    (fuel : Nat) (before after : Execution) (completed : drive cfg fuel before = some after) :
    (contextOf after).cells = (contextOf before).cells ∧
      (contextOf after).pending = (contextOf before).pending ∧
      (contextOf after).object = (contextOf before).object ∧
      (contextOf after).aliases = (contextOf before).aliases := by
  induction fuel generalizing before with
  | zero => cases completed; exact ⟨rfl,rfl,rfl,rfl⟩
  | succ fuel ih =>
      simp only [drive] at completed
      split at completed
      · cases completed; exact ⟨rfl,rfl,rfl,rfl⟩
      · simp only [Option.bind_eq_some_iff] at completed
        rcases completed with ⟨next,first,completed⟩
        have initial := every_cleanup_step_keeps_the_published_shape_and_restoration_stack cfg before next first
        have rest := ih next completed
        exact ⟨rest.1.trans initial.1,rest.2.1.trans initial.2.1,
          rest.2.2.1.trans initial.2.2.1,rest.2.2.2.trans initial.2.2.2⟩

end PerlLocal.StructuralArrayLifetimeLaws
