import PerlLocal.ScalarFinalizationEntry
import PerlLocal.MixedLifetimeCallbackCompletion

/-! Suspended scalar parents are stored once. Their roots are a pure projection
used by the existing child runtime's framed ownership boundary. This module
does not yet execute the nested callback or allocate its parent's argument. -/
namespace PerlLocal.ScalarFinalizationFrames
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws

structure Parent (size : Nat) where
  identity : Nat
  target : Nat
  task : Fin size
  next : Nat

def ancestorRoots (parents : List (Parent size)) : List Nat := parents.map (·.target)

/-- One shared arena lives in child.runtime.memory; parents contain only saved
control and target leases, never another mutable heap or root cache. -/
structure Nested (size : Nat) where
  parents : List (Parent size)
  child : MixedLifetimeCallbackCursor.Cursor size

def Nested.Owned (cfg : Config) (nested : Nested size) : Prop :=
  FramedOwnership cfg (ancestorRoots nested.parents) nested.child.runtime

theorem empty_parent_frames_recover_the_existing_public_ownership (cfg : Config) (runtime : Runtime size) :
    FramedOwnership cfg (ancestorRoots ([] : List (Parent size))) runtime ↔ Ownership cfg runtime := Iff.rfl

theorem scalar_entry_installs_its_parent_lease_without_resetting_runtime (cfg : Config)
    (phase : ScalarFinalizationEntry.Phase size) (parent : Parent size) (runtime : Runtime size)
    (ownership : ScalarFinalizationEntry.Ownership cfg phase) (lease : phase.lease = some parent.target)
    (memory : runtime.memory = phase.memory) (inactive : runtime.active = none)
    (invocation : runtime.invocation = none) (arguments : runtime.arguments = [])
    (frames : runtime.argumentFrames = []) :
    FramedOwnership cfg (ancestorRoots [parent]) runtime := by
  have roots := MixedLifetimeCallbackReturn.empty_internal_roots_leave_native_inventory runtime invocation arguments frames
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro cell
    have counted := ownership.counted cell
    simp only [ScalarFinalizationEntry.roots,lease,Option.toList_some,
      CounterRelease.occurrences_append,OwnershipCounters.occurrences,Nat.add_zero] at counted
    rw [roots,memory]
    simp only [ancestorRoots,List.map_cons,List.map_nil,CounterRelease.occurrences_append,
      OwnershipCounters.occurrences,Nat.add_zero]
    omega
  · rw [memory]; exact ownership.occupied
  · rw [memory]; exact ownership.objects
  · simpa only [memory,inactive,Option.isSome_none,Bool.false_eq_true,or_false] using ownership.live
  · rw [memory]; exact ownership.canonical

theorem ancestor_projection_counts_a_repeated_target_with_multiplicity (parents : List (Parent size)) (parent : Parent size) (cell : Nat) :
    OwnershipCounters.occurrences cell (ancestorRoots (parent :: parents)) =
      (if cell = parent.target then 1 else 0) + OwnershipCounters.occurrences cell (ancestorRoots parents) := rfl

theorem scheduler_pause_retains_the_actual_parent_frames_and_framed_ownership (cfg : Config) (nested : Nested size)
    (ownership : nested.Owned cfg) :
    ({ nested with child := MixedLifetimeCallbackCursor.pause nested.child } : Nested size).parents = nested.parents ∧
      Nested.Owned cfg { nested with child := MixedLifetimeCallbackCursor.pause nested.child } := ⟨rfl,ownership⟩

theorem a_suspended_parent_lease_has_a_current_shared_payload (cfg : Config)
    (parents : List (Parent size)) (runtime : Runtime size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) runtime)
    (parent : Parent size) (member : parent ∈ parents) :
    ∃ value, CellOwners.lookup runtime.memory.cells parent.target = some value := by
  have root : parent.target ∈ ancestorRoots parents := List.mem_map.mpr ⟨parent,member,rfl⟩
  have present : parent.target ∈ ancestorRoots parents ++ MixedLifetimeFinalization.roots runtime :=
    List.mem_append.mpr (Or.inl root)
  have nonzero : OwnershipCounters.occurrences parent.target
      (ancestorRoots parents ++ MixedLifetimeFinalization.roots runtime) ≠ 0 := by
    intro zero
    exact (OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero present
  have positive : 0 < OwnershipCounters.get cfg.keys runtime.memory.holders parent.target := by
    rw [ownership.counted]; omega
  have occupied := (ownership.occupied parent.target).trans (decide_eq_true positive)
  cases loaded : CellOwners.lookup runtime.memory.cells parent.target with
  | none => rw [loaded] at occupied; cases occupied
  | some value => exact ⟨value,rfl⟩

theorem actual_argument_observation_preserves_ancestor_relative_ownership (cfg : Config)
    (parents : List (Parent size)) (before after : Runtime size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before)
    (completed : observeArgument before = some after) : FramedOwnership cfg (ancestorRoots parents) after := by
  simp only [observeArgument,Bind.bind,Option.bind_eq_some_iff] at completed
  rcases completed with ⟨cell,loaded,value,stored,same⟩
  cases same
  exact ⟨ownership.counted,ownership.occupied,ownership.objects,ownership.live,ownership.canonical⟩

end PerlLocal.ScalarFinalizationFrames
