import PerlLocal.FramedFinalizationHandoff

/-! One completed scalar parent's actual lease release recovers native
ownership. Other ordinary aliases may retain the cleared scalar. -/
namespace PerlLocal.ScalarFinalizationExit
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackDomain MixedLifetimeCallbackContext MixedLifetimeCallbackCursor
open MixedLifetimeCallbackReturn ScalarFinalizationFrames

theorem actual_plain_cell_release_is_the_same_finalizer_drop (cfg : Config)
    (before : Runtime size) (memory : State size) (cell : Nat)
    (completed : releasePlainCell cfg cell before.memory = some memory) :
    dropCell cfg cell before = some { before with memory } := by
  simp only [releasePlainCell,Bind.bind,Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨next,old⟩,detached,completed⟩
  cases old with
  | none =>
      cases completed
      simp only [dropCell,Bind.bind,detached,Option.bind_some]
  | some value =>
      cases value with
      | undef | text _ | weak _ =>
          cases completed
          simp only [dropCell,Bind.bind,detached,Option.bind_some,dispatch]
      | strong _ => cases completed

structure Exited (cfg : Config) (before after : Runtime size) (parent : Parent size) : Prop where
  ownership : Ownership cfg after
  domain : Domain cfg after
  native : NativeAlignment cfg after
  valid : Valid cfg after.memory
  sidecars : ∃ memory, after = { before with memory }
  subheap : CellArenaLaws.Subheap before.memory.cells after.memory.cells
  holders : ∀ cell, OwnershipCounters.get cfg.keys after.memory.holders cell + (if cell = parent.target then 1 else 0) =
    OwnershipCounters.get cfg.keys before.memory.holders cell
  events : after.memory.events = before.memory.events
  selected : after.memory.selected = before.memory.selected

theorem cleared_singleton_parent_release_is_total_and_recovers_native_validity (cfg : Config)
    (parent : Parent size) (before : Runtime size)
    (ownership : FramedOwnership cfg (ancestorRoots [parent]) before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (active : before.active = none)
    (invocation : before.invocation = none) (arguments : before.arguments = [])
    (frames : before.argumentFrames = []) (waiting : before.waiting = none)
    (loaded : CellOwners.lookup before.memory.cells parent.target = some .undef) :
    ∃ after, dropCell cfg parent.target before = some after ∧ Exited cfg before after parent := by
  have roots := empty_internal_roots_leave_native_inventory before invocation arguments frames
  have inventory : ∀ cell, OwnershipCounters.get cfg.keys before.memory.holders cell =
      (if cell = parent.target then 1 else 0) + holders before.memory cell := by
    intro cell
    have counted := ownership.counted cell
    rw [roots] at counted
    simpa only [MixedLifetime.holders,ancestorRoots,List.map_cons,List.map_nil,CounterRelease.occurrences_append,
      OwnershipCounters.occurrences,Nat.add_zero] using counted
  have positive : 0 < OwnershipCounters.get cfg.keys before.memory.holders parent.target := by
    rw [inventory]; simp only [↓reduceIte]; omega
  have plain : noStrongPayload (CellOwners.lookup before.memory.cells parent.target) = true := by rw [loaded]; rfl
  rcases MixedLifetimeRelease.plain_cell_release_is_total_when_held cfg before.memory parent.target ownership.occupied positive plain with
    ⟨memory,released⟩
  have safe := MixedLifetimePreservation.plain_release_preserves_occupancy_and_referent_owners cfg before.memory memory
    parent.target ownership.occupied released
  have control := MixedLifetimeLaws.plain_release_keeps_control cfg parent.target before.memory memory released
  have subheap := MixedLifetimeRelease.plain_release_is_a_subheap cfg before.memory memory parent.target released
  have length := plain_cell_release_keeps_arena_length cfg before.memory memory parent.target released
  have batch : releasePlainMany cfg [parent.target] before.memory = some memory := by
    simp only [releasePlainMany,released,Option.bind_some]
  have sameOwners := MixedLifetimeRelease.plain_batch_keeps_target_ownership cfg [parent.target] before.memory memory ownership.occupied batch
  have sameInventory := MixedLifetimeRelease.task_and_canonical_fields_determine_holder_inventory before.memory memory control.1 control.2.2.2.1
  let after : Runtime size := { before with memory }
  have afterRoots := empty_internal_roots_leave_native_inventory after invocation arguments frames
  have owned : Ownership cfg after := by
    refine ⟨?_,safe.1,?_,?_,?_⟩
    · intro cell
      simp only [List.nil_append]
      rw [afterRoots]
      have counted := inventory cell
      have delta := safe.2.1 cell
      have same := sameInventory cell
      change OwnershipCounters.get cfg.keys memory.holders cell = holders memory cell
      omega
    · change OwnershipCounters.get TargetLifetime.encoding memory.objects () = MixedLifetime.owners cfg memory
      rw [control.2.1,sameOwners]; exact ownership.objects
    · change memory.registry cfg.target = decide (0 < MixedLifetime.owners cfg memory ∨ before.active.isSome = true)
      rw [control.2.2.1,sameOwners]; exact ownership.live
    · change memory.canonical.isSome = memory.registry cfg.target
      rw [control.2.2.2.1,control.2.2.1]; exact ownership.canonical
  have context : Context before after :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,control.2.2.2.2.1,control.2.2.1,control.2.2.2.1,
      fun who => by rw [control.1]⟩
  have afterDomain : Domain cfg after := by
    apply erasure_preserves_the_supported_callback_domain cfg before after domain owned subheap
    · intro cell member
      simp only [parentRoles,parentCells,continuationRoots,after] at member ⊢
      rw [control.1] at member
      exact member
    · intro cell member
      simp only [childCells,after] at member ⊢
      rw [control.1,control.2.2.2.1] at member
      exact member
    · intro cell member; exact member
    · exact Nat.le_of_eq length.symm
  have afterNative := unchanged_context_preserves_native_view_alignment cfg before after context native
  have aligned : Aligned cfg after := by
    change Aligned cfg { before with memory }
    simp only [Aligned,active]
    exact ⟨invocation,arguments,frames,waiting⟩
  have valid := quiescent_runtime_has_native_ownership_invariants cfg after owned afterDomain afterNative aligned active
  exact ⟨after,actual_plain_cell_release_is_the_same_finalizer_drop cfg before memory parent.target released,
    ⟨owned,afterDomain,afterNative,valid,⟨memory,rfl⟩,subheap,safe.2.1,control.2.2.2.2.2,control.2.2.2.2.1⟩⟩

theorem parent_scalar_survives_exactly_when_another_holder_remains (cfg : Config)
    (before after : Runtime size) (parent : Parent size) (exited : Exited cfg before after parent) :
    (CellOwners.lookup after.memory.cells parent.target).isSome = true ↔
      1 < OwnershipCounters.get cfg.keys before.memory.holders parent.target := by
  rw [exited.ownership.occupied parent.target,decide_eq_true_eq]
  have delta := exited.holders parent.target
  simp only [↓reduceIte] at delta
  constructor <;> intro positive <;> omega

theorem parent_release_retains_the_same_undef_or_tombstones_the_last_holder (cfg : Config)
    (before after : Runtime size) (parent : Parent size) (exited : Exited cfg before after parent)
    (loaded : CellOwners.lookup before.memory.cells parent.target = some .undef) :
    CellOwners.lookup after.memory.cells parent.target =
      if 1 < OwnershipCounters.get cfg.keys before.memory.holders parent.target then some .undef else none := by
  have survives := parent_scalar_survives_exactly_when_another_holder_remains cfg before after parent exited
  by_cases positive : 1 < OwnershipCounters.get cfg.keys before.memory.holders parent.target
  · rw [if_pos positive]
    have present := survives.mpr positive
    cases actual : CellOwners.lookup after.memory.cells parent.target with
    | none => rw [actual] at present; cases present
    | some value =>
        have old := exited.subheap parent.target value actual
        have same : value = .undef := Option.some.inj (old.symm.trans loaded)
        rw [same]
  · rw [if_neg positive]
    cases actual : CellOwners.lookup after.memory.cells parent.target with
    | none => rfl
    | some value => exact False.elim (positive (survives.mp (by rw [actual]; rfl)))

end PerlLocal.ScalarFinalizationExit
