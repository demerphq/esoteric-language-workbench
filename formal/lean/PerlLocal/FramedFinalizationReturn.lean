import PerlLocal.ScalarFinalizationFrames

/-! Generic child completion while suspended-parent leases remain counted.
This first result admits no pending private-view retirement and starts after
actual internal holder removal; framing the entire body/return is still next. -/
namespace PerlLocal.FramedFinalizationReturn
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackDomain MixedLifetimeCallbackReturn
open ScalarFinalizationFrames

theorem framed_invocation_removal_is_total_and_preserves_ancestor_ownership (cfg : Config)
    (parents : List (Parent size)) (before : Runtime size) (cell : Nat)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (invocation : before.invocation = some cell) :
    ∃ after, dropCell cfg cell { before with invocation := none } = some after ∧
      FramedOwnership cfg (ancestorRoots parents) after :=
  framed_retained_invocation_can_be_dropped_at_return cfg (ancestorRoots parents) before cell ownership domain active invocation

theorem raw_zero_owner_child_completion_is_total_and_keeps_ancestor_ownership (cfg : Config)
    (ancestors : List Nat) (before : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg ancestors before)
    (domain : Domain cfg before) (active : before.active = some ticket)
    (continuation : ticket.continuation = none)
    (invocation : before.invocation = none) (arguments : before.arguments = []) (frames : before.argumentFrames = [])
    (zero : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = 0) :
    ∃ after, completeEpisode cfg ticket before = some after ∧
      FramedOwnership cfg ancestors after ∧
      after.memory.registry = WeakSlots.retire before.memory.registry cfg.target ∧
      after.memory.canonical = none ∧ after.memory.tasks = before.memory.tasks ∧
      after.memory.events = before.memory.events ∧
      CellArenaLaws.Subheap before.memory.cells after.memory.cells ∧
      after.active = none := by
  have activeFlag : before.active.isSome = true := by rw [active]; rfl
  have alive : before.memory.registry cfg.target = true := ownership.live.trans (decide_eq_true (Or.inr activeFlag))
  have present : before.memory.canonical.isSome = true := ownership.canonical.trans alive
  have roots := empty_internal_roots_leave_native_inventory before invocation arguments frames
  have noOwners : MixedLifetime.owners cfg before.memory = 0 := ownership.objects.symm.trans zero
  cases canonical : before.memory.canonical with
  | none => rw [canonical] at present; cases present
  | some children =>
      let staged := retiredCanonical cfg before.memory
      let inventory := fun cell => OwnershipCounters.occurrences cell ancestors + holders staged cell
      have pending : ∀ cell, OwnershipCounters.get cfg.keys staged.holders cell =
          inventory cell + OwnershipCounters.occurrences cell children := by
        intro cell
        have counted := ownership.counted cell
        rw [roots,CounterRelease.occurrences_append] at counted
        have delta := MixedLifetimeRelease.removing_canonical_inventory_has_exact_delta before.memory children canonical cell
        change holders staged cell + OwnershipCounters.occurrences cell children = holders before.memory cell at delta
        change OwnershipCounters.get cfg.keys before.memory.holders cell = _
        change OwnershipCounters.get cfg.keys before.memory.holders cell =
          OwnershipCounters.occurrences cell ancestors + holders before.memory cell at counted
        change _ = OwnershipCounters.occurrences cell ancestors + holders staged cell + _
        omega
      have plain : ∀ cell, cell ∈ children → noStrongPayload (CellOwners.lookup staged.cells cell) = true := by
        intro cell member
        apply List.all_eq_true.mp domain.children cell
        exact List.mem_append.mpr (Or.inl (by rw [canonical]; exact member))
      rcases MixedLifetimeRelease.plain_batch_is_total_for_its_actual_inventory cfg children inventory staged
        ownership.occupied pending plain with ⟨memory,released⟩
      have safe := MixedLifetimePreservation.plain_batch_preserves_occupancy_counts_and_owners cfg children staged memory ownership.occupied released
      have control := MixedLifetimeLaws.plain_batch_keeps_control cfg children staged memory released
      have sameInventory := MixedLifetimeRelease.task_and_canonical_fields_determine_holder_inventory staged memory control.1 control.2.2.2.1
      have sameOwners := MixedLifetimeRelease.plain_batch_keeps_target_ownership cfg children staged memory ownership.occupied released
      have subheap := MixedLifetimeRelease.plain_batch_is_a_subheap cfg children staged memory released
      let after : Runtime size := { before with
        memory,active := none,awaitingStart := false,waiting := none }
      have afterRoots := empty_internal_roots_leave_native_inventory after invocation arguments frames
      have afterOwned : FramedOwnership cfg ancestors after := by
        refine ⟨?_,safe.1,?_,?_,?_⟩
        · intro cell
          rw [afterRoots,CounterRelease.occurrences_append]
          have debt := pending cell
          have delta := safe.2.1 cell
          have same := sameInventory cell
          change OwnershipCounters.get cfg.keys memory.holders cell =
            OwnershipCounters.occurrences cell ancestors + holders memory cell
          change OwnershipCounters.get cfg.keys staged.holders cell =
            OwnershipCounters.occurrences cell ancestors + holders staged cell +
              OwnershipCounters.occurrences cell children at debt
          omega
        · change OwnershipCounters.get TargetLifetime.encoding memory.objects () = MixedLifetime.owners cfg memory
          rw [control.2.1,sameOwners]
          exact ownership.objects
        · change memory.registry cfg.target = decide (0 < MixedLifetime.owners cfg memory ∨ False)
          rw [control.2.2.1,sameOwners]
          change (WeakSlots.retire before.memory.registry cfg.target) cfg.target = decide (0 < MixedLifetime.owners cfg before.memory ∨ False)
          rw [noOwners]
          simp only [WeakSlots.retire,↓reduceIte] <;> rfl
        · change memory.canonical.isSome = memory.registry cfg.target
          rw [control.2.2.2.1,control.2.2.1]
          simp only [staged,retiredCanonical,WeakSlots.retire,↓reduceIte] <;> rfl
      refine ⟨after,?_,afterOwned,control.2.2.1,control.2.2.2.1,control.1,control.2.2.2.2.2,subheap,rfl⟩
      simp only [completeEpisode,zero,↓reduceIte,canonical,Bind.bind,Option.bind_some]
      change (releasePlainMany cfg children staged).bind _ = _
      rw [released]
      simp only [Option.bind_some,continuation,finishPrivate]
      rfl

theorem zero_owner_child_completion_is_total_and_keeps_ancestor_ownership (cfg : Config)
    (parents : List (Parent size)) (before : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before)
    (domain : Domain cfg before) (active : before.active = some ticket)
    (continuation : ticket.continuation = none)
    (invocation : before.invocation = none) (arguments : before.arguments = []) (frames : before.argumentFrames = [])
    (zero : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = 0) :
    ∃ after, completeEpisode cfg ticket before = some after ∧
      FramedOwnership cfg (ancestorRoots parents) after ∧
      after.memory.registry = WeakSlots.retire before.memory.registry cfg.target ∧
      after.memory.canonical = none ∧ after.memory.tasks = before.memory.tasks ∧
      after.memory.events = before.memory.events ∧
      CellArenaLaws.Subheap before.memory.cells after.memory.cells ∧
      after.active = none :=
  raw_zero_owner_child_completion_is_total_and_keeps_ancestor_ownership cfg (ancestorRoots parents) before ticket ownership domain active continuation invocation arguments frames zero

theorem raw_child_completion_without_private_retirement_preserves_ancestors_with_or_without_rescue (cfg : Config)
    (ancestors : List Nat) (before : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg ancestors before)
    (domain : Domain cfg before) (active : before.active = some ticket)
    (continuation : ticket.continuation = none)
    (invocation : before.invocation = none) (arguments : before.arguments = []) (frames : before.argumentFrames = []) :
    ∃ after, completeEpisode cfg ticket before = some after ∧
      FramedOwnership cfg ancestors after ∧
      CellArenaLaws.Subheap before.memory.cells after.memory.cells ∧ after.active = none := by
  by_cases zero : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = 0
  · rcases raw_zero_owner_child_completion_is_total_and_keeps_ancestor_ownership cfg ancestors before ticket
      ownership domain active continuation invocation arguments frames zero with ⟨after,completed,post⟩
    exact ⟨after,completed,post.1,post.2.2.2.2.2.1,post.2.2.2.2.2.2⟩
  · have positive : 0 < MixedLifetime.owners cfg before.memory := by
      rw [← ownership.objects]; omega
    have activeFlag : before.active.isSome = true := by rw [active]; rfl
    have alive : before.memory.registry cfg.target = true := ownership.live.trans (decide_eq_true (Or.inr activeFlag))
    let after : Runtime size := { before with active := none,awaitingStart := false,waiting := none }
    have owned : FramedOwnership cfg ancestors after := by
      refine ⟨ownership.counted,ownership.occupied,ownership.objects,?_,ownership.canonical⟩
      change before.memory.registry cfg.target = decide (0 < MixedLifetime.owners cfg before.memory ∨ False)
      exact alive.trans (decide_eq_true (Or.inl positive)).symm
    refine ⟨after,?_,owned,fun _ _ loaded => loaded,rfl⟩
    simp only [completeEpisode,zero,↓reduceIte,continuation,finishPrivate]
    rfl

theorem child_completion_without_private_retirement_preserves_ancestors_with_or_without_rescue (cfg : Config)
    (parents : List (Parent size)) (before : Runtime size) (ticket : Ticket size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) before)
    (domain : Domain cfg before) (active : before.active = some ticket)
    (continuation : ticket.continuation = none)
    (invocation : before.invocation = none) (arguments : before.arguments = []) (frames : before.argumentFrames = []) :
    ∃ after, completeEpisode cfg ticket before = some after ∧
      FramedOwnership cfg (ancestorRoots parents) after ∧
      CellArenaLaws.Subheap before.memory.cells after.memory.cells ∧ after.active = none :=
  raw_child_completion_without_private_retirement_preserves_ancestors_with_or_without_rescue cfg (ancestorRoots parents) before ticket ownership domain active continuation invocation arguments frames

theorem retained_parent_payload_is_unchanged_after_framed_child_completion (cfg : Config)
    (parents : List (Parent size)) (before after : Runtime size)
    (ownership : FramedOwnership cfg (ancestorRoots parents) after)
    (subheap : CellArenaLaws.Subheap before.memory.cells after.memory.cells)
    (parent : Parent size) (member : parent ∈ parents) (value : WeakSlots.Value)
    (loaded : CellOwners.lookup before.memory.cells parent.target = some value) :
    CellOwners.lookup after.memory.cells parent.target = some value := by
  rcases a_suspended_parent_lease_has_a_current_shared_payload cfg parents after ownership parent member with ⟨actual,present⟩
  have old := subheap parent.target actual present
  have same : actual = value := Option.some.inj (old.symm.trans loaded)
  rw [same] at present
  exact present

end PerlLocal.FramedFinalizationReturn
