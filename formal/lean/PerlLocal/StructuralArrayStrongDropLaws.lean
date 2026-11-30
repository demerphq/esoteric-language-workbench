import PerlLocal.StructuralArrayStrongCopyLaws
import PerlLocal.FramedValueDispatch

namespace PerlLocal.StructuralArrayStrongDropLaws
open MixedLifetimeFinalization MixedLifetimeFinalizationLaws MixedLifetimePreservation
open MixedLifetimeCallbackPreservation

theorem actual_independent_value_drop_preserves_framed_ownership
    (cfg : MixedLifetime.Config) (retained : List Nat) (before after : Runtime size)
    (owned : FramedOwnership cfg retained before) (inactive : before.active.isSome = false)
    (invocation : before.invocation = none) (arguments : before.arguments = [])
    (frames : before.argumentFrames = [])
    (completed : dropRescuedValue cfg before = some after) : FramedOwnership cfg retained after := by
  cases copies : (before.memory.tasks before.memory.selected).copies with
  | nil => simp only [dropRescuedValue,copies] at completed; cases completed
  | cons value rest =>
      simp only [dropRescuedValue,copies] at completed
      let next : MixedLifetime.Task := { before.memory.tasks before.memory.selected with copies := rest }
      let staged : Runtime size := { before with memory := MixedLifetime.setTask before.memory next }
      have roots := task_update_with_the_same_roots_keeps_global_inventory before.memory next rfl
      have rootSame : MixedLifetimeFinalization.roots staged = MixedLifetimeFinalization.roots before := by
        change MixedLifetime.roots (MixedLifetime.setTask before.memory next) ++ continuationRoots before = _
        rw [roots]; rfl
      have gap : MixedLifetime.owners cfg before.memory = MixedLifetime.owners cfg staged.memory + WeakSlots.owns cfg.target value := by
        have balance := task_update_object_balance cfg before.memory next
        have oldCopies : WeakSlots.count cfg.target (before.memory.tasks before.memory.selected).copies =
            WeakSlots.owns cfg.target value + WeakSlots.count cfg.target rest := by rw [copies]; rfl
        have framesSame : next.frameOwners = (before.memory.tasks before.memory.selected).frameOwners := rfl
        have nextCopies : WeakSlots.count cfg.target next.copies = WeakSlots.count cfg.target rest := rfl
        rw [framesSame,oldCopies,nextCopies] at balance
        change MixedLifetime.owners cfg staged.memory + _ = _ at balance
        omega
      apply FramedValueDispatch.actual_inactive_value_dispatch_balances_a_removed_owner
        cfg retained staged after value ?_ owned.occupied ?_ ?_ owned.canonical inactive invocation arguments frames completed
      · intro cell
        change OwnershipCounters.get cfg.keys before.memory.holders cell = _
        rw [rootSame]
        exact owned.counted cell
      · change OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = _
        rw [owned.objects,gap]
      · change before.memory.registry cfg.target = decide
          (0 < OwnershipCounters.get TargetLifetime.encoding before.memory.objects () ∨ before.active.isSome = true)
        rw [owned.objects]
        exact owned.live

end PerlLocal.StructuralArrayStrongDropLaws
