import PerlLocal.StructuralArrayLifetimeLaws

/-! A removed independent value is an ownership debt awaiting the actual
dispatcher. Its payload is not an extra occupied scalar or hidden root. -/
namespace PerlLocal.FramedValueDispatch
open MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open StructuralArrayLifetimeLaws

theorem actual_inactive_value_dispatch_balances_a_removed_owner
    (cfg : MixedLifetime.Config) (retained : List Nat)
    (before after : Runtime size) (value : WeakSlots.Value)
    (counted : ∀ cell, OwnershipCounters.get cfg.keys before.memory.holders cell =
      OwnershipCounters.occurrences cell (retained ++ roots before))
    (occupied : CellArenaLaws.Coherent cfg.keys before.memory.cells before.memory.holders)
    (debt : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () =
      MixedLifetime.owners cfg before.memory + WeakSlots.owns cfg.target value)
    (live : before.memory.registry cfg.target = decide
      (0 < OwnershipCounters.get TargetLifetime.encoding before.memory.objects () ∨ before.active.isSome = true))
    (canonical : before.memory.canonical.isSome = before.memory.registry cfg.target)
    (inactive : before.active.isSome = false) (invocation : before.invocation = none)
    (arguments : before.arguments = []) (frames : before.argumentFrames = [])
    (completed : dispatch cfg value before = some after) : FramedOwnership cfg retained after := by
  cases active : after.active.isSome with
  | false =>
      obtain ⟨counter,same,delta,positive⟩ := dispatch_without_callback_keeps_referent_liveness
        cfg before after value inactive active completed
      subst after
      have exactObjects : OwnershipCounters.get TargetLifetime.encoding counter () = MixedLifetime.owners cfg before.memory := by
        omega
      refine ⟨counted,occupied,exactObjects,?_,canonical⟩
      change before.memory.registry cfg.target = decide (0 < MixedLifetime.owners cfg before.memory ∨ before.active.isSome = true)
      rw [live,inactive]
      simp only [Bool.false_eq_true,or_false]
      rw [← exactObjects]
      exact decide_eq_decide.mpr positive.symm
  | true =>
      cases value with
      | undef | text _ | weak _ =>
          cases completed
          rw [inactive] at active
          cases active
      | strong target =>
          obtain ⟨correct,one,counter,released,began⟩ :=
            callback_entry_requires_an_actual_last_owner_decrement cfg before after target inactive active completed
          have noneLeft : MixedLifetime.owners cfg before.memory = 0 := by
            simp only [WeakSlots.owns,correct,↓reduceIte] at debt
            omega
          have counterDelta := OwnershipCounters.successful_release_decrements_exactly_one_count
            TargetLifetime.encoding before.memory.objects counter () true released
          have zero : OwnershipCounters.get TargetLifetime.encoding counter () = 0 := by
            have delta := counterDelta.2.1 ()
            simp only [↓reduceIte] at delta
            omega
          have alive : before.memory.registry cfg.target = true := by
            rw [live]
            apply decide_eq_true
            apply Or.inl
            omega
          let consumed : Runtime size := { before with memory := { before.memory with objects := counter } }
          exact MixedLifetimeFinalizationOwnership.framed_final_owner_callback_entry_restores_exact_ownership
            cfg retained consumed after occupied counted noneLeft zero alive (canonical.trans alive)
            invocation arguments frames began

end PerlLocal.FramedValueDispatch
