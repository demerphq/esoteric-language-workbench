import PerlLocal.MultiTargetPeerPopWaitingTarget

/-! Shared root-based capsule protection across erasing storage operations.
Request matching is intentionally insufficient: the current owning invocation
root must still resolve to its original strong readonly scalar payload. -/
namespace PerlLocal.MultiTargetProtectedCapsule
open MultiTargetFinalization MultiTargetGuestGuards MultiTargetFinishSource
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

theorem retained_current_capsule_roots_preserve_its_complete_contract_through_erasure
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before after : State)
    (original : capsuleContract cfg before who cap = true)
    (stored : (after.tasks who).callback = some cap)
    (owned : MultiTargetInvariant.Ownership cfg after)
    (subheap : CellArenaLaws.Subheap before.cells after.cells)
    (rows : after.rows = before.rows) (readonly : after.readonly = before.readonly)
    (length : after.cells.length = before.cells.length)
    (observer : (after.tasks who).argumentObserver = (before.tasks who).argumentObserver)
    (requests : after.nextRequest = before.nextRequest) : capsuleContract cfg after who cap = true := by
  have contract := original
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have source := contract.1.1.1
  have associated : MultiTargetCallback.associated cfg after who cap = true := by
    unfold MultiTargetCallback.associated at source ⊢
    rw [rows]
    cases active : (before.rows cap.target).active with
    | none => rw [active] at source; cases source
    | some ticket =>
      simp only [active,Bool.and_eq_true] at source ⊢
      have facts := of_decide_eq_true source.1.1
      have positive := actual_invocation_root_supplies_at_least_one_holder cfg who cap ticket.argument after owned stored facts.2.2.2.2.1
      have occupied := owned.occupied ticket.argument
      have nonzero : 0 < OwnershipCounters.get cfg.keys after.holders ticket.argument := by omega
      rw [decide_eq_true nonzero] at occupied
      cases loaded : CellOwners.lookup after.cells ticket.argument with
      | none => rw [loaded] at occupied; cases occupied
      | some value =>
        have same := subheap ticket.argument value loaded
        rw [facts.2.2.2.2.2] at same
        cases same
        refine ⟨⟨decide_eq_true ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1,rfl⟩,?_⟩,source.2⟩
        simpa only [writable,readonly] using source.1.2
  apply unchanged_capsule_contract_survives_with_current_association cfg before after who cap original associated
  · rw [length]; exact Nat.le_refl _
  · exact observer
  · exact requests

theorem unchanged_capsules_and_rows_preserve_all_guard_contracts_through_rooted_erasure
    (cfg : Config) (before after : State) (valid : MultiTargetInvariant.Valid cfg before)
    (owned : MultiTargetInvariant.Ownership cfg after)
    (subheap : CellArenaLaws.Subheap before.cells after.cells)
    (rows : after.rows = before.rows) (readonly : after.readonly = before.readonly)
    (length : after.cells.length = before.cells.length)
    (callbacks : ∀ who, (after.tasks who).callback = (before.tasks who).callback)
    (observers : ∀ who, (after.tasks who).argumentObserver = (before.tasks who).argumentObserver)
    (requests : after.nextRequest = before.nextRequest) (dispatched : after.dispatched = before.dispatched) :
    MultiTargetInvariant.guardsAndCapsules cfg after = true := by
  have old := (Bool.and_eq_true _ _).mp valid.guards
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · simpa only [rows,callbacks,dispatched] using old.1
  · apply List.all_eq_true.mpr
    intro who _member
    rw [callbacks]
    cases stored : (before.tasks who).callback with
    | none => rfl
    | some cap =>
      have actualStored : (after.tasks who).callback = some cap := by rw [callbacks,stored]
      have contract := retained_current_capsule_roots_preserve_its_complete_contract_through_erasure cfg who cap before after
        (valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored)
        actualStored owned subheap rows readonly length (observers who) requests
      exact contract

end PerlLocal.MultiTargetProtectedCapsule
