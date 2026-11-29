import PerlLocal.TargetTopology

/-! Independent copied values retain a tracked array once per strong value
occurrence. They do not retain its bar cell or duplicate its element holders.
Other strong handles have no lifecycle claim in this one-target component. -/
namespace PerlLocal.TargetCopies
open TargetLifetime
abbrev Core := TargetLifetime.State

def owns (target : WeakSlots.Handle) (value : WeakSlots.Value) : Nat :=
  if value = .strong target then 1 else 0

theorem owns_is_the_strong_value_occurrence (target : WeakSlots.Handle) (value : WeakSlots.Value) :
    owns target value = WeakSlots.owns target value := by
  cases value with
  | undef => rfl
  | text _ => rfl
  | weak _ => rfl
  | strong handle =>
      by_cases same : handle = target
      · subst handle; simp only [owns, WeakSlots.owns, ↓reduceIte]
      · simp only [owns, WeakSlots.owns, WeakSlots.Value.strong.injEq, ite_eq_right same]

def acquire (value : WeakSlots.Value) (state : Core) : Core :=
  if value = .strong state.target then
    { state with counter := OwnershipCounters.acquire encoding state.counter () }
  else state

def installCopy (value : WeakSlots.Value) (state : Core) : Core :=
  { acquire value state with copies := value :: state.copies }

/-- Assignment from a weak source copies against the current registry. Raw
weak storage is not introduced by this operation. Retired strong targets fail. -/
def copy (source : WeakSlots.Value) (state : Core) : Option Core :=
  let value := WeakSlots.copyValue state.registry source
  if value = .strong state.target ∧ state.registry state.target ≠ true then none
  else some (installCopy value state)

def dropCopy (index : Nat) (state : Core) : Option Core :=
  match state.copies with
  | [] => none
  | value :: rest =>
      let updated := { state with copies := rest }
      if value = .strong state.target then releaseTarget index updated else some updated

theorem acquired_count_adds_exactly_the_incoming_occurrence (state : Core) (value : WeakSlots.Value) :
    OwnershipCounters.get encoding (acquire value state).counter () =
      OwnershipCounters.get encoding state.counter () + owns state.target value := by
  by_cases same : value = .strong state.target
  · simp only [acquire, ite_eq_left same, OwnershipCounters.acquiring_updates_exactly_one_count,
      owns, ↓reduceIte]
  · simp only [acquire, ite_eq_right same, owns, Nat.add_zero]

theorem installed_copy_adds_only_its_value_owner (state : Core) (value : WeakSlots.Value) :
    owners (installCopy value state) = owners state + owns state.target value := by
  have occurrence := owns_is_the_strong_value_occurrence state.target value
  unfold installCopy acquire
  split <;> change (if state.parent then 1 else 0) + state.frames.length +
      (WeakSlots.owns state.target value + WeakSlots.count state.target state.copies) =
      ((if state.parent then 1 else 0) + state.frames.length + WeakSlots.count state.target state.copies) + owns state.target value
  all_goals rw [occurrence]; omega

theorem copy_preserves_validity (state after : Core) (source : WeakSlots.Value)
    (valid : TargetTopology.Valid state) (completed : copy source state = some after) : TargetTopology.Valid after := by
  unfold copy at completed
  dsimp only at completed
  split at completed
  · cases completed
  · rename_i admitted
    simp only [Option.some.injEq] at completed
    subst after
    let value := WeakSlots.copyValue state.registry source
    have countEq := acquired_count_adds_exactly_the_incoming_occurrence state value
    have ownerEq := installed_copy_adds_only_its_value_owner state value
    refine ⟨?_, ?_, ?_, ?_⟩
    · change OwnershipCounters.get encoding (acquire value state).counter () = owners (installCopy value state)
      rw [countEq, valid.counted, ownerEq]
    · unfold installCopy acquire
      split <;> exact valid.arena
    · by_cases same : value = .strong state.target
      · have live : state.registry state.target = true := Decidable.not_not.mp (fun dead => admitted ⟨same, dead⟩)
        have beforePositive : 0 < owners state := of_decide_eq_true (valid.live.symm.trans live)
        have positive : 0 < owners (installCopy value state) := by rw [ownerEq]; omega
        change (acquire value state).shape.isSome = decide (0 < owners (installCopy value state))
        rw [decide_eq_true positive]
        unfold acquire
        rw [ite_eq_left same]
        exact valid.shape.trans (decide_eq_true beforePositive)
      · have ownerSame : owners (installCopy value state) = owners state := by
          rw [ownerEq]; simp only [owns, ite_eq_right same, Nat.add_zero]
        change (acquire value state).shape.isSome = decide (0 < owners (installCopy value state))
        rw [ownerSame]
        unfold acquire
        rw [ite_eq_right same]
        exact valid.shape
    · by_cases same : value = .strong state.target
      · have live : state.registry state.target = true := Decidable.not_not.mp (fun dead => admitted ⟨same, dead⟩)
        have positive : 0 < owners (installCopy value state) := by
          rw [ownerEq]; simp only [owns, ite_eq_left same]; omega
        change (acquire value state).registry (acquire value state).target = decide (0 < owners (installCopy value state))
        rw [decide_eq_true positive]
        unfold acquire
        rw [ite_eq_left same]
        exact live
      · have ownerSame : owners (installCopy value state) = owners state := by
          rw [ownerEq]; simp only [owns, ite_eq_right same, Nat.add_zero]
        change (acquire value state).registry (acquire value state).target = decide (0 < owners (installCopy value state))
        rw [ownerSame]
        unfold acquire
        rw [ite_eq_right same]
        exact valid.live

theorem dropping_copy_preserves_validity (state after : Core) (index : Nat)
    (valid : TargetTopology.Valid state) (completed : dropCopy index state = some after) : TargetTopology.Valid after := by
  unfold dropCopy at completed
  cases copiesEq : state.copies with
  | nil => simp only [copiesEq] at completed; cases completed
  | cons value rest =>
      simp only [copiesEq] at completed
      have delta : owners state = owners { state with copies := rest } + owns state.target value := by
        unfold owners
        simp only [copiesEq, WeakSlots.count]
        rw [owns_is_the_strong_value_occurrence]
        omega
      split at completed
      · rename_i same
        have positive : 0 < owners state := by rw [delta]; simp only [owns, ite_eq_left same]; omega
        apply TargetTopology.pending_release_restores_validity { state with copies := rest } after index _ valid.arena
          (valid.shape.trans (decide_eq_true positive)) (valid.live.trans (decide_eq_true positive)) completed
        change OwnershipCounters.get encoding state.counter () = _
        rw [valid.counted, delta]
        simp only [owns, ite_eq_left same]
      · rename_i other
        simp only [Option.some.injEq] at completed
        subst after
        have ownerSame : owners state = owners { state with copies := rest } := by
          rw [delta]; simp only [owns, ite_eq_right other, Nat.add_zero]
        exact ⟨valid.counted.trans ownerSame, valid.arena,
          valid.shape.trans (congrArg (fun count => decide (0 < count)) ownerSame),
          valid.live.trans (congrArg (fun count => decide (0 < count)) ownerSame)⟩

theorem copying_keeps_parent_and_identity (state after : Core) (source : WeakSlots.Value)
    (completed : copy source state = some after) :
    after.target = state.target ∧ after.parent = state.parent := by
  unfold copy at completed
  dsimp only at completed
  split at completed
  · cases completed
  · simp only [Option.some.injEq] at completed
    subst after
    unfold installCopy acquire
    split <;> exact ⟨rfl, rfl⟩

theorem dropping_keeps_parent_and_identity (state after : Core) (index : Nat)
    (completed : dropCopy index state = some after) :
    after.target = state.target ∧ after.parent = state.parent := by
  unfold dropCopy at completed
  cases copiesEq : state.copies with
  | nil => simp only [copiesEq] at completed; cases completed
  | cons value rest =>
      simp only [copiesEq] at completed
      split at completed
      · exact ⟨(TargetTopology.release_preserves_identity_and_other_registry_bits
          { state with copies := rest } after index completed).1,
          TargetTopology.release_keeps_parent_bit { state with copies := rest } after index completed⟩
      · simp only [Option.some.injEq] at completed
        subst after
        exact ⟨rfl, rfl⟩

theorem zero_target_owners_excludes_only_target_owning_copies (state : Core)
    (zero : owners state = 0) : WeakSlots.count state.target state.copies = 0 := by
  unfold owners at zero
  omega

def publishParent (incoming : WeakSlots.Value) (state : Core) : Core :=
  { acquire incoming state with parent := decide (incoming = .strong state.target) }

/-- Called after publishing the replacement edge. In particular, old-to-old
must release a count without clearing the freshly installed parent bit. -/
def releasePrevious (old : WeakSlots.Value) (index : Nat) (state : Core) : Option Core :=
  if old = .strong state.target then releaseTarget index state else some state

def replaceParent (old incoming : WeakSlots.Value) (index : Nat) (state : Core) : Option Core :=
  releasePrevious old index (publishParent incoming state)

theorem replacement_owner_balance (state : Core) (old incoming : WeakSlots.Value)
    (parent : state.parent = decide (old = .strong state.target)) :
    owners (publishParent incoming state) + owns state.target old = owners state + owns state.target incoming := by
  unfold publishParent acquire
  by_cases incomingOld : incoming = .strong state.target
  all_goals by_cases outgoingOld : old = .strong state.target
  all_goals simp only [incomingOld, outgoingOld, ↓reduceIte, owners, owns, parent,
    decide_true, decide_false, Bool.false_eq_true] <;> omega

theorem replacement_preserves_validity (state after : Core) (old incoming : WeakSlots.Value) (index : Nat)
    (valid : TargetTopology.Valid state) (parent : state.parent = decide (old = .strong state.target))
    (incomingLive : incoming = .strong state.target → state.registry state.target = true)
    (completed : replaceParent old incoming index state = some after) : TargetTopology.Valid after := by
  have balance := replacement_owner_balance state old incoming parent
  have acquired := acquired_count_adds_exactly_the_incoming_occurrence state incoming
  have targetEq : (publishParent incoming state).target = state.target := by
    unfold publishParent acquire; split <;> rfl
  have arena : TargetTopology.ExactArena (publishParent incoming state) := by
    unfold publishParent acquire; split <;> exact valid.arena
  have shapeEq : (publishParent incoming state).shape = state.shape := by
    unfold publishParent acquire; split <;> rfl
  have registryEq : (publishParent incoming state).registry = state.registry := by
    unfold publishParent acquire; split <;> rfl
  change releasePrevious old index (publishParent incoming state) = some after at completed
  unfold releasePrevious at completed
  rw [targetEq] at completed
  split at completed
  · rename_i outgoing
    have beforePositive : 0 < owners state := by
      simp only [owners, parent, outgoing, decide_true, ↓reduceIte]; omega
    apply TargetTopology.pending_release_restores_validity (publishParent incoming state) after index _ arena
      (shapeEq ▸ valid.shape.trans (decide_eq_true beforePositive))
      (by rw [registryEq, targetEq]; exact valid.live.trans (decide_eq_true beforePositive)) completed
    change OwnershipCounters.get encoding (acquire incoming state).counter () = _
    rw [acquired, valid.counted]
    simp only [owns, ite_eq_left outgoing] at balance
    exact balance.symm
  · rename_i outgoing
    simp only [Option.some.injEq] at completed
    subst after
    have countEq : Counted (publishParent incoming state) := by
      change OwnershipCounters.get encoding (acquire incoming state).counter () = _
      rw [acquired, valid.counted]
      simp only [owns, ite_eq_right outgoing, Nat.add_zero] at balance
      exact balance.symm
    refine ⟨countEq, arena, ?_, ?_⟩
    · rw [shapeEq]
      by_cases incomingOld : incoming = .strong state.target
      · have live := incomingLive incomingOld
        have beforePositive := of_decide_eq_true (valid.live.symm.trans live)
        have afterPositive : 0 < owners (publishParent incoming state) := by
          simp only [owns, ite_eq_right outgoing, ite_eq_left incomingOld, Nat.add_zero] at balance
          omega
        rw [decide_eq_true afterPositive]
        exact valid.shape.trans (decide_eq_true beforePositive)
      · have same : owners (publishParent incoming state) = owners state := by
          simpa only [owns, ite_eq_right outgoing, ite_eq_right incomingOld, Nat.add_zero] using balance
        rw [same]; exact valid.shape
    · rw [registryEq, targetEq]
      by_cases incomingOld : incoming = .strong state.target
      · have positive : 0 < owners (publishParent incoming state) := by
          simp only [owns, ite_eq_right outgoing, ite_eq_left incomingOld, Nat.add_zero] at balance
          omega
        rw [decide_eq_true positive]; exact incomingLive incomingOld
      · have same : owners (publishParent incoming state) = owners state := by
          simpa only [owns, ite_eq_right outgoing, ite_eq_right incomingOld, Nat.add_zero] using balance
        rw [same]; exact valid.live

theorem replacement_keeps_identity_and_published_parent (state after : Core)
    (old incoming : WeakSlots.Value) (index : Nat)
    (completed : replaceParent old incoming index state = some after) :
    after.target = state.target ∧ after.parent = decide (incoming = .strong state.target) := by
  unfold replaceParent releasePrevious at completed
  have target : (publishParent incoming state).target = state.target := by
    unfold publishParent acquire; split <;> rfl
  have parent : (publishParent incoming state).parent = decide (incoming = .strong state.target) := rfl
  split at completed
  · exact ⟨(TargetTopology.release_preserves_identity_and_other_registry_bits _ after index completed).1.trans target,
      (TargetTopology.release_keeps_parent_bit _ after index completed).trans parent⟩
  · simp only [Option.some.injEq] at completed
    subst after
    exact ⟨target, parent⟩

end PerlLocal.TargetCopies
