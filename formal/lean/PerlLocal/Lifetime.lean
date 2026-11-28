import Std

/-! Logical strong-reference owners for a bounded nonresurrecting object slice.
These owners are reference VALUE slots, not scalar-cell handle occurrences or
physical persistent-tree nodes. DESTROY is an invocation event here; arbitrary
destructor execution, cycles and global teardown remain separate. -/
namespace PerlLocal.Lifetime

-- Keep the decidable Nat equality instance constructive; the generic Std
-- ordering-derived instance carries stronger axioms than this kernel allows.
local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl

local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

inductive Value where
  | text (value : String)
  | object (identity : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | output (value : String)
  | destroy (identity : Nat) (visibleSlot : Value) (weakAlive : Bool)
  deriving DecidableEq, Repr

structure State where
  slot : Value
  saved : List Value := []
  escaped : List Value := []
  weak : List Nat := []
  events : List Event := []
  deriving DecidableEq, Repr

def owns (identity : Nat) : Value → Nat
  | .text _ => 0
  | .object object => if object = identity then 1 else 0

def count (identity : Nat) : List Value → Nat
  | [] => 0
  | value :: rest => owns identity value + count identity rest

def ownerValues (state : State) : List Value := state.slot :: (state.saved ++ state.escaped)

def strongCount (state : State) (identity : Nat) : Nat := count identity (ownerValues state)

/-- Called after the old ownership edge has been removed. Logs IDs as ghost
observations; logging does not acquire a language-level reference. -/
def release (old : Value) (state : State) : State := match old with
  | .text _ => state
  | .object identity => if strongCount state identity = 0 then
      { state with events := state.events ++ [.destroy identity state.slot (state.weak.contains identity)], weak := state.weak.filter (fun object => object != identity) }
    else state

def emit (value : String) (state : State) : State :=
  { state with events := state.events ++ [.output value] }

def assign (value : Value) (state : State) : State := release state.slot { state with slot := value }

def enterLocal (value : Value) (state : State) : State :=
  { state with slot := value, saved := state.slot :: state.saved }

def leaveLocal (state : State) : Option State := match state.saved with
  | [] => none
  | old :: rest => some (release state.slot { state with slot := old, saved := rest })

def captureValue (state : State) : State := { state with escaped := state.slot :: state.escaped }

def dropValue (state : State) : Option State := match state.escaped with
  | [] => none
  | value :: rest => some (release value { state with escaped := rest })

theorem count_append (identity : Nat) (first last : List Value) :
    count identity (first ++ last) = count identity first + count identity last := by
  induction first with
  | nil => simp [count]
  | cons value rest ih => simp [count, ih, Nat.add_assoc]

theorem release_preserves_owner_values (old : Value) (state : State) :
    ownerValues (release old state) = ownerValues state := by
  cases old with
  | text value => rfl
  | object identity =>
      by_cases zero : strongCount state identity = 0
      · rw [release, ite_eq_left zero]; rfl
      · rw [release, ite_eq_right zero]

theorem release_preserves_strong_counts (old : Value) (state : State) (identity : Nat) :
    strongCount (release old state) identity = strongCount state identity := by
  simp [strongCount, release_preserves_owner_values]

/-- Saving the old slot moves its ownership into the saved frame. It neither
releases that owner nor adds a second copy of the saved reference. -/
theorem local_entry_adds_only_the_new_value_owner (value : Value) (state : State) (identity : Nat) :
    strongCount (enterLocal value state) identity = owns identity value + strongCount state identity := by
  simp [strongCount, ownerValues, enterLocal, count]

theorem local_entry_never_invokes_destruction (value : Value) (state : State) :
    (enterLocal value state).events = state.events := rfl

/-- Restoring the saved owner removes exactly one temporary value owner. -/
theorem local_exit_removes_only_the_temporary_owner (state : State) (saved : Value) (rest : List Value)
    (pending : state.saved = saved :: rest) (identity : Nat) :
    strongCount state identity = owns identity state.slot +
      strongCount (release state.slot { state with slot := saved, saved := rest }) identity := by
  rw [release_preserves_strong_counts]
  simp [strongCount, ownerValues, pending, count]

theorem local_exit_restores_before_destroy (state : State) (saved : Value) (rest : List Value) (identity : Nat)
    (pending : state.saved = saved :: rest) (temporary : state.slot = .object identity)
    (lastOwner : strongCount { state with slot := saved, saved := rest } identity = 0) :
    leaveLocal state = some { state with slot := saved, saved := rest, weak := state.weak.filter (fun object => object != identity), events := state.events ++ [.destroy identity saved (state.weak.contains identity)] } := by
  simp only [leaveLocal, pending, release, temporary, lastOwner, ite_eq_left]

theorem surviving_alias_postpones_local_destruction (state : State) (saved : Value) (rest : List Value) (identity : Nat)
    (pending : state.saved = saved :: rest) (temporary : state.slot = .object identity)
    (survives : 0 < strongCount { state with slot := saved, saved := rest } identity) :
    leaveLocal state = some { state with slot := saved, saved := rest } := by
  simp only [leaveLocal, pending, release, temporary, ite_eq_right (Nat.ne_of_gt survives)]

theorem value_capture_adds_one_owner (state : State) (identity : Nat) :
    strongCount (captureValue state) identity = strongCount state identity + owns identity state.slot := by
  simp [strongCount, ownerValues, captureValue, count, count_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem repeated_aliases_are_distinct_owners :
    strongCount { slot := .text "base", escaped := [.object 7, .object 7] } 7 = 2 := by decide

/-- Replacing a slot publishes its new value before releasing the old owner. -/
theorem last_owner_overwrite_invokes_destroy_in_new_context (state : State) (value : Value) (identity : Nat)
    (old : state.slot = .object identity) (lastOwner : strongCount { state with slot := value } identity = 0) :
    assign value state = { state with slot := value, weak := state.weak.filter (fun object => object != identity), events := state.events ++ [.destroy identity value (state.weak.contains identity)] } := by
  simp only [assign, old, release, lastOwner, ite_eq_left]

/-- Last-owner escape release uses the current restored slot, not the context
where the escaped value was captured. -/
theorem last_escaped_owner_release_invokes_destroy (state : State) (identity : Nat) (rest : List Value)
    (held : state.escaped = .object identity :: rest)
    (lastOwner : strongCount { state with escaped := rest } identity = 0) :
    dropValue state = some { state with escaped := rest, weak := state.weak.filter (fun object => object != identity), events := state.events ++ [.destroy identity state.slot (state.weak.contains identity)] } := by
  simp only [dropValue, held, release, lastOwner, ite_eq_left]

/-- Moving an already retained task/continuation between workers does not
acquire/release a logical owner. This is an administrative operation. -/
structure Scheduled where
  work : State
  worker : Nat
  paused : Bool := false

def suspend (scheduled : Scheduled) : Scheduled := { scheduled with paused := true }
def resume (worker : Nat) (scheduled : Scheduled) : Scheduled := { scheduled with worker, paused := false }

theorem suspension_and_migration_preserve_owners_and_events (scheduled : Scheduled) (worker identity : Nat) :
    (resume worker (suspend scheduled)).work = scheduled.work ∧
    strongCount (resume worker (suspend scheduled)).work identity = strongCount scheduled.work identity := by
  exact ⟨rfl, rfl⟩

/-- Convert the most recently retained strong reference to a weak one. Last
strong-owner release can invoke destruction during this operation. -/
def weakenValue (state : State) : Option State := match state.escaped with
  | .object identity :: rest => some (release (.object identity)
      { state with escaped := rest, weak := identity :: state.weak })
  | _ => none

/-- Plain assignment from a live weak slot creates a new strong value owner. -/
def copyWeak (identity : Nat) (state : State) : Option State :=
  if state.weak.contains identity then some { state with escaped := .object identity :: state.escaped } else none

theorem weak_slots_do_not_own_objects (state : State) (weak : List Nat) (identity : Nat) :
    strongCount { state with weak } identity = strongCount state identity := rfl

theorem copying_a_live_weak_value_adds_a_strong_owner (state : State) (identity : Nat)
    (live : identity ∈ state.weak) :
    copyWeak identity state = some { state with escaped := .object identity :: state.escaped } ∧
    strongCount { state with escaped := .object identity :: state.escaped } identity = strongCount state identity + 1 := by
  constructor
  · simp only [copyWeak, List.contains_iff_mem.mpr live, ↓reduceIte]
  · simp only [strongCount, ownerValues, count, count_append, owns, ↓reduceIte]
    omega

theorem weakening_last_owner_invokes_destroy_before_weak_clear (state : State) (identity : Nat) (rest : List Value)
    (held : state.escaped = .object identity :: rest)
    (lastOwner : strongCount { state with escaped := rest } identity = 0) :
    weakenValue state = some { state with escaped := rest, weak := state.weak.filter (fun object => object != identity), events := state.events ++ [.destroy identity state.slot true] } := by
  have zero : strongCount { state with escaped := rest, weak := identity :: state.weak } identity = 0 := lastOwner
  simp only [weakenValue, held, release, zero, ↓reduceIte, List.filter_cons, bne_self_eq_false,
    Bool.false_eq_true, List.contains_cons, beq_self_eq_true, Bool.true_or]

theorem last_release_clears_all_weak_slots (state : State) (identity : Nat)
    (lastOwner : strongCount state identity = 0) :
    identity ∉ (release (.object identity) state).weak := by
  simp only [release, lastOwner, ↓reduceIte]
  intro member
  have invalid := (List.mem_filter.mp member).2
  simp only [bne_self_eq_false, Bool.false_eq_true] at invalid

/-- Stable states are outside the atomic destructor observation: every weak
observer still present targets an object with at least one strong owner. -/
def StableWeak (state : State) : Prop := ∀ identity ∈ state.weak, 0 < strongCount state identity

def MayDangleOnly (old : Value) (state : State) : Prop :=
  ∀ identity ∈ state.weak, 0 < strongCount state identity ∨ old = .object identity

theorem release_restores_weak_validity (old : Value) (state : State) (allowed : MayDangleOnly old state) :
    StableWeak (release old state) := by
  cases old with
  | text value =>
      intro identity member
      rcases allowed identity member with positive | impossible
      · exact positive
      · cases impossible
  | object object =>
      by_cases zero : strongCount state object = 0
      · rw [release, ite_eq_left zero]
        intro identity member
        have filtered := List.mem_filter.mp member
        rcases allowed identity filtered.1 with positive | same
        · exact positive
        · cases same
          simp only [bne_self_eq_false, Bool.false_eq_true] at filtered
          exact False.elim filtered.2
      · rw [release, ite_eq_right zero]
        intro identity member
        rcases allowed identity member with positive | same
        · exact positive
        · cases same; exact Nat.pos_of_ne_zero zero

theorem nonmatching_value_owns_zero (identity : Nat) (old : Value) (different : old ≠ .object identity) : owns identity old = 0 := by
  cases old with
  | text value => rfl
  | object object =>
      have distinct : object ≠ identity := fun same => different (congrArg Value.object same)
      simp only [owns, ite_eq_right distinct]

/-- Removing one strong owner can invalidate weak observers only for that
owner's referent. Other weak targets retain their former live strong owner. -/
theorem owner_removal_limits_weak_invalidation (before after : State) (old : Value) (valid : StableWeak before)
    (origins : ∀ identity ∈ after.weak, identity ∈ before.weak ∨ old = .object identity)
    (counts : ∀ identity, strongCount before identity ≤ strongCount after identity + owns identity old) :
    MayDangleOnly old after := by
  intro identity member
  rcases origins identity member with original | removed
  · by_cases same : old = .object identity
    · exact Or.inr same
    · have positive := valid identity original
      have decreased := counts identity
      rw [nonmatching_value_owns_zero identity old same] at decreased
      exact Or.inl (Nat.lt_of_lt_of_le positive (by simpa only [Nat.add_zero] using decreased))
  · exact Or.inr removed

theorem local_entry_preserves_weak_validity (state : State) (value : Value) (valid : StableWeak state) :
    StableWeak (enterLocal value state) := by
  intro identity member
  rw [local_entry_adds_only_the_new_value_owner]
  exact Nat.lt_of_lt_of_le (valid identity member) (Nat.le_add_left _ _)

theorem value_capture_preserves_weak_validity (state : State) (valid : StableWeak state) : StableWeak (captureValue state) := by
  intro identity member
  rw [value_capture_adds_one_owner]
  exact Nat.lt_of_lt_of_le (valid identity member) (Nat.le_add_right _ _)

theorem assignment_preserves_weak_validity (state : State) (value : Value) (valid : StableWeak state) :
    StableWeak (assign value state) := by
  apply release_restores_weak_validity
  apply owner_removal_limits_weak_invalidation state _ state.slot valid
  · intro identity member; exact Or.inl member
  · intro identity
    simp only [strongCount, ownerValues, count]
    omega

theorem local_exit_preserves_weak_validity (state result : State) (valid : StableWeak state)
    (restored : leaveLocal state = some result) : StableWeak result := by
  cases saved : state.saved with
  | nil => simp only [leaveLocal, saved] at restored; cases restored
  | cons old rest =>
      simp only [leaveLocal, saved, Option.some.injEq] at restored
      subst result
      apply release_restores_weak_validity
      apply owner_removal_limits_weak_invalidation state _ state.slot valid
      · intro identity member; exact Or.inl member
      · intro identity
        simp only [strongCount, ownerValues, saved, List.cons_append, count]
        omega

theorem dropping_value_preserves_weak_validity (state result : State) (valid : StableWeak state)
    (dropped : dropValue state = some result) : StableWeak result := by
  cases escaped : state.escaped with
  | nil => simp only [dropValue, escaped] at dropped; cases dropped
  | cons old rest =>
      simp only [dropValue, escaped, Option.some.injEq] at dropped
      subst result
      apply release_restores_weak_validity
      apply owner_removal_limits_weak_invalidation state _ old valid
      · intro identity member; exact Or.inl member
      · intro identity
        simp only [strongCount, ownerValues, escaped, count, count_append]
        omega

theorem weakening_value_preserves_weak_validity (state result : State) (valid : StableWeak state)
    (weakened : weakenValue state = some result) : StableWeak result := by
  cases escaped : state.escaped with
  | nil => simp only [weakenValue, escaped] at weakened; cases weakened
  | cons old rest =>
      cases old with
      | text value => simp only [weakenValue, escaped] at weakened; cases weakened
      | object object =>
          simp only [weakenValue, escaped, Option.some.injEq] at weakened
          subst result
          apply release_restores_weak_validity
          apply owner_removal_limits_weak_invalidation state _ (.object object) valid
          · intro identity member
            simp only [List.mem_cons] at member
            rcases member with same | member
            · exact Or.inr (congrArg Value.object same.symm)
            · exact Or.inl member
          · intro identity
            simp only [strongCount, ownerValues, escaped, count, count_append]
            omega

theorem stable_weak_copy_targets_a_live_object (state : State) (identity : Nat) (valid : StableWeak state)
    (present : identity ∈ state.weak) : 0 < strongCount state identity := valid identity present

theorem weak_copy_preserves_weak_validity (state result : State) (identity : Nat) (valid : StableWeak state)
    (copied : copyWeak identity state = some result) : StableWeak result := by
  by_cases present : state.weak.contains identity = true
  · simp only [copyWeak, present, ↓reduceIte, Option.some.injEq] at copied
    subst result
    intro object member
    have positive := valid object member
    simp only [strongCount, ownerValues, count, count_append] at positive ⊢
    omega
  · simp only [copyWeak, present] at copied
    cases copied

theorem output_preserves_weak_validity (state : State) (value : String) (valid : StableWeak state) :
    StableWeak (emit value state) := valid

end PerlLocal.Lifetime
