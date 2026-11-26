import Std

/-! A lower bound for installing a task view by rewriting singleton slots.
It applies to that representation, not to the existence of async `local`. -/

namespace PerlLocal.Materialization

def trueCount : List Bool → Nat
  | [] => 0
  | head :: tail => (if head then 1 else 0) + trueCount tail

def setTrue : List Bool → Nat → List Bool
  | [], _ => []
  | _ :: tail, 0 => true :: tail
  | head :: tail, index + 1 => head :: setTrue tail index

def install : List Nat → List Bool → List Bool
  | [], state => state
  | index :: rest, state => install rest (setTrue state index)

theorem one_slot_write_changes_at_most_one (state : List Bool) (index : Nat) :
    trueCount (setTrue state index) ≤ trueCount state + 1 := by
  induction state generalizing index with
  | nil => simp [setTrue, trueCount]
  | cons head tail ih =>
      cases index with
      | zero => cases head <;> simp [setTrue, trueCount, Nat.add_comm]
      | succ index =>
          have bound := ih index
          cases head <;> simp [setTrue, trueCount] <;> omega

theorem installation_work_bound (writes : List Nat) (state : List Bool) :
    trueCount (install writes state) ≤ trueCount state + writes.length := by
  induction writes generalizing state with
  | nil => simp [install]
  | cons index rest ih =>
      have one := one_slot_write_changes_at_most_one state index
      have remaining := ih (setTrue state index)
      simp only [install, List.length_cons]
      omega

theorem count_all_true (count : Nat) : trueCount (List.replicate count true) = count := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, trueCount, ih, Nat.add_comm]

theorem count_all_false (count : Nat) : trueCount (List.replicate count false) = 0 := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, trueCount, ih]

/-- N independent changed slots need at least N slot writes to materialize. -/
theorem fully_different_views_require_linear_installation (count : Nat) (writes : List Nat)
    (installed : install writes (List.replicate count false) = List.replicate count true) :
    count ≤ writes.length := by
  have bound := installation_work_bound writes (List.replicate count false)
  rw [installed, count_all_true, count_all_false] at bound
  simpa using bound

/-- A user STORE callback may make each replay observable. -/
theorem nonempty_callback_replay_is_not_silent (before : List Nat) (writes : List Nat)
    (nonempty : writes ≠ []) : before ++ writes ≠ before := by
  intro equal
  have lengths := congrArg List.length equal
  have positive : 0 < writes.length := List.length_pos_iff.mpr nonempty
  simp only [List.length_append] at lengths
  omega

end PerlLocal.Materialization
