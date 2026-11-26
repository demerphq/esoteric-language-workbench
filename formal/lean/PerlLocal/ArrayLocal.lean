import Std

/-! Existing ordinary array entries, with selector rebasing after body edits.
Out-of-range/extension cases return none: they are not silently modeled as
no-ops. Elements are logical cell handles, not copied scalar values. -/

namespace PerlLocal.ArrayLocal

inductive Selector where
  | fromStart (index : Nat)
  | fromEnd (distance : Nat)
  deriving DecidableEq, Repr

def resolveIndex : Selector → Nat → Option Nat
  | .fromStart index, length => if index < length then some index else none
  | .fromEnd distance, length =>
      if 0 < distance ∧ distance ≤ length then some (length - distance) else none

def getAt : List α → Nat → Option α
  | [], _ => none
  | head :: _, 0 => some head
  | _ :: tail, index + 1 => getAt tail index

def replace : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: tail, 0, value => value :: tail
  | head :: tail, index + 1, value => head :: replace tail index value

structure Saved (α : Type) where
  selector : Selector
  previous : α
  deriving DecidableEq, Repr

def enter (selector : Selector) (temporary : α) (array : List α) :
    Option (List α × Saved α) := do
  let index ← resolveIndex selector array.length
  let previous ← getAt array index
  return (replace array index temporary, { selector, previous })

def restore (saved : Saved α) (current : List α) : Option (List α) := do
  let index ← resolveIndex saved.selector current.length
  return replace current index saved.previous

theorem resolved_index_is_in_range (selector : Selector) (length index : Nat)
    (resolved : resolveIndex selector length = some index) : index < length := by
  cases selector <;> simp only [resolveIndex] at resolved
  all_goals split at resolved <;> simp_all <;> omega

theorem replace_keeps_length (array : List α) (index : Nat) (value : α) :
    (replace array index value).length = array.length := by
  induction array generalizing index with
  | nil => rfl
  | cons head tail ih => cases index <;> simp [replace, ih]

theorem replace_selects_new_cell (array : List α) (index : Nat) (value : α)
    (valid : index < array.length) : getAt (replace array index value) index = some value := by
  induction array generalizing index with
  | nil => simp at valid
  | cons head tail ih =>
      cases index with
      | zero => rfl
      | succ index =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at valid
          exact ih index valid

theorem replace_preserves_other_position (array : List α) (index other : Nat)
    (value : α) (distinct : other ≠ index) :
    getAt (replace array index value) other = getAt array other := by
  induction array generalizing index other with
  | nil => rfl
  | cons head tail ih =>
      cases index <;> cases other <;> simp_all [replace, getAt]

theorem restoration_uses_current_selector (saved : Saved α) (array : List α) (index : Nat)
    (resolved : resolveIndex saved.selector array.length = some index) :
    restore saved array = some (replace array index saved.previous) ∧
    getAt (replace array index saved.previous) index = some saved.previous := by
  constructor
  · simp [restore, resolved]
  · exact replace_selects_new_cell array index saved.previous
      (resolved_index_is_in_range saved.selector array.length index resolved)

def positiveSaved : Saved Nat := { selector := .fromStart 2, previous := 2 }
def negativeSaved : Saved Nat := { selector := .fromEnd 2, previous := 2 }

def shiftedBody : List Nat := ([0, 1, 20, 3].drop 1) ++ [4]
def grownBody : List Nat := [0, 1, 20, 3] ++ [4]

theorem positive_index_restore_after_shift :
    enter (.fromStart 2) 20 [0, 1, 2, 3] = some ([0, 1, 20, 3], positiveSaved) ∧
    shiftedBody = [1, 20, 3, 4] ∧
    restore positiveSaved shiftedBody = some [1, 20, 2, 4] := by decide

theorem negative_index_is_rebased_after_growth :
    enter (.fromEnd 2) 20 [0, 1, 2, 3] = some ([0, 1, 20, 3], negativeSaved) ∧
    restore negativeSaved grownBody = some [0, 1, 20, 2, 4] ∧
    replace grownBody 2 2 ≠ [0, 1, 20, 2, 4] := by decide

end PerlLocal.ArrayLocal
