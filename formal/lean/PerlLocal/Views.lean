import Std

/-! A concrete persistent radix view, independent of total heap size.
Keys are already canonicalized/interned places. Encoding arbitrary Perl
lvalues as those keys is a separate obligation, not assumed solved here. -/

namespace PerlLocal.Views

inductive Tree (α : Type) where
  | empty
  | node (value : Option α) (zero one : Tree α)
  deriving Repr

def get : Tree α → List Bool → Option α
  | .empty, _ => none
  | .node value _ _, [] => value
  | .node _ zero one, bit :: rest => get (if bit then one else zero) rest

def put : Tree α → List Bool → α → Tree α
  | .empty, [], value => .node (some value) .empty .empty
  | .empty, false :: rest, value => .node none (put .empty rest value) .empty
  | .empty, true :: rest, value => .node none .empty (put .empty rest value)
  | .node _ zero one, [], value => .node (some value) zero one
  | .node here zero one, false :: rest, value => .node here (put zero rest value) one
  | .node here zero one, true :: rest, value => .node here zero (put one rest value)

/-- Prune a node after point removal when it has neither a value nor children. -/
def compact (value : Option α) (zero one : Tree α) : Tree α :=
  match value, zero, one with
  | none, .empty, .empty => .empty
  | _, _, _ => .node value zero one

def erase : Tree α → List Bool → Tree α
  | .empty, _ => .empty
  | .node _ zero one, [] => compact none zero one
  | .node value zero one, false :: rest => compact value (erase zero rest) one
  | .node value zero one, true :: rest => compact value zero (erase one rest)

theorem compact_keeps_lookup (value : Option α) (zero one : Tree α) (key : List Bool) :
    get (compact value zero one) key = get (.node value zero one) key := by
  cases value <;> cases zero <;> cases one <;> cases key <;> simp [compact, get]

theorem erased_key_falls_through (tree : Tree α) (key : List Bool) :
    get (erase tree key) key = none := by
  induction key generalizing tree with
  | nil => cases tree <;> simp [erase, get, compact_keeps_lookup]
  | cons bit rest ih =>
      cases tree with
      | empty => rfl
      | node value zero one =>
          cases bit <;> simp [erase, compact_keeps_lookup, get, ih]

theorem erasing_keeps_other_lookup (tree : Tree α) (key other : List Bool)
    (different : key ≠ other) : get (erase tree key) other = get tree other := by
  induction key generalizing tree other with
  | nil =>
      cases other with
      | nil => exact False.elim (different rfl)
      | cons bit rest => cases bit <;> cases tree <;> simp [erase, compact_keeps_lookup, get]
  | cons bit rest ih =>
      cases other with
      | nil => cases bit <;> cases tree <;> simp [erase, compact_keeps_lookup, get]
      | cons otherBit otherRest =>
          cases bit <;> cases otherBit <;> cases tree <;>
            simp_all [erase, compact_keeps_lookup, get]

/-- A temporary path in an empty view leaves no retained empty branch chain. -/
theorem erasing_singleton_returns_empty (key : List Bool) (value : α) :
    erase (put .empty key value) key = .empty := by
  induction key with
  | nil => rfl
  | cons bit rest ih => cases bit <;> simp [put, erase, ih, compact]

/-- Count visited key-path nodes; compaction inspects a fixed number of tags
per visit. Reclamation and last-owner teardown remain separate costs. -/
def eraseCost : Tree α → List Bool → Nat
  | .empty, _ => 1
  | .node _ _ _, [] => 1
  | .node _ zero one, bit :: rest => 1 + eraseCost (if bit then one else zero) rest

theorem erase_visits_at_most_key_path (tree : Tree α) (key : List Bool) :
    eraseCost tree key ≤ key.length + 1 := by
  induction key generalizing tree with
  | nil => cases tree <;> simp [eraseCost]
  | cons bit rest ih =>
      cases tree with
      | empty => simp [eraseCost]
      | node value zero one =>
          cases bit with
          | false => simpa [eraseCost, Nat.add_comm] using Nat.add_le_add_left (ih zero) 1
          | true => simpa [eraseCost, Nat.add_comm] using Nat.add_le_add_left (ih one) 1

/-- One RAM node visit, not elapsed time or memory reclamation. -/
def getCost : Tree α → List Bool → Nat
  | .empty, _ => 1
  | .node _ _ _, [] => 1
  | .node _ zero one, bit :: rest => 1 + getCost (if bit then one else zero) rest

/-- `put` constructs exactly one path, sharing all untouched branches. -/
def newNodes : Tree α → List Bool → Nat
  | _, [] => 1
  | .empty, _ :: rest => 1 + newNodes (Tree.empty : Tree α) rest
  | .node _ zero one, bit :: rest => 1 + newNodes (if bit then one else zero) rest

theorem get_put_here (tree : Tree α) (key : List Bool) (value : α) :
    get (put tree key value) key = some value := by
  induction key generalizing tree with
  | nil => cases tree <;> rfl
  | cons bit rest ih =>
      cases bit <;> cases tree <;> simp [get, put, ih]

theorem get_put_elsewhere (tree : Tree α) (key other : List Bool) (value : α)
    (different : key ≠ other) : get (put tree key value) other = get tree other := by
  induction key generalizing tree other with
  | nil =>
      cases other with
      | nil => exact False.elim (different rfl)
      | cons bit rest => cases bit <;> cases tree <;> simp [get, put]
  | cons bit rest ih =>
      cases other with
      | nil => cases bit <;> cases tree <;> rfl
      | cons otherBit otherRest =>
          cases bit <;> cases otherBit <;> cases tree <;> simp_all [get, put]

theorem put_only_copies_key_path (tree : Tree α) (key : List Bool) :
    newNodes tree key = key.length + 1 := by
  induction key generalizing tree with
  | nil => cases tree <;> rfl
  | cons bit rest ih =>
      cases bit <;> cases tree <;> simp [newNodes, ih, Nat.add_comm, Nat.add_left_comm]

theorem lookup_visits_at_most_key_path (tree : Tree α) (key : List Bool) :
    getCost tree key ≤ key.length + 1 := by
  induction key generalizing tree with
  | nil => cases tree <;> simp [getCost]
  | cons bit rest ih =>
      cases tree with
      | empty => simp [getCost]
      | node here zero one =>
          cases bit with
          | false => simpa [getCost, Nat.add_comm] using Nat.add_le_add_left (ih zero) 1
          | true => simpa [getCost, Nat.add_comm] using Nat.add_le_add_left (ih one) 1

theorem bounded_update (tree : Tree α) (key : List Bool) (width : Nat)
    (bounded : key.length ≤ width) : newNodes tree key ≤ width + 1 := by
  rw [put_only_copies_key_path]
  omega

theorem bounded_lookup (tree : Tree α) (key : List Bool) (width : Nat)
    (bounded : key.length ≤ width) : getCost tree key ≤ width + 1 := by
  have path := lookup_visits_at_most_key_path tree key
  omega

def updateMany : Tree α → List (List Bool × α) → Tree α
  | tree, [] => tree
  | tree, (key, value) :: rest => updateMany (put tree key value) rest

def totalNewNodes : Tree α → List (List Bool × α) → Nat
  | _, [] => 0
  | tree, (key, value) :: rest => newNodes tree key + totalNewNodes (put tree key value) rest

/-- K bounded-width localizations construct at most K*(W+1) nodes,
regardless of total store size or the size of unreachable/unmodified graphs. -/
theorem total_sparse_view_growth (tree : Tree α) (updates : List (List Bool × α))
    (width : Nat) (bounded : ∀ pair ∈ updates, pair.1.length ≤ width) :
    totalNewNodes tree updates ≤ updates.length * (width + 1) := by
  induction updates generalizing tree with
  | nil => simp [totalNewNodes]
  | cons pair rest ih =>
      obtain ⟨key, value⟩ := pair
      have here := bounded_update tree key width (bounded (key, value) (by simp))
      have tail := ih (put tree key value) (by
        intro pair member
        exact bounded pair (List.mem_cons_of_mem (key, value) member))
      simp only [totalNewNodes, List.length_cons, Nat.succ_mul]
      omega

end PerlLocal.Views
