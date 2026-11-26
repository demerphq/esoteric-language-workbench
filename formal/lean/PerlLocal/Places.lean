import PerlLocal.Laws

/-! Canonical places must be independent of the source path used to reach an
object. This models pure binding redirection, not all aggregate/magic actions. -/

namespace PerlLocal.Places

abbrev ObjectId := Nat

inductive SlotKind where
  | scalar | array | hash | code | io | format
  deriving DecidableEq, Repr

inductive Place where
  | packageSlot (glob : ObjectId) (slot : SlotKind)
  | arrayElement (object : ObjectId) (index : Int)
  | hashElement (object : ObjectId) (key : String)
  | special (id : Nat)
  deriving DecidableEq, Repr

inductive Entry where
  | absent
  | cell (location : Loc)
  | object (id : ObjectId)
  deriving DecidableEq, Repr

abbrev BaseEntries := Place → Entry
abbrev Overlay := Place → Option Entry

def emptyOverlay : Overlay := fun _ => none

def effective (base : BaseEntries) (overlay : Overlay) (place : Place) : Entry :=
  (overlay place).getD (base place)

def redirect (overlay : Overlay) (place : Place) (entry : Entry) : Overlay :=
  fun query => if query = place then some entry else overlay query

/-- A container reference is an object identity, not a cached element cell. -/
def throughHashReference (base : BaseEntries) (overlay : Overlay)
    (reference : ObjectId) (key : String) : Entry :=
  effective base overlay (.hashElement reference key)

theorem all_aliases_to_container_see_local_element (base : BaseEntries)
    (overlay : Overlay) (first second : ObjectId) (key : String) (entry : Entry)
    (sameObject : first = second) :
    throughHashReference base (redirect overlay (.hashElement first key) entry) second key = entry := by
  subst second
  simp [throughHashReference, effective, redirect]

theorem unrelated_place_keeps_binding (base : BaseEntries) (overlay : Overlay)
    (target other : Place) (entry : Entry) (distinct : other ≠ target) :
    effective base (redirect overlay target entry) other = effective base overlay other := by
  simp [effective, redirect, distinct]

/-- `some absent` is a deletion tombstone, distinct from falling back to base. -/
theorem local_deletion_is_visible_through_container_alias (base : BaseEntries)
    (overlay : Overlay) (object : ObjectId) (key : String) :
    throughHashReference base (redirect overlay (.hashElement object key) .absent) object key = .absent := by
  simp [throughHashReference, effective, redirect]

/-- A previously captured element reference bypasses later container lookup. -/
theorem old_element_reference_does_not_follow_redirection (store : Store)
    (old temporary : Loc) (value : Value) (distinct : old ≠ temporary) :
    write store temporary value old = store old :=
  write_elsewhere store temporary old value distinct

/-- Restoration uses the saved binding view with the *current* store. -/
theorem restored_element_keeps_alias_write (base : BaseEntries) (saved : Overlay)
    (object : ObjectId) (key : String) (old : Loc) (store : Store) (value : Value)
    (previous : effective base saved (.hashElement object key) = .cell old) :
    ∃ restored, effective base saved (.hashElement object key) = .cell restored ∧
      write store old value restored = value := by
  exact ⟨old, previous, write_here store old value⟩

end PerlLocal.Places
