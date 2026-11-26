import PerlLocal.Places
import PerlLocal.Views
import PerlLocal.Switching

/-! A lexical hash element can change aggregate-reference kind under local.
The lexical binding supplies a hash identity; entry access then consults the
continuation's radix view. This is an explicit access model, not a parser. -/

namespace PerlLocal.AggregateViews
open Places

inductive Datum where
  | undef
  | integer (value : Int)
  | text (value : String)
  | arrayRef (object : ObjectId)
  | hashRef (object : ObjectId)
  deriving DecidableEq, Repr

structure Heap where
  entries : BaseEntries
  cells : Loc → Datum
  arrays : ObjectId → List Datum

abbrev View := Views.Tree Entry
abbrev Encoding := Place → List Bool

def entry (heap : Heap) (encoding : Encoding) (view : View) (place : Place) : Entry :=
  (Views.get view (encoding place)).getD (heap.entries place)

def readHash (heap : Heap) (encoding : Encoding) (view : View)
    (object : ObjectId) (key : String) : Datum :=
  match entry heap encoding view (.hashElement object key) with
  | .cell location => heap.cells location
  | _ => .undef

/-- This law is independent of the selected value's kind and the hash's name,
lexical scope, nesting depth, size or incoming aliases. The temporary cell is
already initialized; allocation/freshness remains a separate obligation. -/
theorem redirected_hash_element_reads_temporary
    (heap : Heap) (encoding : Encoding) (view : View)
    (object : ObjectId) (key : String) (temporary : Loc) :
    readHash heap encoding
      (Views.put view (encoding (.hashElement object key)) (.cell temporary)) object key =
      heap.cells temporary := by
  simp [readHash, entry, Views.get_put_here]

theorem distinct_place_keeps_entry
    (heap : Heap) (encoding : Encoding) (view : View)
    (target other : Place) (temporary : Loc) (distinct : encoding target ≠ encoding other) :
    entry heap encoding (Views.put view (encoding target) (.cell temporary)) other =
      entry heap encoding view other := by
  simp [entry, Views.get_put_elsewhere view (encoding target) (encoding other) (.cell temporary) distinct]

def exampleEncoding : Encoding := fun place =>
  if place = .hashElement 10 "bar" then [false] else [true]

/-- Only two places are queried here; this deliberately is not a global
collision-free interner. The general unrelated-place law requires distinct keys. -/
def exampleHeap : Heap where
  entries := fun place =>
    if place = .hashElement 10 "bar" then .cell 0
    else if place = .hashElement 30 "a" then .cell 2 else .absent
  cells := fun location =>
    if location = 0 then .arrayRef 20
    else if location = 1 then .hashRef 30
    else if location = 2 then .text "b" else .undef
  arrays := fun object => if object = 20 then [.integer 1, .integer 2, .integer 3] else []

def original : View := .empty
def localized : View := Views.put original (exampleEncoding (.hashElement 10 "bar")) (.cell 1)

def nestedA (heap : Heap) (view : View) : Datum :=
  match readHash heap exampleEncoding view 10 "bar" with
  | .hashRef object => readHash heap exampleEncoding view object "a"
  | _ => .undef

/-- The caller's lexical %foo and a reference to it both carry object ID 10.
An old array reference carries ID 20 and does not re-evaluate foo{bar}. -/
theorem lexical_hash_can_localize_array_reference_to_hash_reference :
    readHash exampleHeap exampleEncoding original 10 "bar" = .arrayRef 20 ∧
    readHash exampleHeap exampleEncoding localized 10 "bar" = .hashRef 30 ∧
    nestedA exampleHeap localized = .text "b" ∧
    exampleHeap.arrays 20 = [.integer 1, .integer 2, .integer 3] := by decide

def retained : Switching.Machine View View Unit String where
  pool := fun task =>
    if task = 0 then { view := original, cleanup := [], code := () }
    else { view := localized, cleanup := [original], code := () }
  selected := 0
  providerEvents := []

def selectedBar (machine : Switching.Machine View View Unit String) : Datum :=
  readHash exampleHeap exampleEncoding (machine.pool machine.selected).view 10 "bar"

theorem selecting_continuation_selects_aggregate_kind (schedule : List Nat) :
    let machine := Switching.switches schedule retained
    selectedBar (Switching.select 0 machine) = .arrayRef 20 ∧
    selectedBar (Switching.select 1 machine) = .hashRef 30 := by
  have kept := Switching.arbitrary_switches_preserve_continuations schedule retained
  dsimp [selectedBar, Switching.select]
  rw [kept]
  exact ⟨rfl, rfl⟩

/-- Two continuations retain incompatible views of the SAME lexical hash
object, through any finite switching sequence. The array/hash payloads live
in the same heap, which this selection operation never modifies or clones. -/
theorem arbitrary_switches_keep_both_aggregate_views (schedule : List Nat) :
    let machine := Switching.switches schedule retained
    readHash exampleHeap exampleEncoding (machine.pool 0).view 10 "bar" = .arrayRef 20 ∧
    readHash exampleHeap exampleEncoding (machine.pool 1).view 10 "bar" = .hashRef 30 ∧
    nestedA exampleHeap (machine.pool 1).view = .text "b" ∧
    (machine.pool 1).cleanup = [original] ∧ machine.providerEvents = [] := by
  have kept := Switching.arbitrary_switches_preserve_continuations schedule retained
  have silent := Switching.arbitrary_switches_run_no_callbacks schedule retained
  dsimp only
  rw [kept, silent]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Restoration uses the saved view with the current heap, so writes through
an old array reference survive. This is not a heap snapshot or rollback. -/
theorem restored_view_uses_current_array (current : ObjectId → List Datum) :
    readHash { exampleHeap with arrays := current } exampleEncoding original 10 "bar" = .arrayRef 20 ∧
    ({ exampleHeap with arrays := current } : Heap).arrays 20 = current 20 := by
  exact ⟨rfl, rfl⟩

theorem localization_copies_only_entry_key_path (view : View) (encoding : Encoding)
    (object : ObjectId) (key : String) :
    Views.newNodes view (encoding (.hashElement object key)) =
      (encoding (.hashElement object key)).length + 1 :=
  Views.put_only_copies_key_path view _

def arrayText (values : List Datum) : String := String.intercalate "," (values.map fun value =>
  match value with | .integer value => toString value | _ => "?")

def localLine (view : View) : String :=
  let old := readHash exampleHeap exampleEncoding original 10 "bar"
  let oldContents := match old with
    | .arrayRef object => arrayText (exampleHeap.arrays object)
    | _ => "wrong"
  let kind := match readHash exampleHeap exampleEncoding view 10 "bar" with
    | .hashRef _ => "HASH" | .arrayRef _ => "ARRAY" | _ => "?"
  let value := match nestedA exampleHeap view with | .text value => value | _ => "?"
  s!"{kind}:{value}:{oldContents}\n"

def restoredLine : String :=
  match (retained.pool 1).cleanup with
  | [] => "missing cleanup\n"
  | saved :: _ =>
      match readHash exampleHeap exampleEncoding saved 10 "bar" with
      | .arrayRef object => s!"ARRAY:{arrayText (exampleHeap.arrays object)}\n"
      | _ => "wrong\n"

end PerlLocal.AggregateViews
