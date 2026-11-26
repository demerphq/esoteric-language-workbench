import PerlLocal.Places
import PerlLocal.Views

/-! Sequential refinement for ONE localized ordinary hash entry, with an
arbitrary finite sequence of entry writes/deletions/replacements. Other
localizers, callbacks and external concurrent rebinding are not inferred. -/

namespace PerlLocal.HashLocal
open Places

def setEntry (entries : BaseEntries) (place : Place) (entry : Entry) : BaseEntries :=
  fun query => if query = place then entry else entries query

structure Edit where
  place : Place
  entry : Entry

def ordinaryEdits : BaseEntries → List Edit → BaseEntries
  | entries, [] => entries
  | entries, edit :: rest => ordinaryEdits (setEntry entries edit.place edit.entry) rest

structure LocalView where
  base : BaseEntries
  target : Place
  temporary : Entry

def flatten (view : LocalView) : BaseEntries :=
  setEntry view.base view.target view.temporary

def editView (view : LocalView) (edit : Edit) : LocalView :=
  if edit.place = view.target then { view with temporary := edit.entry }
  else { view with base := setEntry view.base edit.place edit.entry }

def viewEdits : LocalView → List Edit → LocalView
  | view, [] => view
  | view, edit :: rest => viewEdits (editView view edit) rest

theorem editing_view_matches_effective_entry_write (view : LocalView) (edit : Edit) :
    flatten (editView view edit) = setEntry (flatten view) edit.place edit.entry := by
  funext query
  by_cases target : edit.place = view.target
  · by_cases atTarget : query = view.target <;>
      simp [flatten, editView, setEntry, target, atTarget]
  · by_cases atEdit : query = edit.place
    · subst query
      simp [flatten, editView, setEntry, target]
    · simp [flatten, editView, setEntry, target, atEdit]

theorem view_edits_refine_sequential_edits (view : LocalView) (edits : List Edit) :
    flatten (viewEdits view edits) = ordinaryEdits (flatten view) edits := by
  induction edits generalizing view with
  | nil => rfl
  | cons edit rest ih =>
      simp only [viewEdits, ordinaryEdits]
      rw [ih, editing_view_matches_effective_entry_write]

theorem view_edit_does_not_change_saved_target (view : LocalView) (edit : Edit) :
    (editView view edit).base (editView view edit).target = view.base view.target := by
  by_cases target : edit.place = view.target
  · simp [editView, target]
  · simp [editView, target, setEntry, Ne.symm target]

theorem edits_preserve_target_identity (view : LocalView) (edits : List Edit) :
    (viewEdits view edits).target = view.target := by
  induction edits generalizing view with
  | nil => rfl
  | cons edit rest ih =>
      simp only [viewEdits]
      rw [ih]
      simp [editView]
      split <;> rfl

theorem edits_preserve_saved_binding (view : LocalView) (edits : List Edit) :
    (viewEdits view edits).base view.target = view.base view.target := by
  induction edits generalizing view with
  | nil => rfl
  | cons edit rest ih =>
      have target := edits_preserve_target_identity view [edit]
      change (editView view edit).target = view.target at target
      simp only [viewEdits]
      rw [← target, ih, view_edit_does_not_change_saved_target, target]

/-- Sequential restore writes ONLY the saved target binding. The view's base
already retains that binding; unrelated body changes remain in the base. -/
theorem dropping_view_matches_sequential_saved_binding_restoration
    (view : LocalView) (edits : List Edit) :
    (viewEdits view edits).base =
      setEntry (ordinaryEdits (flatten view) edits) view.target (view.base view.target) := by
  rw [← view_edits_refine_sequential_edits]
  funext query
  have kept := edits_preserve_saved_binding view edits
  have target := edits_preserve_target_identity view edits
  by_cases atTarget : query = view.target
  · subst query
    simp [setEntry, kept]
  · simp [flatten, setEntry, target, atTarget]

/-- A concrete radix put implements the same point update for any key.
An interner must separately map live canonical places to collision-free keys. -/
theorem radix_put_implements_entry_redirection (tree : Views.Tree Entry)
    (base : List Bool → Entry) (key query : List Bool) (entry : Entry) :
    (Views.get (Views.put tree key entry) query).getD (base query) =
      if query = key then entry else (Views.get tree query).getD (base query) := by
  by_cases same : query = key
  · subst query
    simp [Views.get_put_here]
  · rw [Views.get_put_elsewhere tree key query entry (Ne.symm same)]
    simp [same]

def exampleEntries : BaseEntries := fun place =>
  if place = .hashElement 7 "x" then .cell 0
  else if place = .hashElement 7 "y" then .cell 3
  else if place = .hashElement 8 "child" then .object 7
  else .absent

def exampleView : LocalView :=
  { base := exampleEntries, target := .hashElement 7 "x", temporary := .cell 1 }

def exampleEdits : List Edit := [
  { place := .hashElement 7 "y", entry := .absent },
  { place := .hashElement 7 "z", entry := .cell 4 },
  { place := .hashElement 7 "x", entry := .absent },
  { place := .hashElement 7 "x", entry := .cell 2 },
  { place := .hashElement 9 "x", entry := .cell 5 },
  { place := .hashElement 8 "child", entry := .object 9 }]

theorem nested_path_rebinding_does_not_retarget_restoration :
    (viewEdits exampleView exampleEdits).base (.hashElement 7 "x") = .cell 0 ∧
    (viewEdits exampleView exampleEdits).base (.hashElement 7 "y") = .absent ∧
    (viewEdits exampleView exampleEdits).base (.hashElement 7 "z") = .cell 4 ∧
    (viewEdits exampleView exampleEdits).base (.hashElement 8 "child") = .object 9 := by
  decide

def exampleStore : Store :=
  write (fun location =>
    if location = 0 then .integer 10
    else if location = 1 then .integer 20
    else if location = 2 then .integer 30
    else if location = 3 then .integer 40
    else if location = 4 then .integer 50
    else if location = 5 then .integer 99
    else .undef) 0 (.integer 11)

def entryValue (entries : BaseEntries) (place : Place) : Value :=
  match entries place with
  | .cell location => exampleStore location
  | _ => .undef

def childValue (entries : BaseEntries) : Value :=
  match entries (.hashElement 8 "child") with
  | .object child => entryValue entries (.hashElement child "x")
  | _ => .undef

def oldReference : Entry := exampleEntries (.hashElement 7 "x")
def temporaryReference : Entry := exampleView.temporary

def capturedValue : Entry → Value
  | .cell location => exampleStore location
  | _ => .undef

theorem hash_entry_observations :
    entryValue (flatten (viewEdits exampleView exampleEdits)) (.hashElement 7 "x") = .integer 30 ∧
    childValue (flatten (viewEdits exampleView exampleEdits)) = .integer 99 ∧
    entryValue (viewEdits exampleView exampleEdits).base (.hashElement 7 "x") = .integer 11 ∧
    capturedValue oldReference = .integer 11 ∧
    capturedValue temporaryReference = .integer 20 := by decide

end PerlLocal.HashLocal
