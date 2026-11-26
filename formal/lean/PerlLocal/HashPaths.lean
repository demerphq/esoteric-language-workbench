import PerlLocal.HashAllocation

/-! Explicit evaluation of arbitrarily deep, already-existing hash-reference
paths. Path resolution costs belong to lvalue evaluation, not task selection.
Autovivification, array hops, magic and RHS evaluation order are separate. -/

namespace PerlLocal.HashPaths
open Places AggregateViews HashScopes

def resolve (heap : Heap) (encoding : Encoding) (view : View) : ObjectId → List String → Option ObjectId
  | object, [] => some object
  | object, key :: rest => match readHash heap encoding view object key with
      | .hashRef child => resolve heap encoding view child rest
      | _ => none

def target (heap : Heap) (encoding : Encoding) (view : View)
    (root : ObjectId) (parents : List String) (key : String) : Option Place :=
  (resolve heap encoding view root parents).map (fun object => .hashElement object key)

def localize (encoding : Encoding) (root : ObjectId) (parents : List String) (key : String)
    (value : Datum) (machine : HashAllocation.Machine) : Option HashAllocation.Machine :=
  (target machine.state.heap encoding machine.state.scope.view root parents key).map
    (fun place => HashAllocation.localize encoding place value machine)

theorem aliases_resolve_same_target (heap : Heap) (encoding : Encoding) (view : View)
    (first second : ObjectId) (parents : List String) (key : String) (alias : first = second) :
    target heap encoding view first parents key = target heap encoding view second parents key := by
  rw [alias]

/-- The final container is captured once; the frame stores its canonical key,
not an expression that will traverse the parent path again during unwind. -/
theorem resolved_path_installs_captured_target (encoding : Encoding) (root object : ObjectId)
    (parents : List String) (key : String) (value : Datum) (machine : HashAllocation.Machine)
    (resolved : resolve machine.state.heap encoding machine.state.scope.view root parents = some object) :
    localize encoding root parents key value machine =
      some (HashAllocation.localize encoding (.hashElement object key) value machine) := by
  simp [localize, target, resolved]

theorem resolved_path_localization_preserves_allocation (encoding : Encoding) (root : ObjectId)
    (parents : List String) (key : String) (value : Datum) (machine result : HashAllocation.Machine)
    (well : HashAllocation.WellFormed machine)
    (localized : localize encoding root parents key value machine = some result) :
    HashAllocation.WellFormed result := by
  cases resolved : resolve machine.state.heap encoding machine.state.scope.view root parents with
  | none => simp [localize, target, resolved] at localized
  | some object =>
      have same := resolved_path_installs_captured_target encoding root object parents key value machine resolved
      rw [same] at localized
      cases localized
      exact HashAllocation.localize_preserves_well_formed encoding _ value machine well

/-- Body edits may rebind every parent in the path. Restoration still affects
only the originally captured final container/key, against the current heap. -/
theorem resolved_path_restoration_does_not_rewalk_parents (encoding : Encoding) (root object : ObjectId)
    (parents : List String) (key : String) (value : Datum) (machine : HashAllocation.Machine)
    (operations : List Edit)
    (resolved : resolve machine.state.heap encoding machine.state.scope.view root parents = some object) :
    let entered := HashAllocation.localize encoding (.hashElement object key) value machine
    localize encoding root parents key value machine = some entered ∧
      (let body := edits encoding operations entered.state
       entry (HashScopes.leave body).heap encoding (HashScopes.leave body).scope.view (.hashElement object key) =
         entry machine.state.heap encoding machine.state.scope.view (.hashElement object key)) := by
  dsimp only
  exact ⟨resolved_path_installs_captured_target encoding root object parents key value machine resolved,
    leaving_after_arbitrary_edits_restores_saved_entry encoding (.hashElement object key) machine.next
      (HashAllocation.allocate value machine).state operations⟩

/-- Count one dispatch plus radix lookup per hop, with a final return step.
Each lookup visits a key path; dereferencing a logical handle is a RAM step. -/
def resolutionWork (heap : Heap) (encoding : Encoding) (view : View) : ObjectId → List String → Nat
  | _, [] => 1
  | object, key :: rest =>
      1 + Views.getCost view (encoding (.hashElement object key)) +
        (match readHash heap encoding view object key with
          | .hashRef child => resolutionWork heap encoding view child rest
          | _ => 1)

theorem path_work_bounded_by_depth (heap : Heap) (encoding : Encoding) (view : View)
    (root : ObjectId) (parents : List String) (width : Nat)
    (bounded : ∀ object key, key ∈ parents → (encoding (.hashElement object key)).length ≤ width) :
    resolutionWork heap encoding view root parents ≤ parents.length * (width + 2) + 1 := by
  induction parents generalizing root with
  | nil => simp [resolutionWork]
  | cons key rest ih =>
      have lookup := Views.bounded_lookup view (encoding (.hashElement root key)) width
        (bounded root key (by simp))
      have tail : ∀ object key, key ∈ rest → (encoding (.hashElement object key)).length ≤ width := by
        intro object key member
        exact bounded object key (List.mem_cons_of_mem _ member)
      simp only [resolutionWork, List.length_cons, Nat.succ_mul]
      cases readHash heap encoding view root key with
      | hashRef child =>
          have remaining := ih child tail
          simp only
          omega
      | undef => simp only; omega
      | integer value => simp only; omega
      | text value => simp only; omega
      | arrayRef child => simp only; omega

end PerlLocal.HashPaths
