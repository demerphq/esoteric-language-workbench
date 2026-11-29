import PerlLocal.OwnershipCounters

/-! Shared scalar-cell detachment, independent of referent destruction policy.
A last holder loads and tombstones the cell, returning its actual old value.
The outer Option records failure; detached=none means successful nonfinal drop. -/
namespace PerlLocal.HolderDetach

structure Result (Storage Payload : Type) where
  holders : OwnershipCounters.Table
  storage : Storage
  detached : Option Payload

def release (encoding : OwnershipCounters.Encoding Key) (holders : OwnershipCounters.Table)
    (cell : Key) (storage : Storage) (load : Storage → Key → Option Payload)
    (erase : Storage → Key → Storage) : Option (Result Storage Payload) :=
  (OwnershipCounters.release encoding holders cell).bind fun (holders, last) =>
    if last then (load storage cell).map fun value => { holders, storage := erase storage cell, detached := some value }
    else some { holders, storage, detached := none }

theorem nonfinal_release_keeps_storage (encoding : OwnershipCounters.Encoding Key)
    (holders after : OwnershipCounters.Table) (cell : Key) (storage : Storage)
    (load : Storage → Key → Option Payload) (erase : Storage → Key → Storage)
    (released : OwnershipCounters.release encoding holders cell = some (after, false)) :
    release encoding holders cell storage load erase = some { holders := after, storage, detached := none } := by
  simp only [release, released, Option.bind_some, Bool.false_eq_true, ↓reduceIte]

theorem final_release_returns_actual_contents_after_tombstoning (encoding : OwnershipCounters.Encoding Key)
    (holders after : OwnershipCounters.Table) (cell : Key) (storage : Storage)
    (load : Storage → Key → Option Payload) (erase : Storage → Key → Storage) (value : Payload)
    (released : OwnershipCounters.release encoding holders cell = some (after, true))
    (loaded : load storage cell = some value) :
    release encoding holders cell storage load erase = some {
      holders := after, storage := erase storage cell, detached := some value } := by
  simp only [release, released, Option.bind_some, ↓reduceIte, loaded, Option.map_some]

theorem successful_detachment_has_one_counter_decrement [DecidableEq Key]
    (encoding : OwnershipCounters.Encoding Key) (holders : OwnershipCounters.Table) (cell : Key)
    (storage : Storage) (load : Storage → Key → Option Payload) (erase : Storage → Key → Storage)
    (after : Result Storage Payload) (completed : release encoding holders cell storage load erase = some after) :
    OwnershipCounters.get encoding after.holders cell + 1 = OwnershipCounters.get encoding holders cell ∧
    (after.detached.isSome = true ↔ OwnershipCounters.get encoding holders cell = 1) := by
  unfold release at completed
  cases released : OwnershipCounters.release encoding holders cell with
  | none => simp only [released, Option.bind_none] at completed; cases completed
  | some pair =>
      rcases pair with ⟨counter, last⟩
      have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
        encoding holders counter cell last released
      simp only [released, Option.bind_some] at completed
      cases last with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
          subst after
          exact ⟨by simpa only [↓reduceIte] using delta.2.1 cell, delta.2.2⟩
      | true =>
          simp only [↓reduceIte, Option.map_eq_some_iff] at completed
          rcases completed with ⟨value, _, same⟩
          cases same
          exact ⟨by simpa only [↓reduceIte] using delta.2.1 cell, delta.2.2⟩

theorem successful_detachment_storage_cases (encoding : OwnershipCounters.Encoding Key)
    (holders : OwnershipCounters.Table) (cell : Key) (storage : Storage)
    (load : Storage → Key → Option Payload) (erase : Storage → Key → Storage)
    (after : Result Storage Payload) (completed : release encoding holders cell storage load erase = some after) :
    (after.detached = none ∧ after.storage = storage) ∨
    (∃ value, after.detached = some value ∧ load storage cell = some value ∧ after.storage = erase storage cell) := by
  unfold release at completed
  cases released : OwnershipCounters.release encoding holders cell with
  | none => simp only [released, Option.bind_none] at completed; cases completed
  | some pair =>
      rcases pair with ⟨counter, last⟩
      simp only [released, Option.bind_some] at completed
      cases last with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
          subst after
          exact Or.inl ⟨rfl, rfl⟩
      | true =>
          simp only [↓reduceIte, Option.map_eq_some_iff] at completed
          rcases completed with ⟨value, loaded, same⟩
          cases same
          exact Or.inr ⟨value, rfl, loaded, rfl⟩

theorem successful_detachment_decrements_only_its_cell [DecidableEq Key]
    (encoding : OwnershipCounters.Encoding Key) (holders : OwnershipCounters.Table)
    (cell : Key) (storage : Storage) (load : Storage → Key → Option Payload)
    (erase : Storage → Key → Storage) (result : Result Storage Payload)
    (completed : release encoding holders cell storage load erase = some result) :
    ∀ query, OwnershipCounters.get encoding result.holders query +
      (if query = cell then 1 else 0) = OwnershipCounters.get encoding holders query := by
  unfold release at completed
  cases released : OwnershipCounters.release encoding holders cell with
  | none => simp only [released, Option.bind_none] at completed; cases completed
  | some pair =>
      rcases pair with ⟨counter, last⟩
      have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
        encoding holders counter cell last released
      simp only [released, Option.bind_some] at completed
      cases last with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
          subst result
          exact delta.2.1
      | true =>
          simp only [↓reduceIte, Option.map_eq_some_iff] at completed
          rcases completed with ⟨value, _, same⟩
          cases same
          exact delta.2.1


end PerlLocal.HolderDetach
