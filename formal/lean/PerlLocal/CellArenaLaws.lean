import PerlLocal.HolderDetach
import PerlLocal.CellOwners

/-! Scalar occupancy under the shared holder kernel, independent of object
payload finalization. A detached value is forwarded to its owning dispatcher. -/
namespace PerlLocal.CellArenaLaws

def Coherent (keys : OwnershipCounters.Encoding Nat) (cells : CellOwners.Cells)
    (holders : OwnershipCounters.Table) : Prop :=
  ∀ cell, (CellOwners.lookup cells cell).isSome = decide (0 < OwnershipCounters.get keys holders cell)

def kernel (keys : OwnershipCounters.Encoding Nat) (holders : OwnershipCounters.Table)
    (cell : Nat) (cells : CellOwners.Cells) :=
  HolderDetach.release keys holders cell cells CellOwners.lookup (fun storage location => storage.set location none)

theorem successful_release_preserves_occupancy (keys : OwnershipCounters.Encoding Nat)
    (holders : OwnershipCounters.Table) (cells : CellOwners.Cells) (cell : Nat)
    (result : HolderDetach.Result CellOwners.Cells WeakSlots.Value)
    (valid : Coherent keys cells holders) (completed : kernel keys holders cell cells = some result) :
    Coherent keys result.storage result.holders := by
  have delta := HolderDetach.successful_detachment_decrements_only_its_cell keys holders cell cells
    CellOwners.lookup (fun storage location => storage.set location none) result completed
  have last := HolderDetach.successful_detachment_has_one_counter_decrement keys holders cell cells
    CellOwners.lookup (fun storage location => storage.set location none) result completed
  have cases := HolderDetach.successful_detachment_storage_cases keys holders cell cells
    CellOwners.lookup (fun storage location => storage.set location none) result completed
  cases cases with
  | inl nonfinal =>
      intro query
      rw [nonfinal.2]
      by_cases same : query = cell
      · subst query
        have notOne : OwnershipCounters.get keys holders cell ≠ 1 := by
          intro one
          have impossible := last.2.mpr one
          rw [nonfinal.1] at impossible
          cases impossible
        have beforePositive : 0 < OwnershipCounters.get keys holders cell := by have count := last.1; omega
        have afterPositive : 0 < OwnershipCounters.get keys result.holders cell := by have count := last.1; omega
        rw [valid cell, decide_eq_true beforePositive, decide_eq_true afterPositive]
      · have sameCount : OwnershipCounters.get keys result.holders query = OwnershipCounters.get keys holders query := by
          simpa only [ite_eq_right same, Nat.add_zero] using delta query
        rw [sameCount]; exact valid query
  | inr final =>
      rcases final with ⟨value, detached, loaded, erased⟩
      have one := last.2.mp (by rw [detached]; rfl)
      have zero : OwnershipCounters.get keys result.holders cell = 0 := by have count := last.1; omega
      have inside := CellOwners.occupied_location_is_within_table cells cell value loaded
      intro query
      rw [erased]
      by_cases same : query = cell
      · subst query
        rw [CellOwners.lookup_set_here _ _ _ inside, zero]
        rfl
      · have sameCount : OwnershipCounters.get keys result.holders query = OwnershipCounters.get keys holders query := by
          simpa only [ite_eq_right same, Nat.add_zero] using delta query
        rw [CellOwners.lookup_set_elsewhere _ cell query none (Ne.symm same), sameCount]
        exact valid query

theorem positive_holder_release_is_total (keys : OwnershipCounters.Encoding Nat)
    (holders : OwnershipCounters.Table) (cells : CellOwners.Cells) (cell : Nat)
    (valid : Coherent keys cells holders) (positive : 0 < OwnershipCounters.get keys holders cell) :
    ∃ result, kernel keys holders cell cells = some result := by
  cases released : OwnershipCounters.release keys holders cell with
  | none =>
      have zero := (OwnershipCounters.release_fails_exactly_at_zero keys holders cell).mp released
      have impossible : False := by omega
      exact False.elim impossible
  | some pair =>
      rcases pair with ⟨counter, last⟩
      cases last with
      | false => exact ⟨_, HolderDetach.nonfinal_release_keeps_storage keys holders counter cell cells
          CellOwners.lookup (fun storage location => storage.set location none) released⟩
      | true =>
          have existsValue : (CellOwners.lookup cells cell).isSome = true :=
            (valid cell).trans (decide_eq_true positive)
          cases loaded : CellOwners.lookup cells cell with
          | none => rw [loaded] at existsValue; cases existsValue
          | some value => exact ⟨_, HolderDetach.final_release_returns_actual_contents_after_tombstoning keys
              holders counter cell cells CellOwners.lookup (fun storage location => storage.set location none)
              value released loaded⟩

theorem surviving_cell_keeps_its_actual_payload (keys : OwnershipCounters.Encoding Nat)
    (holders : OwnershipCounters.Table) (cells : CellOwners.Cells) (cell query : Nat)
    (result : HolderDetach.Result CellOwners.Cells WeakSlots.Value)
    (valid : Coherent keys result.storage result.holders)
    (completed : kernel keys holders cell cells = some result)
    (remaining : 0 < OwnershipCounters.get keys result.holders query) :
    CellOwners.lookup result.storage query = CellOwners.lookup cells query := by
  have cases := HolderDetach.successful_detachment_storage_cases keys holders cell cells
    CellOwners.lookup (fun storage location => storage.set location none) result completed
  cases cases with
  | inl nonfinal => rw [nonfinal.2]
  | inr final =>
      rcases final with ⟨value, _, loaded, erased⟩
      have inside := CellOwners.occupied_location_is_within_table cells cell value loaded
      have different : cell ≠ query := by
        intro same
        subst query
        have selected := valid cell
        rw [erased, CellOwners.lookup_set_here _ _ _ inside, decide_eq_true remaining] at selected
        cases selected
      rw [erased, CellOwners.lookup_set_elsewhere _ cell query none different]

def detachedOwner (target : WeakSlots.Handle) : Option WeakSlots.Value → Nat
  | none => 0
  | some value => WeakSlots.owns target value

/-- Only the value returned by final cell detachment can remove a referent
owner. Extra cell aliases never multiply that occupied value's ownership. -/
theorem detached_payload_accounts_for_the_only_removed_owner (keys : OwnershipCounters.Encoding Nat)
    (holders : OwnershipCounters.Table) (cells : CellOwners.Cells) (cell : Nat)
    (result : HolderDetach.Result CellOwners.Cells WeakSlots.Value) (target : WeakSlots.Handle)
    (completed : kernel keys holders cell cells = some result) :
    CellOwners.cellCount target cells = CellOwners.cellCount target result.storage +
      detachedOwner target result.detached := by
  have cases := HolderDetach.successful_detachment_storage_cases keys holders cell cells
    CellOwners.lookup (fun storage location => storage.set location none) result completed
  cases cases with
  | inl nonfinal => rw [nonfinal.1, nonfinal.2]; exact (Nat.add_zero _).symm
  | inr final =>
      rcases final with ⟨value, detached, loaded, erased⟩
      have balance := CellOwners.replacing_cell_changes_only_its_value_ownership cells cell value none target loaded
      rw [detached, erased]
      simpa only [CellOwners.entryOwns, detachedOwner, Nat.add_zero] using balance


def Subheap (before after : CellOwners.Cells) : Prop :=
  ∀ cell value, CellOwners.lookup after cell = some value → CellOwners.lookup before cell = some value

theorem detachment_erases_without_replacing_payloads (keys : OwnershipCounters.Encoding Nat)
    (holders : OwnershipCounters.Table) (cells : CellOwners.Cells) (cell : Nat)
    (result : HolderDetach.Result CellOwners.Cells WeakSlots.Value)
    (completed : kernel keys holders cell cells = some result) : Subheap cells result.storage := by
  have cases := HolderDetach.successful_detachment_storage_cases keys holders cell cells
    CellOwners.lookup (fun storage location => storage.set location none) result completed
  cases cases with
  | inl nonfinal => rw [nonfinal.2]; exact fun _ _ loaded => loaded
  | inr final =>
      rcases final with ⟨old, _, loaded, erased⟩
      have inside := CellOwners.occupied_location_is_within_table cells cell old loaded
      intro query value present
      rw [erased] at present
      by_cases same : query = cell
      · subst query
        rw [CellOwners.lookup_set_here _ _ _ inside] at present
        cases present
      · rw [CellOwners.lookup_set_elsewhere _ cell query none (Ne.symm same)] at present
        exact present

theorem all_cells_implies_payload_lookup (cells : CellOwners.Cells)
    (predicate : Option WeakSlots.Value → Bool) (all : cells.all predicate = true)
    (cell : Nat) (value : WeakSlots.Value) (loaded : CellOwners.lookup cells cell = some value) :
    predicate (some value) = true := by
  induction cells generalizing cell with
  | nil => cases loaded
  | cons head rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at all
      cases cell with
      | zero =>
          cases head with
          | none => cases loaded
          | some original => cases loaded; exact all.1
      | succ cell => exact ih all.2 cell loaded

theorem payload_lookups_imply_all_cells (cells : CellOwners.Cells)
    (predicate : Option WeakSlots.Value → Bool) (absent : predicate none = true)
    (all : ∀ cell value, CellOwners.lookup cells cell = some value → predicate (some value) = true) :
    cells.all predicate = true := by
  induction cells with
  | nil => rfl
  | cons head rest ih =>
      have first : predicate head = true := by
        cases head with
        | none => exact absent
        | some value => exact all 0 value rfl
      have tail : rest.all predicate = true := ih (fun cell value loaded => all (cell + 1) value loaded)
      rw [List.all_cons, first, tail]
      rfl

theorem erasure_preserves_all_scalar_admission (before after : CellOwners.Cells)
    (predicate : Option WeakSlots.Value → Bool) (absent : predicate none = true)
    (admitted : before.all predicate = true) (subheap : Subheap before after) : after.all predicate = true := by
  apply payload_lookups_imply_all_cells after predicate absent
  intro cell value loaded
  exact all_cells_implies_payload_lookup before predicate admitted cell value (subheap cell value loaded)


theorem occupied_replacement_keeps_scalar_occupancy (keys : OwnershipCounters.Encoding Nat)
    (cells : CellOwners.Cells) (holders : OwnershipCounters.Table) (cell : Nat)
    (old value : WeakSlots.Value) (valid : Coherent keys cells holders)
    (loaded : CellOwners.lookup cells cell = some old) :
    Coherent keys (cells.set cell (some value)) holders := by
  have inside := CellOwners.occupied_location_is_within_table cells cell old loaded
  intro query
  by_cases same : query = cell
  · subst query
    rw [CellOwners.lookup_set_here _ _ _ inside]
    have occupied : (CellOwners.lookup cells cell).isSome = true := by rw [loaded]; rfl
    exact ((valid cell).symm.trans occupied).symm
  · rw [CellOwners.lookup_set_elsewhere _ cell query (some value) (Ne.symm same)]
    exact valid query

theorem occupied_replacement_preserves_scalar_admission (cells : CellOwners.Cells)
    (cell : Nat) (old value : WeakSlots.Value) (predicate : Option WeakSlots.Value → Bool)
    (loaded : CellOwners.lookup cells cell = some old) (absent : predicate none = true)
    (before : cells.all predicate = true) (incoming : predicate (some value) = true) :
    (cells.set cell (some value)).all predicate = true := by
  have inside := CellOwners.occupied_location_is_within_table cells cell old loaded
  apply payload_lookups_imply_all_cells _ predicate absent
  intro query actual present
  by_cases same : query = cell
  · subst query
    rw [CellOwners.lookup_set_here _ _ _ inside] at present
    cases present
    exact incoming
  · rw [CellOwners.lookup_set_elsewhere _ cell query (some value) (Ne.symm same)] at present
    exact all_cells_implies_payload_lookup cells predicate before query actual present


end PerlLocal.CellArenaLaws
