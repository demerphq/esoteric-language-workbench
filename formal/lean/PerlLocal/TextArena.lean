import PerlLocal.HolderDetach
import PerlLocal.CellOwners
import PerlLocal.CounterRelease

/-! Shared text cells with maintained holder counts. Positivity matches occupied
storage independently of any particular root inventory. Shape detachment consumes
actual holder occurrences, including duplicates, through HolderDetach. -/
namespace PerlLocal.TextArena

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

structure State where
  cells : CellOwners.Cells
  holders : OwnershipCounters.Table

def count (keys : OwnershipCounters.Encoding Nat) (state : State) (cell : Nat) : Nat :=
  OwnershipCounters.get keys state.holders cell

def Coherent (keys : OwnershipCounters.Encoding Nat) (state : State) : Prop :=
  (∀ cell, (∃ value, CellOwners.lookup state.cells cell = some value) ↔ 0 < count keys state cell) ∧
  (∀ cell value, CellOwners.lookup state.cells cell = some value → ∃ text, value = .text text)

def release (keys : OwnershipCounters.Encoding Nat) (cell : Nat) (state : State) : Option State :=
  (HolderDetach.release keys state.holders cell state.cells CellOwners.lookup
    (fun cells location => cells.set location none)).bind fun result =>
    match result.detached with
    | none | some (.text _) => some { cells := result.storage, holders := result.holders }
    | _ => none

def releaseMany (keys : OwnershipCounters.Encoding Nat) : List Nat → State → Option State
  | [], state => some state
  | cell :: rest, state => (release keys cell state).bind (releaseMany keys rest)

def fresh (keys : OwnershipCounters.Encoding Nat) (text : String) (state : State) : State := {
  cells := state.cells ++ [some (.text text)]
  holders := OwnershipCounters.acquire keys state.holders state.cells.length }

def capture (keys : OwnershipCounters.Encoding Nat) (cell : Nat) (state : State) : Option State :=
  (CellOwners.lookup state.cells cell).map fun _ => { state with holders := OwnershipCounters.acquire keys state.holders cell }

def write (cell : Nat) (text : String) (state : State) : Option State :=
  (CellOwners.lookup state.cells cell).map fun _ => { state with cells := state.cells.set cell (some (.text text)) }

theorem count_after_fresh (keys : OwnershipCounters.Encoding Nat) (state : State) (text : String) (query : Nat) :
    count keys (fresh keys text state) query = count keys state query + if query = state.cells.length then 1 else 0 :=
  OwnershipCounters.acquiring_updates_exactly_one_count keys state.holders state.cells.length query

theorem fresh_preserves_coherence (keys : OwnershipCounters.Encoding Nat) (state : State) (text : String)
    (valid : Coherent keys state) : Coherent keys (fresh keys text state) := by
  constructor
  · intro cell
    rw [count_after_fresh]
    change (∃ value, CellOwners.lookup (state.cells ++ [some (.text text)]) cell = some value) ↔ _
    rw [CellOwners.lookup_append_new_cell]
    by_cases same : cell = state.cells.length
    · have zero : count keys state cell = 0 := by
        by_cases positive : 0 < count keys state cell
        · rcases (valid.1 cell).mpr positive with ⟨value, occupied⟩
          have inside := CellOwners.occupied_location_is_within_table state.cells cell value occupied
          rw [same] at inside
          have impossible : False := Nat.lt_irrefl _ inside
          exact False.elim impossible
        · omega
      simp only [ite_eq_left same, zero]
      exact ⟨fun _ => by decide, fun _ => ⟨.text text, rfl⟩⟩
    · simp only [ite_eq_right same, Nat.add_zero]
      exact valid.1 cell
  · intro cell value loaded
    change CellOwners.lookup (state.cells ++ [some (.text text)]) cell = some value at loaded
    rw [CellOwners.lookup_append_new_cell] at loaded
    split at loaded
    · cases loaded; exact ⟨text, rfl⟩
    · exact valid.2 cell value loaded

theorem release_is_total_and_preserves_coherence (keys : OwnershipCounters.Encoding Nat) (state : State)
    (cell : Nat) (valid : Coherent keys state) (positive : 0 < count keys state cell) :
    ∃ after, release keys cell state = some after ∧ Coherent keys after ∧
      ∀ query, count keys after query + (if query = cell then 1 else 0) = count keys state query := by
  rcases (valid.1 cell).mpr positive with ⟨value, occupied⟩
  rcases valid.2 cell value occupied with ⟨text, same⟩
  subst value
  have inside := CellOwners.occupied_location_is_within_table state.cells cell (.text text) occupied
  cases released : OwnershipCounters.release keys state.holders cell with
  | none =>
      have zero := (OwnershipCounters.release_fails_exactly_at_zero keys state.holders cell).mp released
      have impossible : False := by change 0 < OwnershipCounters.get keys state.holders cell at positive; omega
      exact False.elim impossible
  | some pair =>
      rcases pair with ⟨counter, last⟩
      have delta := OwnershipCounters.successful_release_decrements_exactly_one_count keys state.holders counter cell last released
      cases last with
      | false =>
          let after : State := { state with holders := counter }
          have notOne : count keys state cell ≠ 1 := by
            intro one
            have impossible := delta.2.2.mpr one
            cases impossible
          refine ⟨after, ?_, ?_, delta.2.1⟩
          · rw [release, HolderDetach.nonfinal_release_keeps_storage keys _ counter cell state.cells _ _ released]
            rfl
          · refine ⟨?_, valid.2⟩
            intro query
            have counts := delta.2.1 query
            by_cases equal : query = cell
            · have both : 0 < count keys after query := by
                change 0 < OwnershipCounters.get keys counter query
                simp only [ite_eq_left equal] at counts
                subst query
                change OwnershipCounters.get keys state.holders cell ≠ 1 at notOne
                change 0 < OwnershipCounters.get keys state.holders cell at positive
                omega
              exact ⟨fun _ => both, fun _ => (valid.1 query).mpr (by subst query; exact positive)⟩
            · have same : count keys after query = count keys state query := by
                change OwnershipCounters.get keys counter query = OwnershipCounters.get keys state.holders query
                simpa only [ite_eq_right equal, Nat.add_zero] using counts
              rw [same]; exact valid.1 query
      | true =>
          let after : State := { cells := state.cells.set cell none, holders := counter }
          refine ⟨after, ?_, ?_, delta.2.1⟩
          · rw [release, HolderDetach.final_release_returns_actual_contents_after_tombstoning
              keys _ counter cell state.cells _ _ (.text text) released occupied]
            rfl
          · constructor
            · intro query
              have counts := delta.2.1 query
              by_cases equal : query = cell
              · have zero : count keys after query = 0 := by
                  have one := delta.2.2.mp rfl
                  simp only [ite_eq_left equal] at counts
                  subst query
                  change OwnershipCounters.get keys counter cell = 0
                  omega
                change (∃ value, CellOwners.lookup (state.cells.set cell none) query = some value) ↔ _
                subst query
                rw [CellOwners.lookup_set_here _ _ _ inside, zero]
                constructor
                · rintro ⟨_, impossible⟩; cases impossible
                · intro impossible; exact False.elim (Nat.not_lt_zero _ impossible)
              · have sameCount : count keys after query = count keys state query := by
                  change OwnershipCounters.get keys counter query = OwnershipCounters.get keys state.holders query
                  simpa only [ite_eq_right equal, Nat.add_zero] using counts
                change (∃ value, CellOwners.lookup (state.cells.set cell none) query = some value) ↔ _
                rw [CellOwners.lookup_set_elsewhere _ cell query none (Ne.symm equal), sameCount]
                exact valid.1 query
            · intro query value loaded
              change CellOwners.lookup (state.cells.set cell none) query = some value at loaded
              by_cases equal : query = cell
              · subst query
                rw [CellOwners.lookup_set_here _ _ _ inside] at loaded
                cases loaded
              · rw [CellOwners.lookup_set_elsewhere _ cell query none (Ne.symm equal)] at loaded
                exact valid.2 query value loaded

theorem batch_detachment_consumes_occurrences (keys : OwnershipCounters.Encoding Nat)
    (pending : List Nat) (state : State) (base : Nat → Nat)
    (valid : Coherent keys state)
    (counts : ∀ query, count keys state query = base query + OwnershipCounters.occurrences query pending) :
    ∃ after, releaseMany keys pending state = some after ∧ Coherent keys after ∧
      ∀ query, count keys after query = base query := by
  induction pending generalizing state with
  | nil =>
      refine ⟨state, rfl, valid, ?_⟩
      intro query
      simpa only [OwnershipCounters.occurrences, Nat.add_zero] using counts query
  | cons cell rest ih =>
      have positive : 0 < count keys state cell := by
        rw [counts]
        simp only [OwnershipCounters.occurrences, ↓reduceIte]
        omega
      rcases release_is_total_and_preserves_coherence keys state cell valid positive with ⟨next, executed, safe, delta⟩
      have remaining : ∀ query, count keys next query = base query + OwnershipCounters.occurrences query rest := by
        intro query
        have before := counts query
        have after := delta query
        simp only [OwnershipCounters.occurrences] at before
        omega
      rcases ih next safe remaining with ⟨after, completed, safe, exactCount⟩
      exact ⟨after, by simp only [releaseMany, executed, Option.bind_some, completed], safe, exactCount⟩

theorem capture_preserves_coherence_and_adds_one_holder (keys : OwnershipCounters.Encoding Nat)
    (state after : State) (cell : Nat) (valid : Coherent keys state)
    (completed : capture keys cell state = some after) : Coherent keys after ∧
      ∀ query, count keys after query = count keys state query + if query = cell then 1 else 0 := by
  unfold capture at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨value, loaded, same⟩
  cases same
  have positive := (valid.1 cell).mp ⟨value, loaded⟩
  refine ⟨⟨?_, valid.2⟩, OwnershipCounters.acquiring_updates_exactly_one_count keys state.holders cell⟩
  intro query
  change (∃ value, CellOwners.lookup state.cells query = some value) ↔
    0 < OwnershipCounters.get keys (OwnershipCounters.acquire keys state.holders cell) query
  rw [OwnershipCounters.acquiring_updates_exactly_one_count]
  by_cases equal : query = cell
  · simp only [ite_eq_left equal]
    exact ⟨fun _ => by omega, fun _ => by subst query; exact ⟨value, loaded⟩⟩
  · simp only [ite_eq_right equal, Nat.add_zero]
    exact valid.1 query

theorem write_preserves_coherence_and_counts (keys : OwnershipCounters.Encoding Nat)
    (state after : State) (cell : Nat) (text : String) (valid : Coherent keys state)
    (completed : write cell text state = some after) : Coherent keys after ∧
      ∀ query, count keys after query = count keys state query := by
  unfold write at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨old, loaded, same⟩
  cases same
  have inside := CellOwners.occupied_location_is_within_table state.cells cell old loaded
  have positive := (valid.1 cell).mp ⟨old, loaded⟩
  refine ⟨⟨?_, ?_⟩, fun _ => rfl⟩
  · intro query
    change (∃ value, CellOwners.lookup (state.cells.set cell (some (.text text))) query = some value) ↔ 0 < count keys state query
    by_cases equal : query = cell
    · subst query
      rw [CellOwners.lookup_set_here _ _ _ inside]
      exact ⟨fun _ => positive, fun _ => ⟨.text text, rfl⟩⟩
    · rw [CellOwners.lookup_set_elsewhere _ cell query _ (Ne.symm equal)]
      exact valid.1 query
  · intro query value found
    change CellOwners.lookup (state.cells.set cell (some (.text text))) query = some value at found
    by_cases equal : query = cell
    · subst query
      rw [CellOwners.lookup_set_here _ _ _ inside] at found
      cases found
      exact ⟨text, rfl⟩
    · rw [CellOwners.lookup_set_elsewhere _ cell query _ (Ne.symm equal)] at found
      exact valid.2 query value found

theorem release_keeps_surviving_payload (keys : OwnershipCounters.Encoding Nat) (state after : State)
    (cell query : Nat) (safe : Coherent keys after) (completed : release keys cell state = some after)
    (remaining : 0 < count keys after query) :
    CellOwners.lookup after.cells query = CellOwners.lookup state.cells query := by
  unfold release at completed
  cases detached : HolderDetach.release keys state.holders cell state.cells CellOwners.lookup
      (fun cells location => cells.set location none) with
  | none => simp only [detached, Option.bind_none] at completed; cases completed
  | some result =>
      have storageCases := HolderDetach.successful_detachment_storage_cases keys state.holders cell state.cells
        CellOwners.lookup (fun cells location => cells.set location none) result detached
      simp only [detached, Option.bind_some] at completed
      cases storageCases with
      | inl unchanged =>
          simp only [unchanged.1, Option.some.injEq] at completed
          subst after
          change CellOwners.lookup result.storage query = _
          rw [unchanged.2]
      | inr removed =>
          rcases removed with ⟨value, payload, loaded, storage⟩
          cases value with
          | undef => simp only [payload] at completed; cases completed
          | strong _ => simp only [payload] at completed; cases completed
          | weak _ => simp only [payload] at completed; cases completed
          | text text =>
              simp only [payload, Option.some.injEq] at completed
              subst after
              have inside := CellOwners.occupied_location_is_within_table state.cells cell (.text text) loaded
              by_cases equal : query = cell
              · subst query
                rcases (safe.1 cell).mpr remaining with ⟨value, occupied⟩
                change CellOwners.lookup result.storage cell = some value at occupied
                rw [storage, CellOwners.lookup_set_here _ _ _ inside] at occupied
                cases occupied
              · change CellOwners.lookup result.storage query = _
                rw [storage, CellOwners.lookup_set_elsewhere _ cell query none (Ne.symm equal)]

theorem batch_keeps_all_remaining_payloads (keys : OwnershipCounters.Encoding Nat) (pending : List Nat)
    (state after : State) (base : Nat → Nat) (valid : Coherent keys state)
    (counts : ∀ query, count keys state query = base query + OwnershipCounters.occurrences query pending)
    (completed : releaseMany keys pending state = some after) (query : Nat) (remaining : 0 < base query) :
    CellOwners.lookup after.cells query = CellOwners.lookup state.cells query := by
  induction pending generalizing state with
  | nil => cases completed; rfl
  | cons cell rest ih =>
      have positive : 0 < count keys state cell := by
        rw [counts]; simp only [OwnershipCounters.occurrences, ↓reduceIte]; omega
      rcases release_is_total_and_preserves_coherence keys state cell valid positive with ⟨next, executed, safe, delta⟩
      have nextCounts : ∀ current, count keys next current = base current + OwnershipCounters.occurrences current rest := by
        intro current
        have before := counts current
        have changed := delta current
        simp only [OwnershipCounters.occurrences] at before
        omega
      have nextPositive : 0 < count keys next query := by rw [nextCounts]; omega
      have kept := release_keeps_surviving_payload keys state next cell query safe executed nextPositive
      simp only [releaseMany, executed, Option.bind_some] at completed
      exact (ih next safe nextCounts completed).trans kept

theorem fresh_keeps_every_preexisting_payload (keys : OwnershipCounters.Encoding Nat) (state : State)
    (text : String) (cell : Nat) (value : WeakSlots.Value) (occupied : CellOwners.lookup state.cells cell = some value) :
    CellOwners.lookup (fresh keys text state).cells cell = some value := by
  have inside := CellOwners.occupied_location_is_within_table state.cells cell value occupied
  have different : cell ≠ state.cells.length := Nat.ne_of_lt inside
  change CellOwners.lookup (state.cells ++ [some (.text text)]) cell = _
  rw [CellOwners.lookup_append_new_cell, ite_eq_right different]
  exact occupied

end PerlLocal.TextArena
