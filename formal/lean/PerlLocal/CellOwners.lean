import PerlLocal.WeakSlots

/-! Stable scalar cells with tagged strong/weak contents. Cell holders are
bindings, saved frames and captured aliases; contents own a referent once per
occupied cell. Direct external value owners remain a separate bounded list.
No object graph, arbitrary destructors or concurrent release protocol is implied. -/
namespace PerlLocal.CellOwners
open WeakSlots
abbrev Loc := Nat
abbrev Cells := List (Option Value)

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

structure State where
  cells : Cells
  slot : Loc
  saved : List Loc := []
  captured : List Loc := []
  external : List Value := []
  ambient : List Loc := []
  ambientValues : List Value := []
  registry : Registry
  events : List Event := []

def lookup (cells : Cells) (location : Loc) : Option Value := cells[location]?.join

def holders (state : State) : List Loc := state.slot :: (state.saved ++ state.captured ++ state.ambient)

def Coherent (state : State) : Prop :=
  ∀ location, (∃ value, lookup state.cells location = some value) ↔ location ∈ holders state

/-- All handles resolve, and only the just-released location may be orphaned
between topology update and its conditional cell-content release. -/
structure PendingRelease (location : Loc) (state : State) : Prop where
  valid : ∀ current ∈ holders state, ∃ value, lookup state.cells current = some value
  complete : ∀ current, (∃ value, lookup state.cells current = some value) → current ∈ holders state ∨ current = location

def cellCount (handle : Handle) : Cells → Nat
  | [] => 0
  | none :: rest => cellCount handle rest
  | some value :: rest => owns handle value + cellCount handle rest

def strongCount (state : State) (handle : Handle) : Nat :=
  cellCount handle state.cells + WeakSlots.count handle state.external + WeakSlots.count handle state.ambientValues

def observeCell (state : State) (location : Loc) : Observed :=
  observe state.registry ((lookup state.cells location).getD .undef)

def releaseValue (old : Value) (state : State) : State := match old with
  | .strong handle => if strongCount state handle = 0 then {
      state with registry := retire state.registry handle, events := state.events ++ [.destroy handle (observeCell state state.slot)] }
    else state
  | _ => state

/-- Remove a cell only after its final holder disappears. A tombstone keeps
all other indices stable. This does not compact or reuse scalar cell IDs. -/
def releaseCell (location : Loc) (state : State) : State :=
  if (holders state).contains location then state else
    match lookup state.cells location with
    | none => state
    | some old => releaseValue old { state with cells := state.cells.set location none }

def enterLocal (value : Value) (state : State) : State :=
  { state with cells := state.cells ++ [some value], slot := state.cells.length, saved := state.slot :: state.saved }

def leaveLocal (state : State) : Option State := match state.saved with
  | [] => none
  | old :: rest => some (releaseCell state.slot { state with slot := old, saved := rest })

def captureCell (location : Loc) (state : State) : Option State := match lookup state.cells location with
  | none => none
  | some _ => some { state with captured := location :: state.captured }

def dropCapture (state : State) : Option State := match state.captured with
  | [] => none
  | location :: rest => some (releaseCell location { state with captured := rest })

/-- The new raw content is already evaluated/admitted. Ordinary copying from
weak content must use copyValue rather than transferring its weak tag. -/
def writeCell (location : Loc) (value : Value) (state : State) : Option State := match lookup state.cells location with
  | none => none
  | some old => some (releaseValue old { state with cells := state.cells.set location (some value) })

def dropExternal (state : State) : Option State := match state.external with
  | [] => none
  | old :: rest => some (releaseValue old { state with external := rest })

def emit (value : String) (state : State) : State := { state with events := state.events ++ [.output value] }

theorem lookup_set_elsewhere (cells : Cells) (location query : Loc) (value : Option Value) (different : location ≠ query) :
    lookup (cells.set location value) query = lookup cells query := by
  simp only [lookup, List.getElem?_set_ne different]

theorem occupied_location_is_within_table (cells : Cells) (location : Loc) (value : Value)
    (occupied : lookup cells location = some value) : location < cells.length := by
  cases selected : cells[location]? with
  | none => simp only [lookup, selected, Option.join_none] at occupied; cases occupied
  | some entry =>
      obtain ⟨inside, equal⟩ := List.getElem?_eq_some_iff.mp selected
      exact inside

theorem lookup_set_here (cells : Cells) (location : Loc) (value : Option Value) (inside : location < cells.length) :
    lookup (cells.set location value) location = value := by
  simp only [lookup, List.getElem?_set_self inside, Option.join_some]

theorem release_value_keeps_cell_topology (old : Value) (state : State) :
    (releaseValue old state).cells = state.cells ∧ holders (releaseValue old state) = holders state := by
  cases old with
  | undef => exact ⟨rfl, rfl⟩
  | text value => exact ⟨rfl, rfl⟩
  | weak handle => exact ⟨rfl, rfl⟩
  | strong handle => simp only [releaseValue]; split <;> exact ⟨rfl, rfl⟩

theorem release_value_preserves_coherence (old : Value) (state : State) (coherent : Coherent state) :
    Coherent (releaseValue old state) := by
  intro location
  rw [(release_value_keeps_cell_topology old state).1, (release_value_keeps_cell_topology old state).2]
  exact coherent location

theorem releasing_last_cell_holder_restores_coherence (location : Loc) (state : State)
    (pending : PendingRelease location state) : Coherent (releaseCell location state) := by
  by_cases retained : location ∈ holders state
  · simp only [releaseCell, List.contains_iff_mem.mpr retained, ↓reduceIte]
    intro current
    constructor
    · intro occupied
      rcases pending.complete current occupied with root | same
      · exact root
      · exact same ▸ retained
    · exact pending.valid current
  · have notRetained : (holders state).contains location = false := by
      cases selected : (holders state).contains location with
      | false => rfl
      | true => exact False.elim (retained (List.contains_iff_mem.mp selected))
    simp only [releaseCell, notRetained, Bool.false_eq_true, ↓reduceIte]
    cases occupied : lookup state.cells location with
    | none =>
        intro current
        constructor
        · intro existsValue
          rcases pending.complete current existsValue with root | same
          · exact root
          · subst current; obtain ⟨value, equal⟩ := existsValue; rw [occupied] at equal; cases equal
        · exact pending.valid current
    | some old =>
        apply release_value_preserves_coherence
        intro current
        by_cases same : current = location
        · subst current
          rw [lookup_set_here _ _ _ (occupied_location_is_within_table _ _ _ occupied)]
          constructor
          · rintro ⟨value, impossible⟩; cases impossible
          · intro member; exact False.elim (retained member)
        · rw [lookup_set_elsewhere _ _ _ _ (Ne.symm same)]
          constructor
          · intro existsValue
            rcases pending.complete current existsValue with root | equal
            · exact root
            · exact False.elim (same equal)
          · exact pending.valid current

theorem capture_alias_does_not_add_an_object_owner (state result : State) (location : Loc) (handle : Handle)
    (captured : captureCell location state = some result) : strongCount result handle = strongCount state handle := by
  cases occupied : lookup state.cells location with
  | none => simp only [captureCell, occupied] at captured; cases captured
  | some old => simp only [captureCell, occupied, Option.some.injEq] at captured; subst result; rfl

theorem captured_cell_survives_another_holder_release (state : State) (location : Loc)
    (retained : location ∈ holders state) : releaseCell location state = state := by
  simp only [releaseCell, List.contains_iff_mem.mpr retained, ↓reduceIte]

theorem pending_release_from_holder_change (before after : State) (location : Loc) (coherent : Coherent before)
    (sameCells : after.cells = before.cells)
    (topology : ∀ current, current ∈ holders before ↔ current ∈ holders after ∨ current = location) :
    PendingRelease location after := by
  constructor
  · intro current member
    rw [sameCells]
    exact (coherent current).mpr ((topology current).mpr (Or.inl member))
  · intro current occupied
    rw [sameCells] at occupied
    exact (topology current).mp ((coherent current).mp occupied)

theorem local_exit_preserves_cell_ownership (state result : State) (coherent : Coherent state)
    (restored : leaveLocal state = some result) : Coherent result := by
  cases saved : state.saved with
  | nil => simp only [leaveLocal, saved] at restored; cases restored
  | cons old rest =>
      simp only [leaveLocal, saved, Option.some.injEq] at restored
      subst result
      apply releasing_last_cell_holder_restores_coherence
      apply pending_release_from_holder_change state { state with slot := old, saved := rest } state.slot coherent rfl
      intro current
      simp [holders, saved, or_comm, or_left_comm]

theorem dropping_capture_preserves_cell_ownership (state result : State) (coherent : Coherent state)
    (dropped : dropCapture state = some result) : Coherent result := by
  cases captured : state.captured with
  | nil => simp only [dropCapture, captured] at dropped; cases dropped
  | cons location rest =>
      simp only [dropCapture, captured, Option.some.injEq] at dropped
      subst result
      apply releasing_last_cell_holder_restores_coherence
      apply pending_release_from_holder_change state { state with captured := rest } location coherent rfl
      intro current
      simp [holders, captured, or_comm, or_left_comm]

theorem capture_preserves_cell_ownership (state result : State) (location : Loc) (coherent : Coherent state)
    (captured : captureCell location state = some result) : Coherent result := by
  cases occupied : lookup state.cells location with
  | none => simp only [captureCell, occupied] at captured; cases captured
  | some value =>
      simp only [captureCell, occupied, Option.some.injEq] at captured
      subst result
      intro current
      have newHolders : current ∈ holders { state with captured := location :: state.captured } ↔
          current ∈ holders state ∨ current = location := by
        simp [holders, or_comm, or_left_comm]
      rw [newHolders]
      constructor
      · intro selected; exact Or.inl ((coherent current).mp selected)
      · intro member
        rcases member with original | same
        · exact (coherent current).mpr original
        · subst current; exact ⟨value, occupied⟩

theorem lookup_append_new_cell (cells : Cells) (value : Value) (location : Loc) :
    lookup (cells ++ [some value]) location = if location = cells.length then some value else lookup cells location := by
  by_cases same : location = cells.length
  · subst location
    simp only [lookup, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_singleton, ↓reduceIte,
      Option.join_some]
  · rw [ite_eq_right same]
    by_cases inside : location < cells.length
    · simp only [lookup, List.getElem?_append_left inside]
    · have beyond : cells.length ≤ location := Nat.le_of_not_gt inside
      have nonzero : location - cells.length ≠ 0 := by
        intro zero
        exact same (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp zero) beyond)
      simp only [lookup, List.getElem?_append_right beyond, List.getElem?_singleton, ite_eq_right nonzero,
        List.getElem?_eq_none beyond, Option.join_none]

theorem local_entry_preserves_cell_ownership (state : State) (value : Value) (coherent : Coherent state) :
    Coherent (enterLocal value state) := by
  intro current
  have newHolders : current ∈ holders (enterLocal value state) ↔
      current = state.cells.length ∨ current ∈ holders state := by
    simp [holders, enterLocal]
  rw [newHolders]
  change (∃ old, lookup (state.cells ++ [some value]) current = some old) ↔ _
  rw [lookup_append_new_cell]
  by_cases fresh : current = state.cells.length
  · simp only [fresh, ↓reduceIte, Option.some.injEq, exists_eq', true_or]
  · simp only [fresh, ↓reduceIte, false_or]
    exact coherent current

theorem writing_through_alias_preserves_cell_ownership (state result : State) (location : Loc) (value : Value)
    (coherent : Coherent state) (written : writeCell location value state = some result) : Coherent result := by
  cases occupied : lookup state.cells location with
  | none => simp only [writeCell, occupied] at written; cases written
  | some old =>
      simp only [writeCell, occupied, Option.some.injEq] at written
      subst result
      apply release_value_preserves_coherence
      intro current
      by_cases same : current = location
      · subst current
        rw [lookup_set_here _ _ _ (occupied_location_is_within_table _ _ _ occupied)]
        constructor
        · intro ignored; exact (coherent location).mp ⟨old, occupied⟩
        · intro ignored; exact ⟨value, rfl⟩
      · rw [lookup_set_elsewhere _ _ _ _ (Ne.symm same)]
        exact coherent current

theorem dropping_external_value_preserves_cell_ownership (state result : State) (coherent : Coherent state)
    (dropped : dropExternal state = some result) : Coherent result := by
  cases external : state.external with
  | nil => simp only [dropExternal, external] at dropped; cases dropped
  | cons old rest =>
      simp only [dropExternal, external, Option.some.injEq] at dropped
      subst result
      exact release_value_preserves_coherence old _ coherent

theorem coherent_state_has_no_orphan_cells (state : State) (coherent : Coherent state) (location : Loc)
    (noHolder : location ∉ holders state) : lookup state.cells location = none := by
  cases occupied : lookup state.cells location with
  | none => rfl
  | some value => exact False.elim (noHolder ((coherent location).mp ⟨value, occupied⟩))

theorem coherent_state_has_no_dangling_handles (state : State) (coherent : Coherent state) (location : Loc)
    (held : location ∈ holders state) : ∃ value, lookup state.cells location = some value := (coherent location).mpr held

/-- Copying the reference VALUE creates a separate owner. Capturing its scalar
cell uses captureCell instead and leaves referent ownership unchanged. -/
def copyCellValue (location : Loc) (state : State) : Option State := match lookup state.cells location with
  | none => none
  | some value => some { state with external := copyValue state.registry value :: state.external }

theorem copying_value_preserves_cell_ownership (state result : State) (location : Loc) (coherent : Coherent state)
    (copied : copyCellValue location state = some result) : Coherent result := by
  cases occupied : lookup state.cells location with
  | none => simp only [copyCellValue, occupied] at copied; cases copied
  | some value => simp only [copyCellValue, occupied, Option.some.injEq] at copied; subst result; exact coherent

theorem release_value_preserves_remaining_strong_count (old : Value) (state : State) (handle : Handle) :
    strongCount (releaseValue old state) handle = strongCount state handle := by
  cases old with
  | undef => rfl
  | text value => rfl
  | weak object => rfl
  | strong object => simp only [releaseValue]; split <;> rfl

def entryOwns (handle : Handle) : Option Value → Nat
  | none => 0
  | some value => owns handle value

theorem table_count_append (handle : Handle) (first last : Cells) :
    cellCount handle (first ++ last) = cellCount handle first + cellCount handle last := by
  induction first with
  | nil => simp only [List.nil_append, cellCount, Nat.zero_add]
  | cons entry rest ih => cases entry <;> simp only [List.cons_append, cellCount, ih, Nat.add_assoc]

theorem localization_adds_only_new_cell_content_owner (state : State) (value : Value) (handle : Handle) :
    strongCount (enterLocal value state) handle = strongCount state handle + owns handle value := by
  simp only [strongCount, enterLocal, table_count_append, cellCount]
  omega

theorem replacing_cell_changes_only_its_value_ownership (cells : Cells) (location : Loc) (old : Value)
    (replacement : Option Value) (handle : Handle) (occupied : lookup cells location = some old) :
    cellCount handle cells + entryOwns handle replacement =
      cellCount handle (cells.set location replacement) + owns handle old := by
  induction cells generalizing location with
  | nil => simp only [lookup, List.getElem?_nil, Option.join_none] at occupied; cases occupied
  | cons head rest ih =>
      cases location with
      | zero =>
          cases head with
          | none => simp only [lookup, List.getElem?_cons_zero, Option.join_some] at occupied; cases occupied
          | some value =>
              simp only [lookup, List.getElem?_cons_zero, Option.join_some, Option.some.injEq] at occupied
              subst value
              cases replacement <;> simp only [List.set_cons_zero, cellCount, entryOwns] <;> omega
      | succ location =>
          have remaining : lookup rest location = some old := occupied
          have kept := ih location remaining
          cases head <;> simp only [List.set_cons_succ, cellCount] <;> omega

theorem alias_write_releases_old_value_after_installing_replacement (state result : State) (location : Loc)
    (old value : Value) (handle : Handle) (occupied : lookup state.cells location = some old)
    (written : writeCell location value state = some result) :
    strongCount state handle + owns handle value = strongCount result handle + owns handle old := by
  simp only [writeCell, occupied, Option.some.injEq] at written
  subst result
  rw [release_value_preserves_remaining_strong_count]
  have kept := replacing_cell_changes_only_its_value_ownership state.cells location old (some value) handle occupied
  simp only [strongCount, entryOwns] at kept ⊢
  omega

theorem output_preserves_cell_ownership (state : State) (value : String) (coherent : Coherent state) :
    Coherent (emit value state) := coherent

inductive Action where
  | enter (value : Value)
  | leave
  | capture (location : Loc)
  | dropCapture
  | copyValue (location : Loc)
  | dropExternal
  | write (location : Loc) (value : Value)
  | output (value : String)

def execute : Action → State → Option State
  | .enter value, state => some (enterLocal value state)
  | .leave, state => leaveLocal state
  | .capture location, state => captureCell location state
  | .dropCapture, state => dropCapture state
  | .copyValue location, state => copyCellValue location state
  | .dropExternal, state => dropExternal state
  | .write location value, state => writeCell location value state
  | .output value, state => some (emit value state)

def run : List Action → State → Option State
  | [], state => some state
  | action :: rest, state => (execute action state).bind (run rest)

theorem actual_operation_preserves_cell_ownership (action : Action) (state result : State)
    (coherent : Coherent state) (executed : execute action state = some result) : Coherent result := by
  cases action with
  | enter value => cases executed; exact local_entry_preserves_cell_ownership state value coherent
  | leave => exact local_exit_preserves_cell_ownership state result coherent executed
  | capture location => exact capture_preserves_cell_ownership state result location coherent executed
  | dropCapture => exact dropping_capture_preserves_cell_ownership state result coherent executed
  | copyValue location => exact copying_value_preserves_cell_ownership state result location coherent executed
  | dropExternal => exact dropping_external_value_preserves_cell_ownership state result coherent executed
  | write location value => exact writing_through_alias_preserves_cell_ownership state result location value coherent executed
  | output value => cases executed; exact output_preserves_cell_ownership state value coherent

theorem finite_execution_preserves_cell_ownership (actions : List Action) (state result : State)
    (coherent : Coherent state) (executed : run actions state = some result) : Coherent result := by
  induction actions generalizing state with
  | nil => cases executed; exact coherent
  | cons action rest ih =>
      cases stepped : execute action state with
      | none => simp only [run, stepped, Option.bind_none] at executed; cases executed
      | some next =>
          simp only [run, stepped, Option.bind_some] at executed
          exact ih next (actual_operation_preserves_cell_ownership action state next coherent stepped) executed

def readCaptured (index : Nat) (state : State) : Option Observed :=
  state.captured[index]?.map (observeCell state)

def writeCaptured (index : Nat) (value : Value) (state : State) : Option State :=
  state.captured[index]?.bind fun location => writeCell location value state

def captureCurrent (state : State) : Option State := captureCell state.slot state

def duplicateCapture (index : Nat) (state : State) : Option State :=
  state.captured[index]?.bind fun location => captureCell location state

theorem writing_captured_alias_preserves_cell_ownership (state result : State) (index : Nat) (value : Value)
    (coherent : Coherent state) (written : writeCaptured index value state = some result) : Coherent result := by
  cases selected : state.captured[index]? with
  | none => simp only [writeCaptured, selected, Option.bind_none] at written; cases written
  | some location =>
      simp only [writeCaptured, selected, Option.bind_some] at written
      exact writing_through_alias_preserves_cell_ownership state result location value coherent written

theorem duplicating_capture_preserves_cell_ownership (state result : State) (index : Nat)
    (coherent : Coherent state) (copied : duplicateCapture index state = some result) : Coherent result := by
  cases selected : state.captured[index]? with
  | none => simp only [duplicateCapture, selected, Option.bind_none] at copied; cases copied
  | some location =>
      simp only [duplicateCapture, selected, Option.bind_some] at copied
      exact capture_preserves_cell_ownership state result location coherent copied

theorem duplicate_capture_does_not_add_a_value_owner (state result : State) (index : Nat) (handle : Handle)
    (copied : duplicateCapture index state = some result) : strongCount result handle = strongCount state handle := by
  cases selected : state.captured[index]? with
  | none => simp only [duplicateCapture, selected, Option.bind_none] at copied; cases copied
  | some location =>
      simp only [duplicateCapture, selected, Option.bind_some] at copied
      exact capture_alias_does_not_add_an_object_owner state result location handle copied

theorem releasing_a_cell_preserves_every_other_cell (state : State) (location other : Loc) (different : location ≠ other) :
    lookup (releaseCell location state).cells other = lookup state.cells other := by
  unfold releaseCell
  split
  · rfl
  · cases occupied : lookup state.cells location with
    | none => rfl
    | some old =>
        rw [(release_value_keeps_cell_topology old _).1]
        exact lookup_set_elsewhere _ _ _ _ different

theorem releasing_a_cell_keeps_current_binding (state : State) (location : Loc) :
    (releaseCell location state).slot = state.slot := by
  unfold releaseCell
  split
  · rfl
  · cases occupied : lookup state.cells location with
    | none => rfl
    | some old =>
        cases old with
        | undef => rfl
        | text value => rfl
        | weak handle => rfl
        | strong handle => simp only [releaseValue]; split <;> rfl

theorem local_exit_restores_current_saved_cell_not_a_snapshot (state result : State) (saved : Loc) (rest : List Loc)
    (pending : state.saved = saved :: rest) (different : state.slot ≠ saved)
    (restored : leaveLocal state = some result) :
    result.slot = saved ∧ lookup result.cells saved = lookup state.cells saved := by
  simp only [leaveLocal, pending, Option.some.injEq] at restored
  subst result
  exact ⟨releasing_a_cell_keeps_current_binding _ _, releasing_a_cell_preserves_every_other_cell _ _ _ different⟩

theorem local_exit_keeps_an_escaped_temporary (state result : State) (saved : Loc) (rest : List Loc)
    (pending : state.saved = saved :: rest) (captured : state.slot ∈ state.captured)
    (restored : leaveLocal state = some result) :
    result.cells = state.cells ∧ result.events = state.events := by
  simp only [leaveLocal, pending, Option.some.injEq] at restored
  subst result
  have retained : state.slot ∈ holders { state with slot := saved, saved := rest } := by
    simp [holders, captured]
  rw [captured_cell_survives_another_holder_release _ _ retained]
  exact ⟨rfl, rfl⟩

/-- Peer summaries influence lifetime decisions but are never local registers. -/
def AmbientSame (before after : State) : Prop :=
  after.ambient = before.ambient ∧ after.ambientValues = before.ambientValues

theorem releasing_value_keeps_peer_summaries (old : Value) (state : State) : AmbientSame state (releaseValue old state) := by
  cases old with
  | undef => exact ⟨rfl, rfl⟩
  | text value => exact ⟨rfl, rfl⟩
  | weak handle => exact ⟨rfl, rfl⟩
  | strong handle => simp only [releaseValue]; split <;> exact ⟨rfl, rfl⟩

theorem releasing_cell_keeps_peer_summaries (location : Loc) (state : State) : AmbientSame state (releaseCell location state) := by
  unfold releaseCell
  split
  · exact ⟨rfl, rfl⟩
  · cases selected : lookup state.cells location with
    | none => exact ⟨rfl, rfl⟩
    | some old => exact releasing_value_keeps_peer_summaries old _

theorem actual_operation_keeps_peer_summaries (action : Action) (state result : State)
    (executed : execute action state = some result) : AmbientSame state result := by
  cases action with
  | enter value => cases executed; exact ⟨rfl, rfl⟩
  | output value => cases executed; exact ⟨rfl, rfl⟩
  | leave =>
      cases saved : state.saved with
      | nil => simp only [execute, leaveLocal, saved] at executed; cases executed
      | cons old rest =>
          simp only [execute, leaveLocal, saved, Option.some.injEq] at executed
          subst result
          exact releasing_cell_keeps_peer_summaries _ _
  | dropCapture =>
      cases captured : state.captured with
      | nil => simp only [execute, dropCapture, captured] at executed; cases executed
      | cons location rest =>
          simp only [execute, dropCapture, captured, Option.some.injEq] at executed
          subst result
          exact releasing_cell_keeps_peer_summaries _ _
  | dropExternal =>
      cases external : state.external with
      | nil => simp only [execute, dropExternal, external] at executed; cases executed
      | cons old rest =>
          simp only [execute, dropExternal, external, Option.some.injEq] at executed
          subst result
          exact releasing_value_keeps_peer_summaries _ _
  | capture location =>
      cases selected : lookup state.cells location with
      | none => simp only [execute, captureCell, selected] at executed; cases executed
      | some old => simp only [execute, captureCell, selected, Option.some.injEq] at executed; subst result; exact ⟨rfl, rfl⟩
  | copyValue location =>
      cases selected : lookup state.cells location with
      | none => simp only [execute, copyCellValue, selected] at executed; cases executed
      | some old => simp only [execute, copyCellValue, selected, Option.some.injEq] at executed; subst result; exact ⟨rfl, rfl⟩
  | write location value =>
      cases selected : lookup state.cells location with
      | none => simp only [execute, writeCell, selected] at executed; cases executed
      | some old =>
          simp only [execute, writeCell, selected, Option.some.injEq] at executed
          subst result
          exact releasing_value_keeps_peer_summaries old _

theorem releasing_value_preserves_liveness_of_remaining_owners (old : Value) (state : State) (handle : Handle)
    (remaining : 0 < strongCount (releaseValue old state) handle) :
    (releaseValue old state).registry handle = state.registry handle := by
  have positive : 0 < strongCount state handle := by
    simpa only [release_value_preserves_remaining_strong_count] using remaining
  cases old with
  | undef => rfl
  | text value => rfl
  | weak target => rfl
  | strong target =>
      by_cases zero : strongCount state target = 0
      · have different : handle ≠ target := by
          intro same
          subst handle
          rw [zero] at positive
          exact Nat.lt_irrefl 0 positive
        simp only [releaseValue, zero, ↓reduceIte, retire, ite_eq_right different]
      · simp only [releaseValue, ite_eq_right zero]

theorem releasing_cell_preserves_liveness_of_remaining_owners (location : Loc) (state : State) (handle : Handle)
    (remaining : 0 < strongCount (releaseCell location state) handle) :
    (releaseCell location state).registry handle = state.registry handle := by
  by_cases held : (holders state).contains location = true
  · simp only [releaseCell, ite_eq_left held]
  · simp only [releaseCell, ite_eq_right held] at remaining ⊢
    cases occupied : lookup state.cells location with
    | none => rfl
    | some old =>
        simp only [occupied] at remaining
        exact releasing_value_preserves_liveness_of_remaining_owners old _ handle remaining

theorem actual_operation_preserves_liveness_of_remaining_owners (action : Action) (state result : State)
    (handle : Handle) (executed : execute action state = some result) (remaining : 0 < strongCount result handle) :
    result.registry handle = state.registry handle := by
  cases action with
  | enter value => cases executed; rfl
  | output value => cases executed; rfl
  | leave =>
      cases saved : state.saved with
      | nil => simp only [execute, leaveLocal, saved] at executed; cases executed
      | cons old rest =>
          simp only [execute, leaveLocal, saved, Option.some.injEq] at executed
          subst result
          exact releasing_cell_preserves_liveness_of_remaining_owners _ _ handle remaining
  | dropCapture =>
      cases captured : state.captured with
      | nil => simp only [execute, dropCapture, captured] at executed; cases executed
      | cons location rest =>
          simp only [execute, dropCapture, captured, Option.some.injEq] at executed
          subst result
          exact releasing_cell_preserves_liveness_of_remaining_owners _ _ handle remaining
  | dropExternal =>
      cases external : state.external with
      | nil => simp only [execute, dropExternal, external] at executed; cases executed
      | cons old rest =>
          simp only [execute, dropExternal, external, Option.some.injEq] at executed
          subst result
          exact releasing_value_preserves_liveness_of_remaining_owners _ _ handle remaining
  | capture location =>
      cases selected : lookup state.cells location with
      | none => simp only [execute, captureCell, selected] at executed; cases executed
      | some old => simp only [execute, captureCell, selected, Option.some.injEq] at executed; subst result; rfl
  | copyValue location =>
      cases selected : lookup state.cells location with
      | none => simp only [execute, copyCellValue, selected] at executed; cases executed
      | some old => simp only [execute, copyCellValue, selected, Option.some.injEq] at executed; subst result; rfl
  | write location value =>
      cases selected : lookup state.cells location with
      | none => simp only [execute, writeCell, selected] at executed; cases executed
      | some old =>
          simp only [execute, writeCell, selected, Option.some.injEq] at executed
          subst result
          exact releasing_value_preserves_liveness_of_remaining_owners old _ handle remaining

end PerlLocal.CellOwners
