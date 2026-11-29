import PerlLocal.ElementOwners
import PerlLocal.CounterReleaseExamples

namespace PerlLocal.ElementOwnerExamples
local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal
open ElementOwners
open CellPoolExamples (a b object)
set_option maxRecDepth 16384

def layout := CounterReleaseExamples.layout

def config : Config where
  keys := {
    key := fun place => match place with | .first => [false] | .second => [true]
    injective := by intro left right same; cases left <;> cases right <;> cases same <;> rfl }
  base := fun place => match place with | .first => 2 | .second => 3

def temporary : WeakSlots.Handle := { index := 1, generation := 1 }

def pool : CellPool.Pool 2 where
  cells := [some (.text "base-a"), some (.text "base-b"), some (.strong object), some (.text "other"), some (.weak object)]
  tasks := fun task => if task = a then { slot := 0, saved := [2, 3] } else { slot := 1, saved := [2, 3], captured := [4] }
  registry := fun handle => if handle = object ∨ handle = temporary then true else false
  selected := a

def initial : State 2 where
  owned := CounterRelease.bootstrap layout pool
  scopes := fun _ => { current := { first := 2, second := 3 } }

def perform (task : Fin 2) (action : Action) (state : State 2) : Option (State 2) :=
  ElementOwners.step layout config task action (ElementOwners.select task state)

/-- All element access paths below ElementOwners.resolve the actual radix entry, not the
parallel ledger heads or a numeric cell ID predicted by an allocation trace. -/
def captureFrom (source target : Fin 2) (place : Place) (state : State 2) : Option (State 2) := do
  let cell ← ElementOwners.resolve config (state.scopes source) place
  perform target (.scalar (.capture cell)) state

def writeAt (task : Fin 2) (place : Place) (value : WeakSlots.Value) (state : State 2) : Option (State 2) := do
  let cell ← ElementOwners.resolve config (state.scopes task) place
  perform task (.scalar (.write cell value)) state

def writeAlias (task : Fin 2) (index : Nat) (value : WeakSlots.Value) (state : State 2) : Option (State 2) := do
  let cell ← (state.owned.pool.tasks task).captured[index]?
  perform task (.scalar (.write cell value)) state

def readAt (task : Fin 2) (place : Place) (state : State 2) : Option WeakSlots.Observed := do
  let cell ← ElementOwners.resolve config (state.scopes task) place
  let value ← CellOwners.lookup state.owned.pool.cells cell
  return WeakSlots.observe state.owned.pool.registry value

def readAlias (task : Fin 2) (index : Nat) (state : State 2) : Option WeakSlots.Observed := do
  let cell ← (state.owned.pool.tasks task).captured[index]?
  let value ← CellOwners.lookup state.owned.pool.cells cell
  return WeakSlots.observe state.owned.pool.registry value

theorem shared_initial_views_count_the_cell_content_only_once :
    OwnershipCounters.get layout.holders initial.owned.holders 2 = 2 ∧
    OwnershipCounters.get layout.objects initial.owned.objects object = 1 := by decide

def oldAliasDuringLocal : Option (State 2) := do
  let state ← captureFrom a a .first initial
  let state ← perform a (.localize .first (.text "local")) state
  writeAlias a 0 (.text "edited-old") state

theorem prelocal_scalar_alias_edits_old_cell_without_retargeting :
    oldAliasDuringLocal.bind (readAt a .first) = some (.text "local") ∧
    oldAliasDuringLocal.bind (readAt b .first) = some (.text "edited-old") ∧
    (oldAliasDuringLocal.bind (perform a .leave)).bind (readAt a .first) = some (.text "edited-old") := by decide

def assignedTemporary : Option (State 2) := do
  let state ← perform a (.localize .first (.strong temporary)) initial
  let state ← captureFrom a b .first state
  writeAt a .first (.text "in-place") state

theorem ordinary_element_assignment_preserves_the_captured_cell :
    assignedTemporary.bind (readAt a .first) = some (.text "in-place") ∧
    assignedTemporary.bind (readAlias b 0) = some (.text "in-place") ∧
    assignedTemporary.map (fun state => state.owned.pool.events) = some [.destroy temporary (.text "base-a")] ∧
    (assignedTemporary.bind (perform a .leave)).bind (readAlias b 0) = some (.text "in-place") := by decide

def peerTemporary : Option (State 2) := do
  let state ← perform a (.localize .first (.strong temporary)) initial
  let state ← writeAlias b 0 (.weak temporary) state
  let state ← captureFrom a b .first state
  let state ← perform a (.rebind .second (.text "unrelated-edit")) state
  let state ← perform b (.localize .first (.text "peer-local")) state
  perform a .leave state

theorem out_of_order_exit_keeps_peer_view_and_unrelated_edit :
    peerTemporary.bind (readAt a .first) = some (.object object false) ∧
    peerTemporary.bind (readAt a .second) = some (.text "unrelated-edit") ∧
    peerTemporary.bind (readAt b .first) = some (.text "peer-local") ∧
    peerTemporary.bind (readAlias b 1) = some (.object temporary true) ∧
    peerTemporary.map (fun state => state.owned.pool.events) = some [] ∧
    peerTemporary.map (fun state => OwnershipCounters.get layout.objects state.owned.objects temporary) = some 1 := by decide

theorem escaped_temporary_final_release_destroys_once_and_expires_weak :
    (peerTemporary.bind (perform b (.scalar .dropCapture))).map (fun state => state.owned.pool.events) =
      some [.destroy temporary (.text "base-b")] ∧
    (peerTemporary.bind (perform b (.scalar .dropCapture))).bind (readAlias b 0) = some .undef ∧
    (peerTemporary.bind (perform b (.scalar .dropCapture))).bind (readAt b .first) = some (.text "peer-local") := by decide

def onlySavedInherited : Option (State 2) := do
  let state ← perform a (.localize .first (.text "local")) initial
  perform b (.rebind .first (.text "permanent-b")) state

theorem saved_inherited_entry_is_a_real_owner :
    onlySavedInherited.map (fun state => OwnershipCounters.get layout.holders state.owned.holders 2) = some 1 ∧
    onlySavedInherited.map (fun state => state.owned.pool.events) = some [] ∧
    (onlySavedInherited.bind (perform a .leave)).bind (readAt a .first) = some (.object object false) := by decide

def allPermanent : Option (State 2) := do
  let state ← perform a (.rebind .first (.text "permanent-a")) initial
  perform b (.rebind .first (.text "permanent-b")) state

theorem immutable_base_metadata_does_not_pin_an_unreachable_cell :
    config.base .first = 2 ∧
    allPermanent.map (fun state => CellOwners.lookup state.owned.pool.cells 2) = some none ∧
    allPermanent.map (fun state => OwnershipCounters.get layout.holders state.owned.holders 2) = some 0 ∧
    allPermanent.map (fun state => OwnershipCounters.get layout.objects state.owned.objects object) = some 0 ∧
    allPermanent.map (fun state => state.owned.pool.events) = some [.destroy object (.text "base-b")] := by decide

def escapedBase : Option (State 2) := do
  let state ← captureFrom a a .first initial
  let state ← perform a (.rebind .first (.text "permanent-a")) state
  perform b (.rebind .first (.text "permanent-b")) state

theorem old_alias_retains_hidden_base_until_its_final_release :
    escapedBase.map (fun state => state.owned.pool.events) = some [] ∧
    escapedBase.map (fun state => OwnershipCounters.get layout.holders state.owned.holders 2) = some 1 ∧
    (escapedBase.bind (perform a (.scalar .dropCapture))).map (fun state => state.owned.pool.events) =
      some [.destroy object (.text "base-a")] := by decide

theorem initial_view_and_ledger_are_aligned : Aligned config initial := by
  intro task
  by_cases same : task = a <;>
    simp only [initial, CounterRelease.bootstrap, pool, same, ↓reduceIte, roots, Current.get, List.map_nil,
      ElementOwners.resolve, config, Views.get, decode, List.not_mem_nil]
  all_goals exact ⟨True.intro, fun _ => rfl, fun _ impossible => False.elim impossible⟩

theorem initial_cells_are_coherent : CellPool.Coherent pool := by
  intro location
  cases location with
  | zero => exact ⟨fun _ => ⟨a, by decide⟩, fun _ => ⟨.text "base-a", rfl⟩⟩
  | succ location => cases location with
    | zero => exact ⟨fun _ => ⟨b, by decide⟩, fun _ => ⟨.text "base-b", rfl⟩⟩
    | succ location => cases location with
      | zero => exact ⟨fun _ => ⟨a, by decide⟩, fun _ => ⟨.strong object, rfl⟩⟩
      | succ location => cases location with
        | zero => exact ⟨fun _ => ⟨a, by decide⟩, fun _ => ⟨.text "other", rfl⟩⟩
        | succ location => cases location with
          | zero => exact ⟨fun _ => ⟨b, by decide⟩, fun _ => ⟨.weak object, rfl⟩⟩
          | succ location =>
              constructor
              · rintro ⟨value, found⟩; cases found
              · rintro ⟨task, held⟩
                by_cases same : task = a
                · simp only [pool, same, ↓reduceIte, CellPool.Task.holders,
                    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at held
                  rcases held with zero | two | three
                  · cases zero
                  · have impossible := Nat.succ.inj (Nat.succ.inj two); cases impossible
                  · have impossible := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj three)); cases impossible
                · simp only [pool, same, ↓reduceIte, CellPool.Task.holders, List.cons_append,
                    List.mem_cons, List.nil_append, List.not_mem_nil, or_false] at held
                  rcases held with one | two | three | four
                  · have impossible := Nat.succ.inj one; cases impossible
                  · have impossible := Nat.succ.inj (Nat.succ.inj two); cases impossible
                  · have impossible := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj three)); cases impossible
                  · have impossible := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj four))); cases impossible

theorem initial_is_valid : Valid layout config initial :=
  ⟨CounterRelease.bootstrap_counts_all_owners_once layout pool, initial_view_and_ledger_are_aligned, initial_cells_are_coherent⟩

theorem finite_element_schedules_from_initial_keep_all_invariants
    (actions : List (Fin 2 × Action)) (result : State 2) (executed : ElementOwners.run layout config actions initial = some result) :
    Valid layout config result :=
  arbitrary_element_schedules_keep_view_alignment_and_exact_ownership layout config actions initial result initial_is_valid executed

end PerlLocal.ElementOwnerExamples
