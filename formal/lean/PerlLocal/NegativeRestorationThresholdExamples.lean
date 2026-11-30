import PerlLocal.RetainedScalarWriteExamples

/-! Probe162: existing-selector threshold controls. Normal/throwing labels
elaborate the same restoration tail, not an exception interpreter. -/
namespace PerlLocal.NegativeRestorationThresholdExamples
open NegativeLocalRetention NegativeLocalRetentionLaws
open StructuralArrayLifetimeExamples (config)
open NegativeLocalRetentionExamples (run current bodyPublication leavePublication objectAlive)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

inductive Distance where | one | two | three

def Distance.value : Distance → Nat | .one => 1 | .two => 2 | .three => 3
def Distance.position : Distance → StructuralArrayLengthStagingExamples.Position
  | .one => .last | .two => .middle | .three => .first

inductive Length where | zero | one | two | three | four

def Length.value : Length → Nat
  | .zero => 0 | .one => 1 | .two => 2 | .three => 3 | .four => 4


inductive Name where
  | d1n0e0
  | d1n1e0
  | d1n2e0
  | d1n3e0
  | d1n4e0
  | d2n0e0
  | d2n1e0
  | d2n2e0
  | d2n3e0
  | d2n4e0
  | d3n0e0
  | d3n1e0
  | d3n2e0
  | d3n3e0
  | d3n4e0
  | d1n0e1
  | d1n1e1
  | d1n2e1
  | d1n3e1
  | d1n4e1
  | d2n0e1
  | d2n1e1
  | d2n2e1
  | d2n3e1
  | d2n4e1
  | d3n0e1
  | d3n1e1
  | d3n2e1
  | d3n3e1
  | d3n4e1

def Name.text : Name → String
  | .d1n0e0 => "d1/n0/e0"
  | .d1n1e0 => "d1/n1/e0"
  | .d1n2e0 => "d1/n2/e0"
  | .d1n3e0 => "d1/n3/e0"
  | .d1n4e0 => "d1/n4/e0"
  | .d2n0e0 => "d2/n0/e0"
  | .d2n1e0 => "d2/n1/e0"
  | .d2n2e0 => "d2/n2/e0"
  | .d2n3e0 => "d2/n3/e0"
  | .d2n4e0 => "d2/n4/e0"
  | .d3n0e0 => "d3/n0/e0"
  | .d3n1e0 => "d3/n1/e0"
  | .d3n2e0 => "d3/n2/e0"
  | .d3n3e0 => "d3/n3/e0"
  | .d3n4e0 => "d3/n4/e0"
  | .d1n0e1 => "d1/n0/e1"
  | .d1n1e1 => "d1/n1/e1"
  | .d1n2e1 => "d1/n2/e1"
  | .d1n3e1 => "d1/n3/e1"
  | .d1n4e1 => "d1/n4/e1"
  | .d2n0e1 => "d2/n0/e1"
  | .d2n1e1 => "d2/n1/e1"
  | .d2n2e1 => "d2/n2/e1"
  | .d2n3e1 => "d2/n3/e1"
  | .d2n4e1 => "d2/n4/e1"
  | .d3n0e1 => "d3/n0/e1"
  | .d3n1e1 => "d3/n1/e1"
  | .d3n2e1 => "d3/n2/e1"
  | .d3n3e1 => "d3/n3/e1"
  | .d3n4e1 => "d3/n4/e1"

instance : ToString Name where toString := Name.text

def Name.ofParts (distance : Distance) (length : Length) (exceptional : Bool) : Name :=
  match distance,length,exceptional with
  | .one,.zero,false => .d1n0e0
  | .one,.one,false => .d1n1e0
  | .one,.two,false => .d1n2e0
  | .one,.three,false => .d1n3e0
  | .one,.four,false => .d1n4e0
  | .two,.zero,false => .d2n0e0
  | .two,.one,false => .d2n1e0
  | .two,.two,false => .d2n2e0
  | .two,.three,false => .d2n3e0
  | .two,.four,false => .d2n4e0
  | .three,.zero,false => .d3n0e0
  | .three,.one,false => .d3n1e0
  | .three,.two,false => .d3n2e0
  | .three,.three,false => .d3n3e0
  | .three,.four,false => .d3n4e0
  | .one,.zero,true => .d1n0e1
  | .one,.one,true => .d1n1e1
  | .one,.two,true => .d1n2e1
  | .one,.three,true => .d1n3e1
  | .one,.four,true => .d1n4e1
  | .two,.zero,true => .d2n0e1
  | .two,.one,true => .d2n1e1
  | .two,.two,true => .d2n2e1
  | .two,.three,true => .d2n3e1
  | .two,.four,true => .d2n4e1
  | .three,.zero,true => .d3n0e1
  | .three,.one,true => .d3n1e1
  | .three,.two,true => .d3n2e1
  | .three,.three,true => .d3n3e1
  | .three,.four,true => .d3n4e1

def initialRaw (distance : Distance) (name : Name) : StructuralArrayLifetime.State :=
  let before := StructuralArrayIndependentLengthExamples.initial distance.position
  { before with runtime := { before.runtime with memory := { before.runtime.memory with
    cells := before.runtime.memory.cells.set 2 (some (.text name.text)) } } }
def initial (distance : Distance) (name : Name) := fromStructural (initialRaw distance name)
@[irreducible] def watched (distance : Distance) (name : Name) :=
  (NegativeLocalRetention.observeScalar (3-distance.value) (initial distance name)).getD (initial distance name)
@[irreducible] def entered (distance : Distance) (name : Name) :=
  run (.localize (.fromEnd distance.value) "temporary") (watched distance name)
@[irreducible] def cleared (distance : Distance) (name : Name) := run .clear (entered distance name)
@[irreducible] def filled (distance : Distance) (name : Name) (length : Nat) : State :=
  Nat.rec (cleared distance name) (fun n before => run (.push s!"v{n+1}") before) length
@[irreducible] def restored (distance : Distance) (name : Name) (length : Nat) :=
  run .leave (filled distance name length)
@[irreducible] def finalClear (distance : Distance) (name : Name) (length : Nat) :=
  run .clear (restored distance name length)
@[irreducible] def outside (distance : Distance) (name : Name) (length : Nat) :=
  (forgetEmptyOuter (finalClear distance name length)).getD (finalClear distance name length)

theorem initial_labelled_heaps_derive_full_validity (distance : Distance) (name : Name) :
    Valid config (initial distance name) := by
  have base := StructuralArrayIndependentLengthExamples.initial_filler_heaps_are_admitted_ready distance.position
  have ready := TaskStructuralPublication.plain_scalar_text_assignment_preserves_focused_readiness config
    (StructuralArrayIndependentLengthExamples.initial distance.position) 2 (.text "c") name.text base
      (by cases distance <;> rfl) (by cases distance <;> rfl)
  exact an_admitted_structural_source_initializes_the_carrier_boundary config (initialRaw distance name) ready

theorem actual_existing_negative_entry_and_clear_derive_validity (distance : Distance) (name : Name) :
    Valid config (entered distance name) ∧ Valid config (cleared distance name) := by
  have watchedValid := selecting_an_actual_scalar_weak_observer_preserves_full_validity config (3-distance.value)
    (initial distance name) (watched distance name) (initial_labelled_heaps_derive_full_validity distance name)
      (by cases distance <;> (try simp only [entered,watched]) <;> rfl)
  have entryRaw := NegativeLocalRetentionExamples.admitted_body_step_derives_validity
    (.localize (.fromEnd distance.value) "temporary") (watched distance name) watchedValid
      (by cases distance <;> (try simp only [entered,watched]) <;> rfl) (by intro impossible; cases impossible)
      (by cases distance <;> (try simp only [entered,watched]) <;> rfl) (by cases distance <;> (try simp only [entered,watched]) <;> change 5 ≤ 6 <;> decide)
  have entryValid : Valid config (entered distance name) := by unfold entered; exact entryRaw
  have clearRaw := NegativeLocalRetentionExamples.admitted_body_step_derives_validity
    .clear (entered distance name) entryValid (by cases distance <;> (try simp only [entered,watched]) <;> rfl)
      (by intro impossible; cases impossible) (by cases distance <;> (try simp only [entered,watched]) <;> rfl)
      (by cases distance <;> (try simp only [entered,watched]) <;> change 6 ≤ 6 <;> decide)
  have clearValid : Valid config (cleared distance name) := by unfold cleared; exact clearRaw
  exact ⟨entryValid,clearValid⟩

theorem all_bounded_fill_publications_are_supported (distance : Distance) (name : Name) (length : Nat)
    (bounded : length < 4) :
    (filled distance name length).outer = some (current (filled distance name length)).context ∧
    StructuralArrayGuestPublication.executeGuest config (.push s!"v{length+1}") (current (filled distance name length)) =
      some (bodyPublication (.push s!"v{length+1}") (filled distance name length)) ∧
    (filled distance name length).runtime.memory.cells.length ≤
      (bodyPublication (.push s!"v{length+1}") (filled distance name length)).runtime.memory.cells.length := by
  have cases : length = 0 ∨ length = 1 ∨ length = 2 ∨ length = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  all_goals (cases distance <;> cases name <;> (try simp only [filled,cleared,entered,watched]) <;> exact ⟨rfl,rfl,by decide⟩)

theorem all_bounded_body_fills_derive_validity (distance : Distance) (name : Name) (length : Nat)
    (bounded : length ≤ 4) : Valid config (filled distance name length) := by
  induction length with
  | zero => unfold filled; exact (actual_existing_negative_entry_and_clear_derive_validity distance name).2
  | succ n previous =>
    have admitted := all_bounded_fill_publications_are_supported distance name n (by omega)
    simpa only [filled] using NegativeLocalRetentionExamples.admitted_body_step_derives_validity (.push s!"v{n+1}")
      (filled distance name n) (previous (by omega)) admitted.1 (by intro impossible; cases impossible)
        admitted.2.1 admitted.2.2

theorem bounded_actual_leave_publications_are_supported (distance : Distance) (name : Name) (length : Nat)
    (bounded : length ≤ 4) : NegativeLocalRetention.leave config .observed544 (filled distance name length) =
      some (leavePublication (filled distance name length)) := by
  have cases : length = 0 ∨ length = 1 ∨ length = 2 ∨ length = 3 ∨ length = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  all_goals (cases distance <;> cases name <;> (try simp only [filled,cleared,entered,watched]) <;> rfl)

theorem all_threshold_restorations_derive_full_validity (distance : Distance) (name : Name) (length : Nat)
    (bounded : length ≤ 4) : Valid config (restored distance name length) := by
  unfold restored
  exact NegativeLocalRetentionExamples.admitted_leave_step_derives_validity _
    (all_bounded_body_fills_derive_validity distance name length bounded)
    (bounded_actual_leave_publications_are_supported distance name length bounded)


theorem actual_restoration_keeps_shape_fillers_and_selected_scalar_identity
    (distance : Distance) (name : Name) (length : Nat) (bounded : length ≤ 4) :
    (current (restored distance name length)).context.cells =
      (if length < distance.value then (current (filled distance name length)).context.cells
       else (current (filled distance name length)).context.cells.set (length-distance.value) (some 1)) ∧
    (restored distance name length).retained = (if length < distance.value then [1] else []) ∧
    (current (restored distance name length)).context.pending = [] ∧
    CellOwners.lookup (restored distance name length).runtime.memory.cells 1 = some (.strong config.child.target) ∧
    (restored distance name length).runtime.memory.events = [] := by
  have cases : length = 0 ∨ length = 1 ∨ length = 2 ∨ length = 3 ∨ length = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  all_goals (cases distance <;> cases name <;> (try simp only [restored,filled,cleared,entered,watched]) <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩)

theorem actual_later_clear_publications_are_supported (distance : Distance) (name : Name) (length : Nat)
    (bounded : length ≤ 4) :
    (restored distance name length).outer = some (current (restored distance name length)).context ∧
    StructuralArrayGuestPublication.executeGuest config .clear (current (restored distance name length)) =
      some (bodyPublication .clear (restored distance name length)) ∧
    (restored distance name length).runtime.memory.cells.length ≤
      (bodyPublication .clear (restored distance name length)).runtime.memory.cells.length := by
  have cases : length = 0 ∨ length = 1 ∨ length = 2 ∨ length = 3 ∨ length = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  all_goals (cases distance <;> cases name <;> (try simp only [restored,filled,cleared,entered,watched]) <;> exact ⟨rfl,rfl,by decide⟩)

theorem all_later_clears_derive_full_validity (distance : Distance) (name : Name) (length : Nat)
    (bounded : length ≤ 4) : Valid config (finalClear distance name length) := by
  have admitted := actual_later_clear_publications_are_supported distance name length bounded
  unfold finalClear
  exact NegativeLocalRetentionExamples.admitted_body_step_derives_validity .clear _
    (all_threshold_restorations_derive_full_validity distance name length bounded) admitted.1
      (by intro impossible; cases impossible) admitted.2.1 admitted.2.2

theorem actual_empty_context_forgetting_is_supported (distance : Distance) (name : Name) (length : Nat)
    (bounded : length ≤ 4) : forgetEmptyOuter (finalClear distance name length) = some (outside distance name length) := by
  unfold outside
  have cases : length = 0 ∨ length = 1 ∨ length = 2 ∨ length = 3 ∨ length = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  all_goals (cases distance <;> cases name <;> (try simp only [finalClear,restored,filled,cleared,entered,watched]) <;> rfl)

theorem all_lexical_access_exits_derive_full_validity (distance : Distance) (name : Name) (length : Nat)
    (bounded : length ≤ 4) : Valid config (outside distance name length) :=
  (forgetting_an_empty_outer_access_context_preserves_the_owning_carrier config _ _
    (all_later_clears_derive_full_validity distance name length bounded)
      (actual_empty_context_forgetting_is_supported distance name length bounded)).1

theorem actual_clear_retires_only_resolved_saved_referents (distance : Distance) (name : Name) (length : Nat)
    (bounded : length ≤ 4) :
    (outside distance name length).outer = none ∧
    objectAlive (outside distance name length) = decide (length < distance.value) ∧
    scalarAlive (outside distance name length) = decide (length < distance.value) ∧
    (outside distance name length).runtime.memory.events =
      (if length < distance.value then [] else [.destroy config.child.target (.text name.text)]) := by
  have cases : length = 0 ∨ length = 1 ∨ length = 2 ∨ length = 3 ∨ length = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  all_goals (cases distance <;> cases name <;> (try simp only [outside,finalClear,restored,filled,cleared,entered,watched]) <;> exact ⟨rfl,rfl,rfl,rfl⟩)

def shape (state : State) : String :=
  match state.outer with
  | none => "missing"
  | some context => String.intercalate "," (context.cells.map fun slot => match slot with
    | none => "hole"
    | some cell => match CellOwners.lookup state.runtime.memory.cells cell with
      | some (.text text) => text | some (.strong _) => "object" | _ => "undef")

def renderCase (distance : Distance) (length : Length) (exceptional : Bool) : String :=
  let name := Name.ofParts distance length exceptional
  let before := restored distance name length.value
  let after := finalClear distance name length.value
  let out := outside distance name length.value
  let events := after.runtime.memory.events.drop before.runtime.memory.events.length
  let destroyed := String.join (events.map fun event => match event with
    | .destroy _ (.text text) => s!"D({text})/clear " | _ => "unexpected-event ")
  s!"{name} exit={if exceptional then "throw" else "normal"} " ++
    s!"shape={(before.outer.map (·.cells.length)).getD 0}/{shape before}/w{if objectAlive before then 1 else 0} " ++
    destroyed ++ s!"cleared=w{if objectAlive after then 1 else 0} out=w{if objectAlive out then 1 else 0}\n"

def sourceCases : List (Distance × Length × Bool) :=
  [false,true].flatMap fun exceptional => [Distance.one,.two,.three].flatMap fun distance =>
    [Length.zero,.one,.two,.three,.four].map fun length => (distance,length,exceptional)

def output : String :=
  String.join (sourceCases.map fun (distance,length,exceptional) => renderCase distance length exceptional) ++ "END " ++
    String.join (sourceCases.map fun (distance,length,exceptional) =>
      let name := Name.ofParts distance length exceptional
      s!"{name}={if objectAlive (outside distance name length.value) then "live" else "gone"} ") ++ "\n"

end PerlLocal.NegativeRestorationThresholdExamples
