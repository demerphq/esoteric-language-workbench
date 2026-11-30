import PerlLocal.NegativeLocalRetentionLaws
import PerlLocal.StructuralArrayIndependentLengthExamples

/-! Reachable negative frames come from actual existing-position entry. An
underflowed inner frame must not prevent an older ordinary frame unwinding. -/
namespace PerlLocal.NegativeLocalRetentionExamples
open NegativeLocalRetention NegativeLocalRetentionLaws
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def initialRaw := StructuralArrayIndependentLengthExamples.initial .middle
def initial : State := fromStructural initialRaw
def watched : State := (NegativeLocalRetention.observeScalar 1 initial).getD initial
def run (command : StructuralArrayGuestPublication.Command) (before : State) : State :=
  (NegativeLocalRetention.executeAndDrain config .observed544 command before).getD before
def outerEntered := run (.localize (.fromStart 0) "outer") watched
def innerEntered := run (.localize (.fromEnd 2) "inner") outerEntered
def cleared := run .clear innerEntered
def underflowed := run .leave cleared
def restoredOlder := run .leave underflowed
def clearedAgain := run .clear restoredOlder
def forgotten := (forgetEmptyOuter clearedAgain).getD clearedAgain

def current (before : State) : StructuralArrayLifetime.State := {
  context := before.outer.getD { object := config.outer,cells := [] }
  runtime := before.runtime }

/-- Used only after an actual outer-context premise. This proof helper does
not authorize a fallback view when source access has no admitted context. -/
def bodyPublication (command : StructuralArrayGuestPublication.Command) (before : State) : StructuralArrayLifetime.State :=
  (StructuralArrayGuestPublication.executeGuest config command (current before)).getD initialRaw

def leavePublication (before : State) : State :=
  (NegativeLocalRetention.leave config .observed544 before).getD before

theorem actual_initial_heap_and_observer_are_admitted : Valid config initial ∧
    NegativeLocalRetention.observeScalar 1 initial = some watched ∧ Valid config watched := by
  have valid := an_admitted_structural_source_initializes_the_carrier_boundary config initialRaw
    (StructuralArrayIndependentLengthExamples.initial_filler_heaps_are_admitted_ready .middle)
  exact ⟨valid,rfl,selecting_an_actual_scalar_weak_observer_preserves_full_validity config 1 initial watched valid rfl⟩

theorem admitted_body_step_derives_validity
    (command : StructuralArrayGuestPublication.Command) (before : State) (valid : Valid config before)
    (outer : before.outer = some (current before).context) (nonexit : command ≠ .leave)
    (publication : StructuralArrayGuestPublication.executeGuest config command (current before) = some (bodyPublication command before))
    (length : before.runtime.memory.cells.length ≤ (bodyPublication command before).runtime.memory.cells.length) :
    Valid config (run command before) := by
  obtain ⟨after,completed,post,_⟩ := admitted_nonexit_guest_publication_has_total_carrier_cleanup
    config .observed544 command before (current before).context (bodyPublication command before)
      valid outer nonexit rfl publication length
  have same : run command before = after := by unfold run; rw [completed]; rfl
  rw [same]; exact post

theorem admitted_leave_step_derives_validity (before : State) (valid : Valid config before)
    (publication : NegativeLocalRetention.leave config .observed544 before = some (leavePublication before)) :
    Valid config (run .leave before) := by
  obtain ⟨after,completed,post,_⟩ := admitted_policy_leave_has_total_valid_cleanup config .observed544
    before (leavePublication before) valid rfl publication
  have same : run .leave before = after := by
    unfold run
    rw [every_guest_scope_exit_uses_the_selected_underflow_policy,completed]
    rfl
  rw [same]; exact post

theorem actual_outer_local_entry_derives_validity : Valid config outerEntered := by
  exact admitted_body_step_derives_validity (.localize (.fromStart 0) "outer") watched
    actual_initial_heap_and_observer_are_admitted.2.2 rfl (by intro impossible; cases impossible) rfl (by decide)

theorem actual_existing_negative_entry_derives_validity : Valid config innerEntered := by
  exact admitted_body_step_derives_validity (.localize (.fromEnd 2) "inner") outerEntered
    actual_outer_local_entry_derives_validity rfl (by intro impossible; cases impossible) rfl (by decide)

theorem actual_body_clear_derives_validity : Valid config cleared := by
  exact admitted_body_step_derives_validity .clear innerEntered actual_existing_negative_entry_derives_validity
    rfl (by intro impossible; cases impossible) rfl (by decide)

theorem actual_underflow_and_older_restore_both_derive_validity :
    Valid config underflowed ∧ Valid config restoredOlder := by
  have underflow := admitted_leave_step_derives_validity cleared actual_body_clear_derives_validity rfl
  exact ⟨underflow,admitted_leave_step_derives_validity underflowed underflow rfl⟩

theorem actual_later_clear_and_outer_forgetting_derive_validity : Valid config clearedAgain ∧ Valid config forgotten := by
  have cleared := admitted_body_step_derives_validity .clear restoredOlder
    actual_underflow_and_older_restore_both_derive_validity.2 rfl (by intro impossible; cases impossible) rfl (by decide)
  have completed : forgetEmptyOuter clearedAgain = some forgotten := rfl
  exact ⟨cleared,(forgetting_an_empty_outer_access_context_preserves_the_owning_carrier config clearedAgain forgotten cleared completed).1⟩

theorem underflow_preserves_older_frames_and_restores_their_actual_saved_cell :
    underflowed.retained = [1] ∧
      (current underflowed).context.pending = [.array config.outer (.fromStart 0) 3] ∧
      (current underflowed).context.cells = [] ∧
      (current restoredOlder).context.pending = [] ∧ (current restoredOlder).context.cells = [some 3] ∧
      CellOwners.lookup restoredOlder.runtime.memory.cells 3 = some (.text "a") := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem retained_scalar_and_referent_survive_leaving_the_outer_access_context :
    forgotten.outer = none ∧ forgotten.retained = [1] ∧ scalarAlive forgotten = true ∧
      CellOwners.lookup forgotten.runtime.memory.cells 1 = some (.strong config.child.target) ∧
      forgotten.runtime.memory.registry config.child.target = true ∧ forgotten.runtime.memory.events = [] := by
  have alive := retained_scalar_weak_identity_survives_without_an_outer_access_context config forgotten
    actual_later_clear_and_outer_forgetting_derive_validity.2 1 rfl (by exact List.mem_cons_self)
  exact ⟨rfl,rfl,alive,rfl,rfl,rfl⟩

def objectAlive (state : State) : Bool :=
  match MixedLifetime.readParent state.runtime.memory state.runtime.memory.selected with
  | some (.weak target) => state.runtime.memory.registry target
  | _ => false

def lengthOf (state : State) : Option Nat := state.outer.map fun context => context.cells.length

def readFirstText (state : State) : Option String := do
  let context ← state.outer
  let some cell ← ArrayLocal.getAt context.cells 0 | none
  let .text text ← CellOwners.lookup state.runtime.memory.cells cell | none
  some text

def observation (state : State) : String :=
  s!"{if scalarAlive state then 1 else 0}/{if objectAlive state then 1 else 0}"

def output : String :=
  s!"inner={(lengthOf underflowed).getD 0}/{observation underflowed} " ++
  s!"older={(lengthOf restoredOlder).getD 0}/{(readFirstText restoredOlder).getD "missing"}/{observation restoredOlder} " ++
  s!"clear={(lengthOf clearedAgain).getD 0}/{observation clearedAgain} out={observation forgotten}\n" ++
  s!"END={observation forgotten}\n"

end PerlLocal.NegativeLocalRetentionExamples
