import PerlLocal.RetainedScalarWriteLaws
import PerlLocal.NegativeLocalRetentionExamples
import PerlLocal.TaskStructuralPublication

/-! Bounded post-lexical-exit write controls. Normal/throwing source bodies
share this admitted restoration tail; this is not general exception semantics. -/
namespace PerlLocal.RetainedScalarWriteExamples
open NegativeLocalRetention NegativeLocalRetentionLaws
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

inductive SourceCase where
  | normalKeep | normalWrite | thrownKeep | thrownWrite

def SourceCase.label : SourceCase → String
  | .normalKeep => "e0/w0" | .normalWrite => "e0/w1"
  | .thrownKeep => "e1/w0" | .thrownWrite => "e1/w1"

def initialRaw (label : String) : StructuralArrayLifetime.State :=
  let before := NegativeLocalRetentionExamples.initialRaw
  { before with runtime := { before.runtime with memory := { before.runtime.memory with
    cells := before.runtime.memory.cells.set 2 (some (.text label)) } } }

def initial (label : String) : NegativeLocalRetention.State := fromStructural (initialRaw label)
def watched (label : String) := (NegativeLocalRetention.observeScalar 1 (initial label)).getD (initial label)
def entered (label : String) := NegativeLocalRetentionExamples.run (.localize (.fromEnd 2) "temporary") (watched label)
def cleared (label : String) := NegativeLocalRetentionExamples.run .clear (entered label)
def restored (label : String) := NegativeLocalRetentionExamples.run .leave (cleared label)
def outside (label : String) := (forgetEmptyOuter (restored label)).getD (restored label)
@[irreducible] def entry (label : String) : RetainedScalarWrite.Execution :=
  (RetainedScalarWrite.publish config (outside label)).getD (.ready (outside label))
@[irreducible] def finished (label : String) := (RetainedScalarWrite.writeAndFinish config (outside label)).getD (outside label)
def repeated (label : String) := (RetainedScalarWrite.writeAndFinish config (finished label)).getD (finished label)

theorem labelled_initial_heap_is_admitted (label : String) : NegativeLocalRetention.Valid config (initial label) := by
  have base := StructuralArrayIndependentLengthExamples.initial_filler_heaps_are_admitted_ready .middle
  have ready := TaskStructuralPublication.plain_scalar_text_assignment_preserves_focused_readiness config
    NegativeLocalRetentionExamples.initialRaw 2 (.text "c") label base rfl rfl
  exact an_admitted_structural_source_initializes_the_carrier_boundary config (initialRaw label) ready

theorem actual_source_entry_and_body_clear_derive_validity (label : String) :
    NegativeLocalRetention.Valid config (watched label) ∧ NegativeLocalRetention.Valid config (entered label) ∧
      NegativeLocalRetention.Valid config (cleared label) := by
  have watchedValid := selecting_an_actual_scalar_weak_observer_preserves_full_validity config 1
    (initial label) (watched label) (labelled_initial_heap_is_admitted label) rfl
  have enteredValid := NegativeLocalRetentionExamples.admitted_body_step_derives_validity
    (.localize (.fromEnd 2) "temporary") (watched label) watchedValid rfl (by intro impossible; cases impossible) rfl
      (by change 5 ≤ 6; decide)
  have clearedValid := NegativeLocalRetentionExamples.admitted_body_step_derives_validity
    .clear (entered label) enteredValid rfl (by intro impossible; cases impossible) rfl
      (by change 6 ≤ 6; decide)
  exact ⟨watchedValid,enteredValid,clearedValid⟩

theorem supported_restore_and_lexical_access_exit_derive_validity (label : String)
    (publication : NegativeLocalRetention.leave config .observed544 (cleared label) =
      some (NegativeLocalRetentionExamples.leavePublication (cleared label)))
    (exited : forgetEmptyOuter (restored label) = some (outside label)) :
    NegativeLocalRetention.Valid config (restored label) ∧ NegativeLocalRetention.Valid config (outside label) := by
  have restoredValid := NegativeLocalRetentionExamples.admitted_leave_step_derives_validity
    (cleared label) (actual_source_entry_and_body_clear_derive_validity label).2.2 publication
  exact ⟨restoredValid,(forgetting_an_empty_outer_access_context_preserves_the_owning_carrier
    config (restored label) (outside label) restoredValid exited).1⟩

theorem source_cases_derive_restoration_and_lexical_exit_validity (sample : SourceCase) :
    NegativeLocalRetention.Valid config (restored sample.label) ∧ NegativeLocalRetention.Valid config (outside sample.label) := by
  cases sample with
  | normalKeep => exact supported_restore_and_lexical_access_exit_derive_validity "e0/w0" rfl rfl
  | normalWrite => exact supported_restore_and_lexical_access_exit_derive_validity "e0/w1" rfl rfl
  | thrownKeep => exact supported_restore_and_lexical_access_exit_derive_validity "e1/w0" rfl rfl
  | thrownWrite => exact supported_restore_and_lexical_access_exit_derive_validity "e1/w1" rfl rfl

theorem every_supported_write_uses_its_actual_native_publication (sample : SourceCase) :
    RetainedScalarWrite.publish config (outside sample.label) = some (entry sample.label) := by
  cases sample <;> unfold entry <;> rfl

theorem successful_option_result_keeps_its_established_predicate
    (computation : Option α) (fallback : α) (predicate : α → Prop)
    (success : ∃ result, computation = some result ∧ predicate result) :
    computation = some (computation.getD fallback) ∧ predicate (computation.getD fallback) := by
  obtain ⟨result,completed,valid⟩ := success
  cases completed
  exact ⟨rfl,valid⟩

theorem supported_observer_write_derives_full_entry_and_completion_validity (label : String)
    (valid : NegativeLocalRetention.Valid config (outside label))
    (publication : RetainedScalarWrite.publish config (outside label) = some (entry label)) :
    RetainedScalarWrite.Valid config (entry label) ∧
      RetainedScalarWrite.writeAndFinish config (outside label) = some (finished label) ∧
      NegativeLocalRetention.Valid config (finished label) := by
  have entryValid := (RetainedScalarWriteLaws.successful_actual_observer_write_establishes_the_native_boundary
    config (outside label) (entry label) valid publication).1
  obtain ⟨after,completed,post,_⟩ := RetainedScalarWriteLaws.supported_actual_weak_scalar_write_has_total_valid_completion
    config (outside label) (entry label) valid rfl publication
  have result := successful_option_result_keeps_its_established_predicate
    (RetainedScalarWrite.writeAndFinish config (outside label)) (outside label)
    (NegativeLocalRetention.Valid config) ⟨after,completed,post⟩
  unfold finished
  exact ⟨entryValid,result⟩

theorem actual_observer_write_derives_full_entry_and_completion_validity (sample : SourceCase) :
    RetainedScalarWrite.Valid config (entry sample.label) ∧
      RetainedScalarWrite.writeAndFinish config (outside sample.label) = some (finished sample.label) ∧
      NegativeLocalRetention.Valid config (finished sample.label) :=
  supported_observer_write_derives_full_entry_and_completion_validity sample.label
    (source_cases_derive_restoration_and_lexical_exit_validity sample).2
    (every_supported_write_uses_its_actual_native_publication sample)

def objectAliveRuntime (runtime : MixedLifetimeFinalization.Runtime 1) : Bool :=
  match MixedLifetime.readParent runtime.memory runtime.memory.selected with
  | some (.weak target) => runtime.memory.registry target
  | _ => false

theorem real_callback_sees_the_same_retained_scalar_already_undef (sample : SourceCase) :
    let label := sample.label
    (outside label).outer = none ∧ (outside label).scalarObserver = some 1 ∧
      (RetainedScalarWrite.shellOf (entry label)).scalarObserver = some 1 ∧
      (RetainedScalarWrite.shellOf (entry label)).retained = [1] ∧
      RetainedScalarWrite.observedValue (entry label) = some .undef ∧
      (RetainedScalarWrite.runtimeOf (entry label)).active.isSome = true ∧
      objectAliveRuntime (RetainedScalarWrite.runtimeOf (entry label)) = true ∧
      (RetainedScalarWrite.runtimeOf (entry label)).memory.events = [.destroy config.child.target (.text label)] := by
  cases sample <;> unfold entry <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem completed_write_keeps_scalar_identity_and_retires_its_referent_once (sample : SourceCase) :
    let label := sample.label
    (finished label).outer = none ∧ (finished label).retained = [1] ∧
      (finished label).scalarObserver = some 1 ∧ scalarAlive (finished label) = true ∧
      CellOwners.lookup (finished label).runtime.memory.cells 1 = some .undef ∧
      objectAliveRuntime (finished label).runtime = false ∧
      (finished label).runtime.active = none ∧
      (finished label).runtime.memory.events = [.destroy config.child.target (.text label)] := by
  cases sample <;> unfold finished <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem a_second_undef_write_has_no_second_finalizer (sample : SourceCase) :
    let label := sample.label
    RetainedScalarWrite.publish config (finished label) = some (.ready (repeated label)) ∧
      (repeated label).runtime.memory.events = (finished label).runtime.memory.events ∧
      scalarAlive (repeated label) = true ∧ objectAliveRuntime (repeated label).runtime = false := by
  cases sample <;> unfold repeated finished <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem the_second_supported_write_also_derives_full_validity (sample : SourceCase) :
    NegativeLocalRetention.Valid config (repeated sample.label) := by
  have beforeValid := (actual_observer_write_derives_full_entry_and_completion_validity sample).2.2
  have publication := (a_second_undef_write_has_no_second_finalizer sample).1
  obtain ⟨after,completed,valid,_⟩ := RetainedScalarWriteLaws.supported_actual_weak_scalar_write_has_total_valid_completion
    config (finished sample.label) (.ready (repeated sample.label)) beforeValid rfl publication
  have result := successful_option_result_keeps_its_established_predicate
    (RetainedScalarWrite.writeAndFinish config (finished sample.label)) (finished sample.label)
    (NegativeLocalRetention.Valid config) ⟨after,completed,valid⟩
  exact result.2

def labelOf (exceptional write : Bool) : String := s!"e{if exceptional then 1 else 0}/w{if write then 1 else 0}"

def finalCase (exceptional write : Bool) : NegativeLocalRetention.State :=
  if write then finished (labelOf exceptional write) else outside (labelOf exceptional write)

def observation (state : NegativeLocalRetention.State) : String :=
  s!"{if scalarAlive state then 1 else 0}/{if objectAliveRuntime state.runtime then 1 else 0}"

def renderCase (exceptional write : Bool) : String :=
  let label := labelOf exceptional write
  let before := outside label
  let after := finalCase exceptional write
  let events := after.runtime.memory.events.drop before.runtime.memory.events.length
  let destroyed := String.join (events.map fun event => match event with
    | .destroy _ (.text name) => s!"D({name})/write-after-lexical-exit " | _ => "unexpected-event ")
  s!"{label} exit={if exceptional then "throw" else "normal"} restored={observation (restored label)} " ++
    s!"out={observation before} " ++ destroyed ++ s!"written={observation after}\n"

def output : String :=
  let cases := [false,true].flatMap fun exceptional => [false,true].map fun write => (exceptional,write)
  String.join (cases.map fun (exceptional,write) => renderCase exceptional write) ++ "END " ++
    String.join (cases.map fun (exceptional,write) => s!"{labelOf exceptional write}={observation (finalCase exceptional write)} ") ++ "\n"

end PerlLocal.RetainedScalarWriteExamples
