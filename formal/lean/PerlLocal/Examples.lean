import PerlLocal.Laws
import PerlLocal.Places

namespace PerlLocal.Examples

set_option maxRecDepth 8192

def memory : Memory := { store := write (fun _ => .undef) 0 (.integer 10), next := 1 }
def base : Base := fun _ => 0

def initial (code : List Command) : System :=
  { base, memory, tasks := fun _ => { code } }

def scalarAliases : System := runSteps 32 0 (initial [
  .capture 0 "g",
  .localize "g" (.integer 20) [
    .capture 1 "g", .assignRef 0 (.integer 11),
    .observe "g", .observeRef 0, .observeRef 1],
  .observe "g", .observeRef 0, .observeRef 1])

theorem scalar_alias_observations :
    (scalarAliases.tasks 0).observations =
      [.integer 20, .integer 11, .integer 20, .integer 11, .integer 11, .integer 20] := by
  decide

def dynamicCall : System := runSteps 32 0 (initial [
  .localize "g" (.integer 20) [.call [.observe "g"]],
  .call [.observe "g"]])

theorem dynamic_call_observations :
    (dynamicCall.tasks 0).observations = [.integer 20, .integer 10] := by decide

def exceptional : System := runSteps 32 0 (initial [
  .capture 0 "g",
  .localize "g" (.integer 20) [
    .capture 1 "g", .assignRef 0 (.integer 11), .raise (.bytes "stop")]])

theorem exception_restores_binding_and_keeps_effects :
    observe exceptional.base exceptional.memory (exceptional.tasks 0) "g" = .integer 11 ∧
    exceptional.memory.store 1 = .integer 20 ∧
    (exceptional.tasks 0).phase = .done (.thrown (.bytes "stop")) := by decide

/- This is an explicit elaboration assumption: initializer effects occur before
localize. The kernel does not parse or evaluate source initializer expressions. -/
def initializer : System := runSteps 32 0 (initial [
  .capture 0 "g", .observe "g", .assign "g" (.integer 11),
  .localize "g" (.integer 20) [.observe "g", .observeRef 0], .observe "g"])

theorem initializer_observations :
    (initializer.tasks 0).observations = [.integer 10, .integer 20, .integer 11, .integer 11] := by
  decide

def twoTasks : System :=
  { base, memory, tasks := fun id =>
      { code := [.localize "g" (.integer (if id = 0 then 20 else 30))
        [.yieldNow, .observe "g"], .observe "g"] } }

def bothWaiting : System := interleave [0, 0, 1, 1] twoTasks
def firstCompleted : System := runSteps 32 0 (wake 0 bothWaiting)
def bothCompleted : System := runSteps 32 1 (wake 1 firstCompleted)

theorem overlapping_local_scopes_resume_out_of_stack_order :
    (bothCompleted.tasks 0).observations = [.integer 20, .integer 10] ∧
    (bothCompleted.tasks 1).observations = [.integer 30, .integer 10] := by decide

theorem completing_first_does_not_unwind_second :
    lookup firstCompleted.base (firstCompleted.tasks 1) "g" = 2 ∧
    (firstCompleted.tasks 1).phase = .waiting := by decide

def cancelledFirst : System := runSteps 32 0 (deliverCancel 0 bothWaiting)

theorem cancellation_unwinds_only_delivered_task :
    lookup cancelledFirst.base (cancelledFirst.tasks 0) "g" = 0 ∧
    (cancelledFirst.tasks 0).phase = .done .cancelled ∧
    lookup cancelledFirst.base (cancelledFirst.tasks 1) "g" = 2 ∧
    (cancelledFirst.tasks 1).phase = .waiting ∧
    cancelledFirst.memory.store 1 = .integer 20 := by decide

/-- Reinstalling no task view: the second entry overwrites the singleton slot. -/
theorem naive_global_slot_selects_wrong_value_for_first_task :
    bothWaiting.memory.store 2 = .integer 30 ∧
    observe bothWaiting.base bothWaiting.memory (bothWaiting.tasks 0) "g" = .integer 20 := by
  decide

def deliberateSharedWrite : System :=
  { bothWaiting with memory := { bothWaiting.memory with
      store := write bothWaiting.memory.store 1 (.integer 99) } }

theorem binding_isolation_does_not_imply_shared_reference_value_isolation :
    lookup deliberateSharedWrite.base (deliberateSharedWrite.tasks 0) "g" = 1 ∧
    observe deliberateSharedWrite.base deliberateSharedWrite.memory
      (deliberateSharedWrite.tasks 0) "g" = .integer 99 := by decide

end PerlLocal.Examples
