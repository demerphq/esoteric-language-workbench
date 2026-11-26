import PerlLocal.HashAllocation

/-! Fresh allocation examples are computed from runtime commands, not prepared
temporary cells. Sequential observations are compared with ordinary Perl. -/

namespace PerlLocal.AllocationExamples
open Places AggregateViews HashAllocation

def encoding : Encoding := fun place => if place = .hashElement 10 "bar" then [false] else [true]
def bar : Place := .hashElement 10 "bar"
def missing : Place := .hashElement 10 "missing"

def initial : Machine where
  state := {
    heap := {
      entries := fun place => if place = bar then .cell 0 else .absent
      cells := fun _ => .undef
      arrays := fun _ => [] }
    scope := { view := .empty } }
  next := 1

theorem initial_state_is_well_formed : WellFormed initial := by
  constructor
  · intro place
    by_cases same : place = bar <;> simp [initial, same, EntryBound]
  · intro key
    simp [initial, Views.get, OverrideBound]
  · intro frame member
    simp [initial] at member
  · intro location member
    simp [initial] at member

def presentCommands : List HashAllocation.Command := [.capture bar, .assign 10 "bar" (.text "base")]
def present : Machine := run encoding presentCommands initial

def insideCommands : List HashAllocation.Command := [
  .localize bar (.text "temp"), .capture bar, .delete bar,
  .assign 10 "bar" (.text "replacement"), .capture bar,
  .writeCaptured 2 (.text "base+"), .writeCaptured 1 (.text "temp+")]
def inside : Machine := run encoding insideCommands present
def afterScope : Machine := leave inside

def absentIn : Machine := run encoding [.localize missing .undef, .capture missing] afterScope
def absentOut : Machine := run encoding [.leave, .writeCaptured 0 (.text "escaped")] absentIn

def capturedValue (machine : Machine) (index : Nat) : Datum :=
  match machine.captured[index]? with
  | none => .undef
  | some location => machine.state.heap.cells location

def readBar (machine : Machine) : Datum := readHash machine.state.heap encoding machine.state.scope.view 10 "bar"
def missingEntry (machine : Machine) : Entry := entry machine.state.heap encoding machine.state.scope.view missing

theorem present_undef_assignment_keeps_old_reference :
    present.next = 1 ∧ present.captured = [0] ∧ capturedValue present 0 = .text "base" := by decide

theorem deletion_reinsertion_allocates_distinct_cell :
    inside.next = 3 ∧ inside.captured = [2, 1, 0] ∧
    readBar inside = .text "replacement" ∧ capturedValue inside 2 = .text "base+" ∧
    capturedValue inside 1 = .text "temp+" := by decide

theorem restoration_keeps_escaped_allocations :
    readBar afterScope = .text "base+" ∧ capturedValue afterScope 0 = .text "replacement" ∧
    capturedValue afterScope 1 = .text "temp+" ∧ afterScope.next = 3 := by decide

theorem absent_undef_has_membership_and_surviving_escaped_cell :
    missingEntry absentIn = .cell 3 ∧
    readHash absentIn.state.heap encoding absentIn.state.scope.view 10 "missing" = .undef ∧
    missingEntry absentOut = .absent ∧ capturedValue absentOut 0 = .text "escaped" ∧
    absentOut.next = 4 := by decide

theorem observed_allocations_remain_well_formed : WellFormed absentOut := by
  apply finite_commands_preserve_well_formed
  apply finite_commands_preserve_well_formed
  apply leaving_preserves_well_formed
  apply finite_commands_preserve_well_formed
  apply finite_commands_preserve_well_formed
  exact initial_state_is_well_formed

def pool : Pool where
  heap := initial.state.heap
  next := initial.next
  scopes := fun _ => initial.state.scope
  captured := fun _ => []

def overlappingPrefix : List (Nat × HashAllocation.Command) := [
  (0, .localize bar (.text "A")), (0, .capture bar),
  (1, .localize bar (.text "B")), (1, .capture bar),
  (0, .delete bar), (0, .assign 10 "bar" (.text "replacement")), (0, .leave)]

def overlapping : List (Nat × HashAllocation.Command) := overlappingPrefix ++
  [(1, .leave), (1, .writeCaptured 0 (.text "B+"))]

theorem earlier_task_can_unwind_while_later_task_remains_localized :
    let result := HashAllocation.interleave encoding overlappingPrefix pool
    readBar (snapshot result 0) = .undef ∧ readBar (snapshot result 1) = .text "B" := by decide

theorem overlapping_tasks_have_distinct_live_temporaries :
    let result := HashAllocation.interleave encoding overlapping pool
    result.next = 4 ∧ result.captured 0 = [1] ∧ result.captured 1 = [2] ∧
    result.heap.cells 1 = .text "A" ∧ result.heap.cells 2 = .text "B+" ∧
    readBar (snapshot result 0) = .undef ∧ readBar (snapshot result 1) = .undef := by decide

theorem overlapping_tasks_preserve_global_well_formedness :
    PoolWellFormed (HashAllocation.interleave encoding overlapping pool) := by
  apply arbitrary_interleaving_preserves_global_allocation
  intro task
  exact initial_state_is_well_formed

def text : Datum → String
  | .text value => value
  | .undef => "undef"
  | _ => "wrong"

def observations : String :=
  "present:" ++ text (capturedValue present 0) ++ "\n" ++
  "inside:" ++ text (readBar inside) ++ ":" ++ text (capturedValue inside 2) ++ ":" ++
    text (capturedValue inside 1) ++ "\n" ++
  "after:" ++ text (readBar afterScope) ++ ":" ++ text (capturedValue afterScope 0) ++ ":" ++
    text (capturedValue afterScope 1) ++ "\n" ++
  "absent-in:" ++ (match missingEntry absentIn with | .absent => "absent" | _ => "present") ++ ":" ++
    (match readHash absentIn.state.heap encoding absentIn.state.scope.view 10 "missing" with
      | .undef => "undef" | _ => "defined") ++ "\n" ++
  "absent-out:" ++ (match missingEntry absentOut with | .absent => "absent" | _ => "present") ++ ":" ++
    text (capturedValue absentOut 0) ++ "\n"

end PerlLocal.AllocationExamples
