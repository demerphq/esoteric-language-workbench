import PerlLocal.StructuralArrayCompletedCopyRelease
import PerlLocal.StructuralArrayLengthStagingExamples

namespace PerlLocal.StructuralArrayIndependentLengthExamples
open StructuralArrayLengthStaging StructuralArrayLengthStagingLaws StructuralArrayExecutionInvariant
open StructuralArrayLengthStagingExamples (Position)
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

inductive Removal where
  | clear | one | two | three

def Removal.operation : Removal → Operation
  | .clear => .clear | .one => .prefix 1 | .two => .prefix 2 | .three => .prefix 3

def positionIndex : Position → Nat | .first => 0 | .middle => 1 | .last => 2

def initial (position : Position) : StructuralArrayLifetime.State :=
  StructuralArrayLifetime.bootstrap config
    [some (.weak config.child.target),some (.strong config.child.target),some (.text "c"),
      some (.text (match position with | .first => "b" | _ => "a")),
      some (.text (match position with | .last => "b" | _ => "c"))] [2]
    (match position with
      | .first => [some 1,some 3,some 4]
      | .middle => [some 3,some 1,some 4]
      | .last => [some 3,some 4,some 1])

def copied (position : Position) (held : Bool) : StructuralArrayLifetime.State :=
  if held then (StructuralArrayStrongCopies.copyAt config (positionIndex position) (initial position)).getD (initial position)
  else initial position

def published (removal : Removal) (position : Position) (held : Bool) : StructuralArrayLengthStaging.State :=
  let source := copied position held
  (StructuralArrayLengthStaging.publish config removal.operation source).getD
    { execution := .ready source,plan := { oldLength := source.context.cells.length,pending := [] } }

def mutated (removal : Removal) (position : Position) (held : Bool) : StructuralArrayLengthStaging.State :=
  (StructuralArrayLengthStaging.finish config (published removal position held)).getD (published removal position held)

def heldRelease (removal : Removal) (position : Position) (held : Bool) : StructuralArrayCompletedCopyRelease.Result :=
  let state := mutated removal position held
  let fallback : StructuralArrayCompletedCopyRelease.Result := { state := StructuralArrayCompletedCopyRelease.source state,entries := [] }
  if held then (StructuralArrayCompletedCopyRelease.release config state).getD fallback else fallback

def finalPublication (removal : Removal) (position : Position) (held : Bool) : StructuralArrayLengthStaging.State :=
  let source := (heldRelease removal position held).state
  (StructuralArrayLengthStaging.publish config .clear source).getD
    { execution := .ready source,plan := { oldLength := source.context.cells.length,pending := [] } }

def finalClear (removal : Removal) (position : Position) (held : Bool) : StructuralArrayLengthStaging.State :=
  (StructuralArrayLengthStaging.finish config (finalPublication removal position held)).getD (finalPublication removal position held)

theorem initial_filler_heaps_are_admitted_ready (position : Position) : Ready config (initial position) := by
  have counts : ∀ cell, OwnershipCounters.get config.child.keys (initial position).runtime.memory.holders cell =
      OwnershipCounters.occurrences cell ((initial position).context.roots ++ MixedLifetimeFinalization.roots (initial position).runtime) := by
    intro cell
    exact OwnershipCounters.initialized_table_is_exact config.child.keys _ cell
  have ownership : MixedLifetimeFinalizationLaws.FramedOwnership config.child (initial position).context.roots (initial position).runtime := by
    refine ⟨counts,?_,?_,?_,?_⟩
    · intro cell
      rw [counts]
      cases position <;> (rcases cell with _ | (_ | (_ | (_ | (_ | cell)))) <;> rfl)
    · cases position <;> rfl
    · cases position <;> rfl
    · cases position <;> rfl
  refine ⟨ownership,?_,?_,?_,rfl,rfl,?_,?_,?_⟩
  · cases position <;> exact ⟨by decide,by decide,by decide,by decide⟩
  · refine ⟨?_,?_,?_⟩
    · intro who; cases position <;> rfl
    · intro who frame impossible; cases position <;> cases impossible
    · intro who; cases position <;> rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · intro identity impossible; cases position <;> cases impossible
  · cases position <;> exact ⟨List.Pairwise.nil,True.intro⟩
  · cases position <;> exact ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem retained_values_come_from_the_actual_selected_child_scalar (position : Position) :
    StructuralArrayStrongCopies.copyAt config (positionIndex position) (initial position) = some (copied position true) := by
  cases position <;> rfl

theorem copied_sources_derive_full_ready (position : Position) (held : Bool) : Ready config (copied position held) := by
  cases held with
  | false => exact initial_filler_heaps_are_admitted_ready position
  | true => exact (StructuralArrayStrongCopyLaws.actual_selected_strong_copy_publishes_full_ready config
      (positionIndex position) (initial position) (copied position true) (initial_filler_heaps_are_admitted_ready position)
      (retained_values_come_from_the_actual_selected_child_scalar position)).1

theorem all_mutations_have_actual_publication_support (removal : Removal) (position : Position) (held : Bool) :
    StructuralArrayLengthStaging.publish config removal.operation (copied position held) = some (published removal position held) := by
  cases removal <;> cases position <;> cases held <;> rfl

theorem all_mutation_endpoints_derive_validity_and_completion (removal : Removal) (position : Position) (held : Bool) :
    StructuralArrayLengthStaging.finish config (published removal position held) = some (mutated removal position held) ∧
      Valid config (mutated removal position held).execution ∧
      (mutated removal position held).plan.completed = true ∧ (mutated removal position held).execution.quiescent.isSome = true := by
  obtain ⟨after,completed,valid,_marked,done,_length⟩ := admitted_publication_has_total_staged_cleanup_on_the_actual_runtime
    config removal.operation (copied position held) (published removal position held) (copied_sources_derive_full_ready position held) rfl
      (all_mutations_have_actual_publication_support removal position held)
  have same : mutated removal position held = after := by unfold mutated; rw [completed]; rfl
  rw [same]
  exact ⟨completed,valid,done,(successful_staged_finish_has_a_quiescent_completed_execution config _ _ completed).1⟩

theorem all_independent_releases_are_actual_successes (removal : Removal) (position : Position) :
    StructuralArrayCompletedCopyRelease.release config (mutated removal position true) = some (heldRelease removal position true) := by
  cases removal <;> cases position <;> rfl

theorem both_held_intervals_derive_full_ready (removal : Removal) (position : Position) (held : Bool) :
    Ready config (heldRelease removal position held).state := by
  have mutation := all_mutation_endpoints_derive_validity_and_completion removal position held
  cases held with
  | false => exact StructuralArrayCompletedCopyRelease.quiescent_source_recovers_full_ready config _ mutation.2.1 mutation.2.2.2
  | true => exact (StructuralArrayCompletedCopyRelease.successful_completed_release_derives_full_ready config _ _
      mutation.2.1 rfl (all_independent_releases_are_actual_successes removal position)).1

theorem all_subsequent_clears_have_actual_publication_support (removal : Removal) (position : Position) (held : Bool) :
    StructuralArrayLengthStaging.publish config .clear (heldRelease removal position held).state =
      some (finalPublication removal position held) := by
  cases removal <;> cases position <;> cases held <;> rfl

theorem all_subsequent_clear_endpoints_derive_validity (removal : Removal) (position : Position) (held : Bool) :
    StructuralArrayLengthStaging.finish config (finalPublication removal position held) = some (finalClear removal position held) ∧
      Valid config (finalClear removal position held).execution := by
  obtain ⟨after,completed,valid,_⟩ := admitted_publication_has_total_staged_cleanup_on_the_actual_runtime
    config .clear (heldRelease removal position held).state (finalPublication removal position held)
      (both_held_intervals_derive_full_ready removal position held) rfl (all_subsequent_clears_have_actual_publication_support removal position held)
  have same : finalClear removal position held = after := by unfold finalClear; rw [completed]; rfl
  rw [same]
  exact ⟨completed,valid⟩

def weakAlive (state : StructuralArrayLifetime.State) : Bool :=
  match MixedLifetime.readParent state.runtime.memory state.runtime.memory.selected with
  | some (.weak target) => state.runtime.memory.registry target
  | _ => false

def renderCells (state : StructuralArrayLifetime.State) : String :=
  String.intercalate "," (state.context.cells.map fun cell => match cell with
    | none => "hole"
    | some cell => match CellOwners.lookup state.runtime.memory.cells cell with
      | some (.strong _) => "object" | some (.text text) => text | _ => "undef")

def renderCase (removal : Removal) (position : Position) (held : Bool) : String :=
  let state := mutated removal position held
  let source := StructuralArrayCompletedCopyRelease.source state
  let released := heldRelease removal position held
  let cleared := finalClear removal position held
  let label := match removal with | .clear => "clear" | .one => "prefix1" | .two => "prefix2" | .three => "prefix3"
  let renderEntries := fun entries : List Nat => String.join (entries.map fun length => s!"D/{length} ")
  s!"{label}/p{(positionIndex position)}/h{if held then 1 else 0} " ++ renderEntries state.entries ++
    s!"after={source.context.cells.length}/{renderCells source}/w{if weakAlive source then 1 else 0} " ++
    renderEntries released.entries ++ s!"held=w{if weakAlive released.state then 1 else 0} " ++ renderEntries cleared.entries ++
    s!"cleared={(StructuralArrayLifetimeLaws.contextOf cleared.execution).cells.length}/w{if StructuralArrayLengthStagingExamples.weakAlive cleared then 1 else 0}\n"

def output : String := String.join ([Removal.clear,.one,.two,.three].flatMap fun removal =>
  [Position.first,.middle,.last].flatMap fun position => [false,true].map fun held => renderCase removal position held)

theorem removed_child_waits_for_the_actual_independent_release_and_sees_new_length :
    (mutated .two .first true).entries = [] ∧
      (heldRelease .two .first true).entries = [1] ∧
      CellOwners.lookup (heldRelease .two .first true).state.runtime.memory.cells 1 = none ∧
      weakAlive (heldRelease .two .first true).state = false ∧
      (finalClear .two .first true).entries = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem child_still_in_the_array_survives_copy_release_and_dies_under_later_clear :
    (mutated .one .middle true).entries = [] ∧
      (heldRelease .one .middle true).entries = [] ∧
      CellOwners.lookup (heldRelease .one .middle true).state.runtime.memory.cells 1 = some (.strong config.child.target) ∧
      weakAlive (heldRelease .one .middle true).state = true ∧
      (finalClear .one .middle true).entries = [2] := ⟨rfl,rfl,rfl,rfl,rfl⟩

end PerlLocal.StructuralArrayIndependentLengthExamples
