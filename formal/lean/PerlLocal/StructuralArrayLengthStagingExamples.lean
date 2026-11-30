import PerlLocal.StructuralArrayLengthStagingLaws
import PerlLocal.StructuralArrayLifetimeExamples

namespace PerlLocal.StructuralArrayLengthStagingExamples
open StructuralArrayLengthStaging StructuralArrayLengthStagingLaws
open StructuralArrayExecutionInvariant MixedLifetimeFinalizationLaws
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

inductive Position where
  | first | middle | last

def initial (position : Position) : StructuralArrayLifetime.State :=
  StructuralArrayLifetime.bootstrap config
    [some (.weak config.child.target),some (.strong config.child.target),some (.text "c")] [2]
    (match position with
      | .first => [some 1,none,none]
      | .middle => [none,some 1,none]
      | .last => [none,none,some 1])

def published (operation : Operation) (position : Position) : State :=
  (StructuralArrayLengthStaging.publish config operation (initial position)).getD
    { execution := .ready (initial position),plan := { oldLength := 3,pending := [] } }

def finished (operation : Operation) (position : Position) : State :=
  (StructuralArrayLengthStaging.finish config (published operation position)).getD (published operation position)

theorem sparse_initial_heap_is_admitted_ready (position : Position) : Ready config (initial position) := by
  have counts : ∀ cell, OwnershipCounters.get config.child.keys (initial position).runtime.memory.holders cell =
      OwnershipCounters.occurrences cell
        ((initial position).context.roots ++ MixedLifetimeFinalization.roots (initial position).runtime) := by
    intro cell
    exact OwnershipCounters.initialized_table_is_exact config.child.keys _ cell
  have ownership : FramedOwnership config.child (initial position).context.roots (initial position).runtime := by
    refine ⟨counts,?_,?_,?_,?_⟩
    · intro cell
      rw [counts]
      cases position <;> (rcases cell with _ | (_ | (_ | cell)) <;> rfl)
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

theorem actual_sparse_publication_succeeds (operation : Operation) (position : Position) :
    StructuralArrayLengthStaging.publish config operation (initial position) = some (published operation position) := by
  cases operation with
  | clear => cases position <;> rfl
  | «prefix» count => cases position <;> rfl

theorem actual_sparse_cleanup_derives_its_full_execution_boundary (operation : Operation) (position : Position) :
    StructuralArrayLengthStaging.finish config (published operation position) = some (finished operation position) ∧
      Valid config (finished operation position).execution ∧ Marked (finished operation position) ∧
      (finished operation position).plan.completed = true := by
  obtain ⟨after,completed,valid,marked,done,_length⟩ :=
    admitted_publication_has_total_staged_cleanup_on_the_actual_runtime config operation (initial position)
      (published operation position) (sparse_initial_heap_is_admitted_ready position) rfl
      (actual_sparse_publication_succeeds operation position)
  have same : finished operation position = after := by unfold finished; rw [completed]; rfl
  rw [same]
  exact ⟨completed,valid,marked,done⟩

theorem sparse_prefix_visibility_depends_on_physical_position :
    (finished (.prefix 2) .first).entries = [3] ∧
      (finished (.prefix 2) .middle).entries = [1] ∧
      (finished (.prefix 3) .middle).entries = [3] ∧
      (finished (.prefix 3) .last).entries = [0] := ⟨rfl,rfl,rfl,rfl⟩

theorem clear_visibility_uses_old_length_at_every_child_position :
    (finished .clear .first).entries = [3] ∧ (finished .clear .middle).entries = [3] ∧
      (finished .clear .last).entries = [3] := ⟨rfl,rfl,rfl⟩

def runtimeOf (execution : StructuralArrayLifetime.Execution) : MixedLifetimeFinalization.Runtime 1 :=
  match execution with | .ready state => state.runtime | .callback _ cursor => cursor.runtime

def weakAlive (state : State) : Bool :=
  let runtime := runtimeOf state.execution
  match MixedLifetime.readParent runtime.memory runtime.memory.selected with
  | some (.weak target) => runtime.memory.registry target
  | _ => false

def recovered (before : State) : StructuralArrayLifetime.State := {
  context := StructuralArrayLifetimeLaws.contextOf before.execution
  runtime := runtimeOf before.execution }

def laterClearPublication (before : State) : State :=
  (StructuralArrayLengthStaging.publish config .clear (recovered before)).getD before

def clearAfter (before : State) : State :=
  let staged := laterClearPublication before
  (StructuralArrayLengthStaging.finish config staged).getD staged

theorem a_quiescent_valid_execution_recovers_the_actual_ready_state (state : State)
    (valid : Valid config state.execution) (quiet : state.execution.quiescent.isSome = true) :
    Ready config (recovered state) := by
  cases execution : state.execution with
  | callback _ _ => simp only [execution,StructuralArrayLifetime.Execution.quiescent] at quiet; cases quiet
  | ready raw =>
      have ready : Ready config raw := by simpa only [execution,Valid] using valid
      have same : recovered state = raw := by simp only [recovered,runtimeOf,execution,StructuralArrayLifetimeLaws.contextOf]
      rw [same]; exact ready

inductive Count where
  | one | two | three

def Count.value : Count → Nat | .one => 1 | .two => 2 | .three => 3

theorem later_clear_uses_actual_successful_publication_and_cleanup (count : Count) (position : Position) :
    let before := finished (.prefix count.value) position
    StructuralArrayLengthStaging.publish config .clear (recovered before) = some (laterClearPublication before) ∧
      StructuralArrayLengthStaging.finish config (laterClearPublication before) = some (clearAfter before) := by
  cases count <;> cases position <;> exact ⟨rfl,rfl⟩

theorem later_clear_derives_validity_from_the_completed_prefix (count : Count) (position : Position) :
    Valid config (clearAfter (finished (.prefix count.value) position)).execution := by
  let before := finished (.prefix count.value) position
  have first := actual_sparse_cleanup_derives_its_full_execution_boundary (.prefix count.value) position
  have quiet := (successful_staged_finish_has_a_quiescent_completed_execution config _ _ first.1).1
  have ready := a_quiescent_valid_execution_recovers_the_actual_ready_state before first.2.1 quiet
  have calls := later_clear_uses_actual_successful_publication_and_cleanup count position
  obtain ⟨actual,completed,valid,_⟩ := admitted_publication_has_total_staged_cleanup_on_the_actual_runtime
    config .clear (recovered before) (laterClearPublication before) ready rfl calls.1
  have same : actual = clearAfter before := Option.some.inj (completed.symm.trans calls.2)
  rw [same] at valid
  exact valid

def renderEntries (state : State) : String := String.join (state.entries.map fun length => s!"D/{length} ")

def renderCase (count : Nat) (position : Position) : String :=
  let state := finished (.prefix count) position
  let context := StructuralArrayLifetimeLaws.contextOf state.execution
  let after := clearAfter state
  let index := match position with | .first => 0 | .middle => 1 | .last => 2
  let cells := String.intercalate "," (context.cells.map fun cell => match cell with | none => "hole" | some _ => "object")
  s!"prefix{count}/p{index} " ++ renderEntries state ++
    s!"after={context.cells.length}/{cells}/w{if weakAlive state then 1 else 0} " ++ renderEntries after ++
    s!"cleared={(StructuralArrayLifetimeLaws.contextOf after.execution).cells.length}/w{if weakAlive after then 1 else 0}\n"

def output : String := String.join ([1,2,3].flatMap fun count =>
  [Position.first,.middle,.last].map fun position => renderCase count position)

end PerlLocal.StructuralArrayLengthStagingExamples
