import PerlLocal.UnifiedPool

/-! Async cases are explicit constructions, not observations of built-in Perl
async. The crucial saved cell is allocated after the fixed bases are set. -/

namespace PerlLocal.UnifiedPoolExamples
open Places AggregateViews MixedPaths UnifiedScopes UnifiedPool

def encoding : MixedPaths.Encoding where
  entries := fun _ => [] -- only hash 10 x
  arrays := fun _ => [] -- only array 20

def initial : UnifiedPool.Pool where
  heap := {
    entries := fun place => if place = .hashElement 10 "x" then .cell 0 else .absent
    cells := fun location => if location = 0 then .text "base" else .undef
    arrays := fun _ => [] }
  next := 1
  baseArrays := fun _ => []
  tasks := fun _ => {}

theorem initial_pool_is_well_formed : UnifiedPool.WellFormed initial := by
  intro task
  constructor
  · constructor
    · constructor
      · intro place
        by_cases same : place = .hashElement 10 "x" <;> simp [snapshot, initial, same, HashAllocation.EntryBound]
      · intro key; simp [snapshot, initial, Views.get, HashAllocation.OverrideBound]
      · intro frame member; simp [snapshot, initial] at member
      · intro location member; simp [snapshot, initial] at member
    · intro object location member; simp [snapshot, initial] at member
    · intro key cells selected; simp [snapshot, initial, Views.get] at selected
  · rfl
  · intro frame member; simp [snapshot, initial] at member

def frameCreation : List (Nat × UnifiedPool.Command) := [
  (1, .grow false 20 (.text "saved")),
  (1, .enterArray 20 (.fromStart 0) (.text "temporary"))]

def frameOnly : UnifiedPool.Pool := UnifiedPool.interleave encoding frameCreation initial

theorem only_task_one_has_private_payload (task : Nat) (other : task ≠ 1) :
    frameOnly.tasks task = initial.tasks task := by
  apply arbitrary_peer_commands_keep_payload
  intro action member
  simp only [frameCreation, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same <;> subst action <;> exact Ne.symm other

theorem dynamically_allocated_cell_is_saved_and_not_current :
    frameOnly.next = 3 ∧ (frameOnly.tasks 1).pending = [.array 20 (.fromStart 0) 1] ∧
    shape encoding (snapshot frameOnly 1).machine 20 = [2] ∧ (frameOnly.tasks 1).captured = [] := by decide

/-- The witness cell was never in a fixed base and is in no current raw shape,
raw hash entry or captured list, in ANY task. The unified frame retains it. -/
theorem saved_cell_has_no_other_runtime_root (task : Nat) :
    (∀ place, frameOnly.heap.entries place ≠ .cell 1) ∧
    (∀ key, Views.get (frameOnly.tasks task).hashView key ≠ some (.cell 1)) ∧
    (∀ object, 1 ∉ frameOnly.baseArrays object) ∧
    (∀ key cells, Views.get (frameOnly.tasks task).arrays key = some cells → 1 ∉ cells) ∧
    1 ∉ (frameOnly.tasks task).captured := by
  have base : frameOnly.heap.entries = initial.heap.entries := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro place
    rw [base]
    by_cases same : place = .hashElement 10 "x" <;> simp [initial, same]
  · intro key
    by_cases same : task = 1
    · subst task
      change Views.get .empty key ≠ some (Entry.cell 1)
      simp [Views.get]
    · rw [only_task_one_has_private_payload task same]
      simp [initial, Views.get]
  · intro object
    change 1 ∉ ([] : List Loc)
    simp
  · intro key cells selected
    by_cases same : task = 1
    · subst task
      change Views.get (Views.put .empty (encoding.arrays 20) [2]) key = some cells at selected
      by_cases sameKey : encoding.arrays 20 = key
      · subst key
        simp [Views.get_put_here] at selected
        subst cells
        simp
      · rw [Views.get_put_elsewhere _ _ _ _ sameKey] at selected
        simp [Views.get] at selected
    · rw [only_task_one_has_private_payload task same] at selected
      simp [initial, Views.get] at selected
  · by_cases same : task = 1
    · subst task
      change 1 ∉ ([] : List Loc)
      simp
    · rw [only_task_one_has_private_payload task same]
      simp [initial]

def otherTaskWork : List (Nat × UnifiedPool.Command) := [
  (0, .enterHash 10 "x" (.text "hash-A")),
  (0, .grow false 20 (.text "array-A")),
  (0, .enterArray 20 (.fromStart 0) (.text "local-A"))]

def bothActive : UnifiedPool.Pool := UnifiedPool.interleave encoding otherTaskWork frameOnly

def otherTaskExited : UnifiedPool.Pool := UnifiedPool.interleave encoding [(0, .unwind), (0, .unwind)] bothActive

def finished : UnifiedPool.Pool := UnifiedPool.interleave encoding [
  (1, .captureArray 20 (.fromStart 0)), (1, .unwind), (1, .captureArray 20 (.fromStart 0))] otherTaskExited

theorem both_tasks_select_different_cells_in_same_array :
    bothActive.next = 6 ∧ shape encoding (snapshot bothActive 0).machine 20 = [5] ∧
    shape encoding (snapshot bothActive 1).machine 20 = [2] ∧
    readHash bothActive.heap encoding.entries (bothActive.tasks 0).hashView 10 "x" = .text "hash-A" ∧
    readHash bothActive.heap encoding.entries (bothActive.tasks 1).hashView 10 "x" = .text "base" := by decide

theorem peer_allocations_preserve_frame_only_value :
    otherTaskExited.heap.cells 1 = .text "saved" ∧
    (otherTaskExited.tasks 1).pending = [.array 20 (.fromStart 0) 1] ∧
    shape encoding (snapshot otherTaskExited 1).machine 20 = [2] ∧
    (otherTaskExited.tasks 0).pending = [] := by decide

def olderTaskExited : UnifiedPool.Pool := UnifiedPool.interleave encoding [(1, .unwind)] bothActive

theorem older_scope_can_exit_while_newer_peer_scopes_remain_active :
    (olderTaskExited.tasks 1).pending = [] ∧ (olderTaskExited.tasks 0).pending.length = 2 ∧
    readArray encoding (snapshot olderTaskExited 1).machine 20 (.fromStart 0) = some (.text "saved") ∧
    readArray encoding (snapshot olderTaskExited 0).machine 20 (.fromStart 0) = some (.text "local-A") := by decide

theorem peer_restoration_recovers_saved_cell_and_keeps_temporary :
    shape encoding (snapshot finished 1).machine 20 = [1] ∧
    finished.heap.cells 1 = .text "saved" ∧ finished.heap.cells 2 = .text "temporary" ∧
    (finished.tasks 1).captured = [1, 2] := by decide

theorem complete_interleaved_example_is_well_formed : UnifiedPool.WellFormed finished := by
  apply arbitrary_interleaving_preserves_all_task_roots
  apply arbitrary_interleaving_preserves_all_task_roots
  apply arbitrary_interleaving_preserves_all_task_roots
  apply arbitrary_interleaving_preserves_all_task_roots
  exact initial_pool_is_well_formed

def sharedWrite : UnifiedPool.Pool := UnifiedPool.interleave encoding [
  (0, .captureHash 10 "x"), (1, .captureHash 10 "x"), (0, .writeCaptured 0 (.text "shared-write"))] initial

theorem intentional_shared_cell_writes_are_visible :
    (sharedWrite.tasks 0).captured = [0] ∧ (sharedWrite.tasks 1).captured = [0] ∧
    readHash sharedWrite.heap encoding.entries (sharedWrite.tasks 1).hashView 10 "x" = .text "shared-write" := by decide

def unsupportedEntry : UnifiedPool.Pool := executeAt encoding 0 (.enterArray 20 (.fromStart 0) (.text "invalid")) initial

theorem unsupported_entry_is_local_and_does_not_allocate :
    unsupportedEntry.next = initial.next ∧ unsupportedEntry.heap.cells 0 = initial.heap.cells 0 ∧
    (unsupportedEntry.tasks 0).blocked = true ∧ (unsupportedEntry.tasks 0).pending = [] ∧
    (unsupportedEntry.tasks 0).restored = [] ∧ (unsupportedEntry.tasks 1).blocked = false := by decide

theorem blocked_task_is_absorbing_but_peer_can_allocate :
    let result := UnifiedPool.interleave encoding [(0, .grow false 20 (.text "blocked")),
      (1, .grow false 20 (.text "peer"))] unsupportedEntry
    result.next = 2 ∧ result.heap.cells 1 = .text "peer" ∧
    shape encoding (snapshot result 0).machine 20 = [] ∧
    shape encoding (snapshot result 1).machine 20 = [1] := by decide

end PerlLocal.UnifiedPoolExamples
