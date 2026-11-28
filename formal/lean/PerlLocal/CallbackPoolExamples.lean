import PerlLocal.CallbackPool

/-! Closed first-order return environments: a cell retained only by a callback
continuation survives a peer allocation and is read through the CURRENT heap.
No arbitrary Lean closure root-completeness assumption is used by this witness. -/
namespace PerlLocal.CallbackPoolExamples
open Places AggregateViews MixedPaths CallbackPool

inductive Return where
  | read (location : Loc)
  deriving DecidableEq, Repr

inductive Code where
  | make
  | capture
  | callee (returnTo : Return)
  | returning (returnTo : Return)
  deriving DecidableEq, Repr

def continuationRoots : Return → List Loc
  | .read location => [location]

def roots : Roots Unit Unit Code where
  backend := fun _ => []
  request := fun _ => []
  code := fun code => match code with
    | .make | .capture => []
    | .callee next | .returning next => continuationRoots next

def encoding : MixedPaths.Encoding where
  entries := fun _ => [] -- no hash entries
  arrays := fun _ => [] -- one array, object 10

def make (context : EffectfulUnwind.Context Unit) : EffectfulUnwind.Context Unit :=
  { context with machine := MixedPaths.setShape encoding (MixedPaths.allocate (.text "held") context.machine) 10 [context.machine.core.next] }

def clear (context : EffectfulUnwind.Context Unit) : EffectfulUnwind.Context Unit :=
  { context with machine := MixedPaths.setShape encoding context.machine 10 [] }

def driver : EffectfulUnwind.Driver Unit Unit Unit Code String where
  start _ _ := .make
  tick code context := match code with
    | .make => { state := make context, events := [], result := .more .capture }
    | .capture => match shape encoding context.machine 10 with
      | [] => { state := context, events := [], result := .returned () }
      | location :: _ => { state := clear context, events := [], result := .more (.callee (.read location)) }
    | .callee next => { state := context, events := [], result := .more (.returning next) }
    | .returning (.read location) => {
        state := context
        events := [match context.machine.core.state.heap.cells location with
          | .text value => "read=" ++ value
          | _ => "wrong"]
        result := .returned () }

theorem closed_provider_satisfies_root_contract : Contract roots driver := by
  constructor
  · intro request context well requestBound
    simp [driver, roots, Bound]
  · intro code context well codeBound
    cases code with
    | make =>
        simp only [driver]
        have allocated := allocation_preserves_all_array_roots context.machine (.text "held") well.1
        have newShape : ShapeBound (context.machine.core.next + 1) [context.machine.core.next] := by
          intro location member
          simp only [List.mem_singleton] at member
          subst location
          exact Nat.lt_succ_self _
        have shaped := MixedPaths.setting_bounded_shape_preserves_allocation encoding _ 10 _ allocated newShape
        refine ⟨⟨shaped, well.2.1, by simp [make, roots, Bound]⟩, rfl, rfl, Nat.le_succ _, ?_, ?_⟩
        · intro next progress
          simp at progress
          subst next
          simp [roots, Bound]
        · intro location old unused
          simp [make, MixedPaths.setShape, MixedPaths.allocate, HashAllocation.allocate,
            HashScopes.setCell, Nat.ne_of_lt old]
    | capture =>
        cases selected : shape encoding context.machine 10 with
        | nil => simpa [driver, selected] using well
        | cons location rest =>
            simp only [driver, selected]
            have old := selected_shape_is_allocated encoding context.machine 10 well.1 location
              (by simp [selected])
            have cleared := MixedPaths.setting_bounded_shape_preserves_allocation encoding context.machine 10 [] well.1
              (by intro location member; cases member)
            refine ⟨⟨cleared, well.2.1, by simp [clear, roots, Bound]⟩, rfl, rfl, Nat.le_refl _, ?_, ?_⟩
            · intro next progress
              simp at progress
              subst next
              simpa [driver, selected, clear, MixedPaths.setShape, roots, continuationRoots, Bound] using old
            · intros; rfl
    | callee next =>
        refine ⟨well, rfl, rfl, Nat.le_refl _, ?_, ?_⟩
        · intro result progress
          simp [driver] at progress
          subst result
          exact codeBound
        · intros; rfl
    | returning next =>
        cases next with
        | read location =>
            refine ⟨well, rfl, rfl, Nat.le_refl _, ?_, ?_⟩
            · intro result progress; simp [driver] at progress
            · intros; rfl

abbrev Work := EffectfulUnwind.State Unit Unit Unit Code String
abbrev ExamplePool := CallbackPool.Pool Unit Unit Unit Code String

def initial : ExamplePool where
  heap := { entries := fun _ => .absent, cells := fun _ => .undef, arrays := fun _ => [] }
  next := 0
  baseArrays := fun _ => []
  tasks := fun task => { backend := (), cursor := .ready (if task = 0 then [.callback 7 ()] else []) }

theorem initial_pool_is_well_formed : PoolWell roots initial := by
  intro task
  constructor
  · constructor
    · constructor
      · constructor
        · intro place; trivial
        · intro key; simp [snapshot, initial, Views.get, HashAllocation.OverrideBound]
        · intro frame member; simp [snapshot, initial] at member
        · intro location member; simp [snapshot, initial] at member
      · intro object location member; simp [snapshot, initial] at member
      · intro key cells selected; simp [snapshot, initial, Views.get] at selected
    · exact ⟨rfl, by simp [roots, Bound, snapshot, initial]⟩
  · by_cases same : task = 0 <;>
      simp [CursorBound, FramesBound, FrameBound, roots, Bound, snapshot, initial, same]

def suspended : ExamplePool := CallbackPool.run encoding driver [.tick 0, .tick 0, .tick 0] initial

def afterPeer : ExamplePool := CallbackPool.allocateAt 1 (.text "peer") suspended

def final : ExamplePool := CallbackPool.run encoding driver [.tick 0, .tick 0] afterPeer

/-- Only semantic roots dereferenced by the ordinary runtime, not ghost logs. -/
def ordinary (pool : ExamplePool) := CallbackPool.ordinary pool

theorem suspended_cell_has_no_ordinary_task_root : ∀ task, ¬ UnifiedPool.Root (ordinary suspended) task 0 := by
  intro task root
  have peer : task ≠ 0 → suspended.tasks task = initial.tasks task := by
    intro distinct
    change (tickAt encoding driver 0 (tickAt encoding driver 0 (tickAt encoding driver 0 initial))).tasks task = _
    rw [callback_tick_keeps_peer_payload _ _ _ _ _ distinct,
      callback_tick_keeps_peer_payload _ _ _ _ _ distinct,
      callback_tick_keeps_peer_payload _ _ _ _ _ distinct]
  have hashView : (suspended.tasks task).hashView = .empty := by
    by_cases same : task = 0
    · subst task; rfl
    · rw [peer same]; rfl
  have captured : (suspended.tasks task).captured = [] := by
    by_cases same : task = 0
    · subst task; rfl
    · rw [peer same]; rfl
  have arrayShape : ∀ key cells, Views.get (suspended.tasks task).arrays key = some cells → cells = [] := by
    intro key cells selected
    by_cases same : task = 0
    · subst task
      change Views.get (Views.put .empty [] []) key = some cells at selected
      cases key with
      | nil => simpa [Views.get_put_here] using selected.symm
      | cons bit rest => cases bit <;> simp [Views.put, Views.get] at selected
    · rw [peer same] at selected
      change Views.get .empty key = some cells at selected
      simp [Views.get] at selected
  have pending : ((ordinary suspended).tasks task).pending = [] := by
    by_cases same : task = 0
    · subst task; rfl
    · simp only [ordinary, CallbackPool.ordinary]
      rw [peer same]
      simp [initial, EffectfulUnwind.pendingFrames, same, ordinaryFrames]
  cases root with
  | base place selected => change Entry.absent = .cell 0 at selected; cases selected
  | hashView key selected =>
      change Views.get (suspended.tasks task).hashView key = some (.cell 0) at selected
      simp [hashView, Views.get] at selected
  | baseArray object member => change 0 ∈ ([] : Shape) at member; cases member
  | arrayView key cells selected member =>
      have empty := arrayShape key cells selected
      subst cells; cases member
  | savedHash key member => simp [pending] at member
  | savedArray object selector member => simp [pending] at member
  | captured member => change 0 ∈ (suspended.tasks task).captured at member; simp [captured] at member

def retainedCode (pool : ExamplePool) : Option Code := match (pool.tasks 0).cursor with
  | .active _ _ _ code _ => some code
  | _ => none

theorem sole_capture_is_the_pending_return_environment :
    retainedCode suspended = some (.callee (.read 0)) ∧
    roots.code (.callee (.read 0)) = [0] ∧
    (suspended.tasks 0).captured = [] ∧ suspended.next = 1 := by decide

theorem peer_allocation_preserves_callback_only_cell :
    afterPeer.heap.cells 0 = .text "held" ∧ afterPeer.heap.cells 1 = .text "peer" ∧ afterPeer.next = 2 ∧
    retainedCode afterPeer = retainedCode suspended := by decide

def effects (pool : ExamplePool) : List String := (pool.tasks 0).trace.filterMap fun event => match event with
  | .effect value => some value | _ => none

theorem resumed_callback_reads_saved_identity_without_rolling_back_peer :
    effects final = ["read=held"] ∧ final.heap.cells 1 = .text "peer" ∧ final.next = 2 ∧
    (final.tasks 1).captured = [1] := by decide

theorem entire_execution_preserves_all_task_roots : PoolWell roots final := by
  exact interleaving_preserves_all_declared_roots encoding roots driver closed_provider_satisfies_root_contract
    [.tick 0, .tick 0] afterPeer
    (allocation_preserves_all_tasks roots 1 (.text "peer") suspended
      (interleaving_preserves_all_declared_roots encoding roots driver closed_provider_satisfies_root_contract
        [.tick 0, .tick 0, .tick 0] initial initial_pool_is_well_formed))

/-- Counterexample: committing a suspension-time heap loses the peer frontier
and its value while retaining a peer payload that still refers to that cell. -/
def stale : ExamplePool := CallbackPool.commit 0
  (EffectfulUnwind.run 2 encoding driver (snapshot suspended 0)) afterPeer

theorem stale_snapshot_commit_loses_peer_allocation :
    stale.next = 1 ∧ stale.heap.cells 1 = .undef ∧ (stale.tasks 1).captured = [1] := by decide

theorem stale_snapshot_commit_breaks_root_safety : ¬ PoolWell roots stale := by
  intro well
  have impossible := (well 1).1.1.core.captured 1 (by exact List.mem_cons_self)
  change 1 < 1 at impossible
  exact Nat.lt_irrefl 1 impossible

/-- An intentional shared write is visible on resume, rather than restoring
old cell contents. This perturbation is not an allocation-only peer action. -/
def patched (value : String) : ExamplePool := { afterPeer with heap := HashScopes.setCell afterPeer.heap 0 (.text value) }

theorem resume_reads_current_shared_contents (value : String) :
    effects (CallbackPool.run encoding driver [.tick 0, .tick 0] (patched value)) = ["read=" ++ value] := by rfl

theorem later_allocation_uses_the_advanced_frontier :
    (CallbackPool.allocateAt 0 (.text "later") final).next = 3 ∧
    (CallbackPool.allocateAt 0 (.text "later") final).heap.cells 1 = .text "peer" ∧
    (CallbackPool.allocateAt 0 (.text "later") final).heap.cells 2 = .text "later" := by decide

/-- The callee's own primitive state has no cell captures. Its return
continuation contains the entire code-root set, for every environment. -/
theorem return_environment_captures_survive_callee (next : Return) :
    roots.code (.callee next) = continuationRoots next ∧
    roots.code (.returning next) = continuationRoots next := by exact ⟨rfl, rfl⟩

def directReadRoots : Code → List Loc
  | .returning (.read location) => [location]
  | _ => []

theorem every_direct_code_read_is_declared (code : Code) (location : Loc)
    (read : location ∈ directReadRoots code) : location ∈ roots.code code := by
  cases code with
  | make => cases read
  | capture => cases read
  | callee next => cases read
  | returning next => cases next; exact read

theorem actual_return_dereferences_the_described_cell (context : EffectfulUnwind.Context Unit) (location : Loc) :
    (driver.tick (.returning (.read location)) context).events =
      [match context.machine.core.state.heap.cells location with
        | .text value => "read=" ++ value | _ => "wrong"] ∧
    location ∈ directReadRoots (.returning (.read location)) := by exact ⟨rfl, by simp [directReadRoots]⟩

theorem suspended_cell_is_a_declared_continuation_root : Root roots suspended 0 0 := by
  exact .activeCode 0 7 () (.callee (.read 0)) [] rfl (by simp [roots, continuationRoots])

/-- No pending callback request or ordinary cleanup frame captures the cell. -/
theorem pending_work_has_no_cell_captures (task : Nat) (frame : EffectfulUnwind.Frame Unit)
    (member : frame ∈ EffectfulUnwind.pendingFrames (suspended.tasks task).cursor) : frameRoots roots frame = [] := by
  by_cases same : task = 0
  · subst task
    change frame ∈ [.callback 7 ()] at member
    simp only [List.mem_singleton] at member
    subst frame; rfl
  · have peer : suspended.tasks task = initial.tasks task := by
      change (tickAt encoding driver 0 (tickAt encoding driver 0 (tickAt encoding driver 0 initial))).tasks task = _
      rw [callback_tick_keeps_peer_payload _ _ _ _ _ same,
        callback_tick_keeps_peer_payload _ _ _ _ _ same,
        callback_tick_keeps_peer_payload _ _ _ _ _ same]
    rw [peer] at member
    simp [initial, same, EffectfulUnwind.pendingFrames] at member

theorem detached_cell_has_no_peer_root (task : Nat) (root : Root roots suspended task 0) : task = 0 := by
  cases root with
  | ordinary root => exact False.elim (suspended_cell_has_no_ordinary_task_root task root)
  | backend member => cases member
  | pending frame member captured =>
      rw [pending_work_has_no_cell_captures task frame member] at captured
      cases captured
  | activeCode ticket occurrence request code older active member =>
      by_cases same : task = 0
      · exact same
      · have peer : suspended.tasks task = initial.tasks task := by
          change (tickAt encoding driver 0 (tickAt encoding driver 0 (tickAt encoding driver 0 initial))).tasks task = _
          rw [callback_tick_keeps_peer_payload _ _ _ _ _ same,
            callback_tick_keeps_peer_payload _ _ _ _ _ same,
            callback_tick_keeps_peer_payload _ _ _ _ _ same]
        rw [peer] at active
        simp [initial, same] at active

end PerlLocal.CallbackPoolExamples
