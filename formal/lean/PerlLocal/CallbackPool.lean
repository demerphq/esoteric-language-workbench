import PerlLocal.EffectfulUnwind
import PerlLocal.UnifiedPool

/-! Rooted effectful cleanup tasks over the current shared heap/frontier.
Root descriptors and provider safety are explicit contracts; arbitrary Lean
closures are not automatically traced. This is allocation safety, not GC. -/
namespace PerlLocal.CallbackPool
open Places AggregateViews MixedPaths

structure Roots (Backend Request Code : Type) where
  backend : Backend → List Loc
  request : Request → List Loc
  code : Code → List Loc

def Bound (next : Loc) (roots : List Loc) : Prop := ∀ location ∈ roots, location < next

theorem bound_monotone (small large : Loc) (roots : List Loc) (supply : small ≤ large)
    (bound : Bound small roots) : Bound large roots :=
  fun location member => Nat.lt_of_lt_of_le (bound location member) supply

def FrameBound (roots : Roots Backend Request Code) (next : Loc) : EffectfulUnwind.Frame Request → Prop
  | .ordinary frame => UnifiedScopes.FrameBound next frame
  | .callback _ request => Bound next (roots.request request)

def FramesBound (roots : Roots Backend Request Code) (next : Loc)
    (frames : List (EffectfulUnwind.Frame Request)) : Prop := ∀ frame ∈ frames, FrameBound roots next frame

def CursorBound (roots : Roots Backend Request Code) (next : Loc) : EffectfulUnwind.Cursor Request Code → Prop
  | .ready pending => FramesBound roots next pending
  | .active _ _ request code older =>
      Bound next (roots.request request) ∧ Bound next (roots.code code) ∧ FramesBound roots next older

def ContextWell (roots : Roots Backend Request Code) (context : EffectfulUnwind.Context Backend) : Prop :=
  MixedPaths.WellFormed context.machine ∧
  context.machine.core.state.scope.frames = [] ∧ Bound context.machine.core.next (roots.backend context.backend)

def WellFormed (roots : Roots Backend Request Code)
    (state : EffectfulUnwind.State Backend Request Reply Code Event) : Prop :=
  ContextWell roots state.context ∧ CursorBound roots state.context.machine.core.next state.cursor

theorem frame_bound_monotone (roots : Roots Backend Request Code) (small large : Loc)
    (frame : EffectfulUnwind.Frame Request) (supply : small ≤ large) (bound : FrameBound roots small frame) :
    FrameBound roots large frame := by
  cases frame with
  | ordinary frame => exact UnifiedScopes.frame_bound_monotone small large frame supply bound
  | callback occurrence request => exact bound_monotone small large _ supply bound

theorem frames_bound_monotone (roots : Roots Backend Request Code) (small large : Loc)
    (frames : List (EffectfulUnwind.Frame Request)) (supply : small ≤ large) (bound : FramesBound roots small frames) :
    FramesBound roots large frames := fun frame member => frame_bound_monotone roots small large frame supply (bound frame member)

theorem cursor_bound_monotone (roots : Roots Backend Request Code) (small large : Loc)
    (cursor : EffectfulUnwind.Cursor Request Code) (supply : small ≤ large) (bound : CursorBound roots small cursor) :
    CursorBound roots large cursor := by
  cases cursor with
  | ready pending => exact frames_bound_monotone roots small large pending supply bound
  | active ticket occurrence request code older => exact ⟨bound_monotone small large _ supply bound.1,
      bound_monotone small large _ supply bound.2.1, frames_bound_monotone roots small large _ supply bound.2.2⟩

/-- Old cells outside active code's declared access roots cannot be overwritten.
Fresh allocations may write at/above the input frontier. Read-root completeness
is a separate obligation, instantiated by closed first-order code in examples. -/
structure Contract (roots : Roots Backend Request Code)
    (driver : EffectfulUnwind.Driver Backend Request Reply Code Event) : Prop where
  start : ∀ request context, ContextWell roots context → Bound context.machine.core.next (roots.request request) →
    Bound context.machine.core.next (roots.code (driver.start request context))
  tick : ∀ code context, ContextWell roots context → Bound context.machine.core.next (roots.code code) →
    ContextWell roots (driver.tick code context).state ∧
    (driver.tick code context).state.machine.core.state.heap.entries = context.machine.core.state.heap.entries ∧
    (driver.tick code context).state.machine.baseArrays = context.machine.baseArrays ∧
    context.machine.core.next ≤ (driver.tick code context).state.machine.core.next ∧
    (∀ next, (driver.tick code context).result = .more next →
      Bound (driver.tick code context).state.machine.core.next (roots.code next)) ∧
    (∀ location, location < context.machine.core.next → location ∉ roots.code code →
      (driver.tick code context).state.machine.core.state.heap.cells location = context.machine.core.state.heap.cells location)

theorem restoration_keeps_bases (encoding : MixedPaths.Encoding) (frame : UnifiedScopes.Frame)
    (before after : MixedPaths.Machine) (restored : UnifiedScopes.restoreFrame encoding frame before = some after) :
    after.baseArrays = before.baseArrays := by
  cases frame with
  | hash key saved => simp [UnifiedScopes.restoreFrame] at restored; subst after; rfl
  | array object selector previous =>
      cases outcome : ArrayLocal.restore { selector, previous } (shape encoding before object) with
      | none => simp [UnifiedScopes.restoreFrame, outcome] at restored
      | some cells => simp [UnifiedScopes.restoreFrame, outcome] at restored; subst after; rfl

theorem step_preserves_callback_roots (encoding : MixedPaths.Encoding) (roots : Roots Backend Request Code)
    (driver : EffectfulUnwind.Driver Backend Request Reply Code Event) (safe : Contract roots driver)
    (state : EffectfulUnwind.State Backend Request Reply Code Event) (well : WellFormed roots state) :
    WellFormed roots (EffectfulUnwind.step encoding driver state) := by
  cases blocked : state.blocked with
  | true => simpa [EffectfulUnwind.step, blocked] using well
  | false =>
      cases cursor : state.cursor with
      | ready pending =>
          have pendingBound : FramesBound roots state.context.machine.core.next pending := by
            simpa [WellFormed, CursorBound, cursor] using well.2
          cases pending with
          | nil => simpa [EffectfulUnwind.step, blocked, cursor] using well
          | cons frame older =>
              have head := pendingBound frame (by simp)
              have tail : FramesBound roots state.context.machine.core.next older :=
                fun frame member => pendingBound frame (List.mem_cons_of_mem _ member)
              cases frame with
              | callback occurrence request =>
                  simp only [WellFormed, CursorBound, EffectfulUnwind.step, blocked, Bool.false_eq_true, ↓reduceIte, cursor]
                  exact ⟨well.1, head, safe.start request state.context well.1 head, tail⟩
              | ordinary frame =>
                  cases restored : UnifiedScopes.restoreFrame encoding frame state.context.machine with
                  | none => simpa [WellFormed, EffectfulUnwind.step, blocked, cursor, restored] using well
                  | some machine =>
                      have kept := UnifiedScopes.restoring_frame_keeps_heap_supply_and_legacy encoding frame _ _ restored
                      have machineWell := UnifiedScopes.restoring_frame_preserves_allocation encoding frame _ _ well.1.1 head restored
                      simp only [WellFormed, ContextWell, CursorBound, EffectfulUnwind.step, blocked, Bool.false_eq_true,
                        ↓reduceIte, cursor, restored]
                      exact ⟨⟨machineWell, kept.2.2.trans well.1.2.1, by simpa [kept.2.1] using well.1.2.2⟩,
                        by simpa [kept.2.1] using tail⟩
      | active ticket occurrence request code older =>
          have bounds : Bound state.context.machine.core.next (roots.request request) ∧
              Bound state.context.machine.core.next (roots.code code) ∧ FramesBound roots state.context.machine.core.next older := by
            simpa [WellFormed, CursorBound, cursor] using well.2
          have result := safe.tick code state.context well.1 bounds.2.1
          have tail := frames_bound_monotone roots _ _ older result.2.2.2.1 bounds.2.2
          cases outcome : (driver.tick code state.context).result with
          | more next =>
              exact ⟨by simpa [EffectfulUnwind.step, blocked, cursor, outcome] using result.1,
                by simpa [EffectfulUnwind.step, blocked, cursor, outcome, CursorBound] using
                  And.intro (bound_monotone _ _ _ result.2.2.2.1 bounds.1)
                    (And.intro (result.2.2.2.2.1 next outcome) tail)⟩
          | returned reply => exact ⟨by simpa [EffectfulUnwind.step, blocked, cursor, outcome] using result.1,
              by simpa [EffectfulUnwind.step, blocked, cursor, outcome, CursorBound] using tail⟩
          | raised error => exact ⟨by simpa [EffectfulUnwind.step, blocked, cursor, outcome] using result.1,
              by simpa [EffectfulUnwind.step, blocked, cursor, outcome, CursorBound] using tail⟩

theorem step_shared_properties (encoding : MixedPaths.Encoding) (roots : Roots Backend Request Code)
    (driver : EffectfulUnwind.Driver Backend Request Reply Code Event) (safe : Contract roots driver)
    (state : EffectfulUnwind.State Backend Request Reply Code Event) (well : WellFormed roots state) :
    (EffectfulUnwind.step encoding driver state).context.machine.core.state.heap.entries = state.context.machine.core.state.heap.entries ∧
    (EffectfulUnwind.step encoding driver state).context.machine.baseArrays = state.context.machine.baseArrays ∧
    state.context.machine.core.next ≤ (EffectfulUnwind.step encoding driver state).context.machine.core.next := by
  cases blocked : state.blocked with
  | true => simp [EffectfulUnwind.step, blocked]
  | false =>
      cases cursor : state.cursor with
      | ready pending =>
          cases pending with
          | nil => simp [EffectfulUnwind.step, blocked, cursor]
          | cons frame older =>
              cases frame with
              | callback occurrence request => simp [EffectfulUnwind.step, blocked, cursor]
              | ordinary frame =>
                  cases restored : UnifiedScopes.restoreFrame encoding frame state.context.machine with
                  | none => simp [EffectfulUnwind.step, blocked, cursor, restored]
                  | some machine =>
                      have kept := UnifiedScopes.restoring_frame_keeps_heap_supply_and_legacy encoding frame _ _ restored
                      simpa [EffectfulUnwind.step, blocked, cursor, restored] using
                        And.intro (congrArg Heap.entries kept.1)
                          (And.intro (restoration_keeps_bases encoding frame _ _ restored) (Nat.le_of_eq kept.2.1.symm))
      | active ticket occurrence request code older =>
          have codeBound : Bound state.context.machine.core.next (roots.code code) := by
            exact (show Bound state.context.machine.core.next (roots.request request) ∧ Bound state.context.machine.core.next (roots.code code) ∧ FramesBound roots state.context.machine.core.next older from (by simpa [CursorBound, cursor] using well.2)).2.1
          have result := safe.tick code state.context well.1 codeBound
          cases outcome : (driver.tick code state.context).result <;>
            simpa [EffectfulUnwind.step, blocked, cursor, outcome] using
              And.intro result.2.1 (And.intro result.2.2.1 result.2.2.2.1)

/-- A task payload has no private heap/frontier snapshot. Historical traces
and completions are ghost observations, not roots dereferenced by this engine. -/
structure Task (Backend Request Reply Code Event : Type) where
  hashView : View := .empty
  arrays : ArrayView := .empty
  captured : List Loc := []
  backend : Backend
  cursor : EffectfulUnwind.Cursor Request Code
  completed : List (EffectfulUnwind.Frame Request × EffectfulUnwind.Completion Reply) := []
  trace : List (Callbacks.Trace (Nat × Request) Reply String Event) := []
  nextTicket : Nat := 0
  reason : UnifiedScopes.Reason := .normal
  blocked : Bool := false

structure Pool (Backend Request Reply Code Event : Type) where
  heap : Heap
  next : Loc
  baseArrays : ObjectId → Shape
  tasks : Nat → Task Backend Request Reply Code Event
  selected : Nat := 0

def snapshot (pool : Pool Backend Request Reply Code Event) (task : Nat) :
    EffectfulUnwind.State Backend Request Reply Code Event where
  context := {
    machine := {
      core := {
        state := { heap := pool.heap, scope := { view := (pool.tasks task).hashView } }
        next := pool.next
        captured := (pool.tasks task).captured }
      baseArrays := pool.baseArrays
      arrays := (pool.tasks task).arrays }
    backend := (pool.tasks task).backend }
  cursor := (pool.tasks task).cursor
  completed := (pool.tasks task).completed
  trace := (pool.tasks task).trace
  nextTicket := (pool.tasks task).nextTicket
  reason := (pool.tasks task).reason
  blocked := (pool.tasks task).blocked

def payload (state : EffectfulUnwind.State Backend Request Reply Code Event) : Task Backend Request Reply Code Event where
  hashView := state.context.machine.core.state.scope.view
  arrays := state.context.machine.arrays
  captured := state.context.machine.core.captured
  backend := state.context.backend
  cursor := state.cursor
  completed := state.completed
  trace := state.trace
  nextTicket := state.nextTicket
  reason := state.reason
  blocked := state.blocked

def commit (task : Nat) (state : EffectfulUnwind.State Backend Request Reply Code Event)
    (pool : Pool Backend Request Reply Code Event) : Pool Backend Request Reply Code Event :=
  { pool with heap := state.context.machine.core.state.heap, next := state.context.machine.core.next, tasks := fun query => if query = task then payload state else pool.tasks query }

def PoolWell (roots : Roots Backend Request Code) (pool : Pool Backend Request Reply Code Event) : Prop :=
  ∀ task, WellFormed roots (snapshot pool task)

theorem snapshot_committed_task (pool : Pool Backend Request Reply Code Event) (task : Nat)
    (state : EffectfulUnwind.State Backend Request Reply Code Event)
    (legacy : state.context.machine.core.state.scope.frames = [])
    (bases : state.context.machine.baseArrays = pool.baseArrays) :
    snapshot (commit task state pool) task = state := by
  cases state with
  | mk context cursor completed trace nextTicket reason blocked =>
      cases context with
      | mk machine backend =>
          cases machine with
          | mk core baseArrays arrays =>
              cases core with
              | mk state next captured =>
                  cases state with
                  | mk heap scope =>
                      cases scope with
                      | mk view frames =>
                          simp only at legacy bases
                          subst frames; subst baseArrays
                          simp [snapshot, commit, payload]

theorem commit_preserves_all_task_roots (roots : Roots Backend Request Code)
    (pool : Pool Backend Request Reply Code Event) (task : Nat)
    (state : EffectfulUnwind.State Backend Request Reply Code Event) (well : PoolWell roots pool)
    (current : WellFormed roots state)
    (entries : state.context.machine.core.state.heap.entries = pool.heap.entries)
    (bases : state.context.machine.baseArrays = pool.baseArrays) (supply : pool.next ≤ state.context.machine.core.next) :
    PoolWell roots (commit task state pool) := by
  intro query
  by_cases same : query = task
  · subst query
    rw [snapshot_committed_task pool task state current.1.2.1 bases]
    exact current
  · have before := well query
    simp only [snapshot, commit, ite_eq_right same]
    constructor
    · constructor
      · constructor
        · constructor
          · intro place
            change HashAllocation.EntryBound state.context.machine.core.next (state.context.machine.core.state.heap.entries place)
            rw [entries]
            exact HashAllocation.entry_bound_monotone _ _ _ supply (before.1.1.core.base place)
          · intro key
            exact HashAllocation.override_bound_monotone _ _ _ supply (before.1.1.core.view key)
          · intro frame member; simp at member
          · intro location member
            exact Nat.lt_of_lt_of_le (before.1.1.core.captured location member) supply
        · intro object
          exact shape_bound_monotone _ _ _ supply (before.1.1.base object)
        · intro key cells found
          exact shape_bound_monotone _ _ _ supply (before.1.1.views key cells found)
      · exact ⟨rfl, bound_monotone _ _ _ supply before.1.2.2⟩
    · exact cursor_bound_monotone roots _ _ _ supply before.2

def tickAt (encoding : MixedPaths.Encoding) (driver : EffectfulUnwind.Driver Backend Request Reply Code Event)
    (task : Nat) (pool : Pool Backend Request Reply Code Event) : Pool Backend Request Reply Code Event :=
  commit task (EffectfulUnwind.step encoding driver (snapshot pool task)) pool

theorem callback_tick_preserves_all_tasks (encoding : MixedPaths.Encoding) (roots : Roots Backend Request Code)
    (driver : EffectfulUnwind.Driver Backend Request Reply Code Event) (safe : Contract roots driver)
    (task : Nat) (pool : Pool Backend Request Reply Code Event) (well : PoolWell roots pool) :
    PoolWell roots (tickAt encoding driver task pool) := by
  have current := step_preserves_callback_roots encoding roots driver safe (snapshot pool task) (well task)
  have shared := step_shared_properties encoding roots driver safe (snapshot pool task) (well task)
  exact commit_preserves_all_task_roots roots pool task _ well current shared.1 shared.2.1 shared.2.2

/-- Allocate on the current shared frontier and retain the result in this task.
This is a testable heap primitive, not simultaneous execution within one task. -/
def allocate (value : Datum) (state : EffectfulUnwind.State Backend Request Reply Code Event) :
    EffectfulUnwind.State Backend Request Reply Code Event :=
  let machine := MixedPaths.allocate value state.context.machine
  { state with context := { state.context with machine := { machine with
      core := { machine.core with captured := state.context.machine.core.next :: machine.core.captured } } } }

theorem allocation_preserves_callback_roots (roots : Roots Backend Request Code) (value : Datum)
    (state : EffectfulUnwind.State Backend Request Reply Code Event) (well : WellFormed roots state) :
    WellFormed roots (allocate value state) := by
  have machineWell := MixedPaths.allocation_preserves_all_array_roots state.context.machine value well.1.1
  constructor
  · constructor
    · constructor
      · constructor
        · exact machineWell.core.base
        · exact machineWell.core.view
        · exact machineWell.core.saved
        · intro location member
          simp only [allocate, List.mem_cons] at member
          rcases member with same | member
          · subst location; exact Nat.lt_succ_self _
          · exact machineWell.core.captured location member
      · exact machineWell.base
      · exact machineWell.views
    · exact ⟨well.1.2.1, bound_monotone _ _ _ (Nat.le_succ _) well.1.2.2⟩
  · exact cursor_bound_monotone roots _ _ _ (Nat.le_succ _) well.2

def allocateAt (task : Nat) (value : Datum) (pool : Pool Backend Request Reply Code Event) :
    Pool Backend Request Reply Code Event := commit task (allocate value (snapshot pool task)) pool

theorem allocation_preserves_all_tasks (roots : Roots Backend Request Code) (task : Nat) (value : Datum)
    (pool : Pool Backend Request Reply Code Event) (well : PoolWell roots pool) : PoolWell roots (allocateAt task value pool) :=
  commit_preserves_all_task_roots roots pool task _ well
    (allocation_preserves_callback_roots roots value (snapshot pool task) (well task)) rfl rfl (Nat.le_succ _)

theorem fresh_allocation_preserves_every_older_cell (task : Nat) (value : Datum)
    (pool : Pool Backend Request Reply Code Event) (location : Loc) (old : location < pool.next) :
    (allocateAt task value pool).heap.cells location = pool.heap.cells location := by
  simp [allocateAt, allocate, commit, snapshot, MixedPaths.allocate, HashAllocation.allocate,
    HashScopes.setCell, Nat.ne_of_lt old]

inductive Action where
  | tick (task : Nat)
  | allocate (task : Nat) (value : Datum)

def act (encoding : MixedPaths.Encoding) (driver : EffectfulUnwind.Driver Backend Request Reply Code Event)
    (action : Action) (pool : Pool Backend Request Reply Code Event) : Pool Backend Request Reply Code Event :=
  match action with
  | .tick task => tickAt encoding driver task pool
  | .allocate task value => allocateAt task value pool

def run : MixedPaths.Encoding → EffectfulUnwind.Driver Backend Request Reply Code Event → List Action →
    Pool Backend Request Reply Code Event → Pool Backend Request Reply Code Event
  | _, _, [], pool => pool
  | encoding, driver, action :: rest, pool => run encoding driver rest (act encoding driver action pool)

theorem interleaving_preserves_all_declared_roots (encoding : MixedPaths.Encoding) (roots : Roots Backend Request Code)
    (driver : EffectfulUnwind.Driver Backend Request Reply Code Event) (safe : Contract roots driver)
    (schedule : List Action) (pool : Pool Backend Request Reply Code Event) (well : PoolWell roots pool) :
    PoolWell roots (run encoding driver schedule pool) := by
  induction schedule generalizing pool with
  | nil => exact well
  | cons action rest ih =>
      apply ih
      cases action with
      | tick task => exact callback_tick_preserves_all_tasks encoding roots driver safe task pool well
      | allocate task value => exact allocation_preserves_all_tasks roots task value pool well

theorem callback_tick_keeps_peer_payload (encoding : MixedPaths.Encoding)
    (driver : EffectfulUnwind.Driver Backend Request Reply Code Event)
    (pool : Pool Backend Request Reply Code Event) (task peer : Nat) (distinct : peer ≠ task) :
    (tickAt encoding driver task pool).tasks peer = pool.tasks peer := by
  simp [tickAt, commit, distinct]

def ordinaryFrames (frames : List (EffectfulUnwind.Frame Request)) : List UnifiedScopes.Frame :=
  frames.filterMap fun frame => match frame with
    | .ordinary frame => some frame
    | .callback _ _ => none

def ordinary (pool : Pool Backend Request Reply Code Event) : UnifiedPool.Pool where
  heap := pool.heap
  next := pool.next
  baseArrays := pool.baseArrays
  tasks := fun task => { hashView := (pool.tasks task).hashView, arrays := (pool.tasks task).arrays, captured := (pool.tasks task).captured, pending := ordinaryFrames (EffectfulUnwind.pendingFrames (pool.tasks task).cursor) }

def frameRoots (roots : Roots Backend Request Code) : EffectfulUnwind.Frame Request → List Loc
  | .ordinary (.hash _ (some (.cell location))) => [location]
  | .ordinary (.array _ _ location) => [location]
  | .ordinary _ => []
  | .callback _ request => roots.request request

theorem bounded_frame_roots (roots : Roots Backend Request Code) (next : Loc)
    (frame : EffectfulUnwind.Frame Request) (bound : FrameBound roots next frame) : Bound next (frameRoots roots frame) := by
  cases frame with
  | callback occurrence request => exact bound
  | ordinary frame =>
      cases frame with
      | array object selector location => simpa [Bound, frameRoots, FrameBound, UnifiedScopes.FrameBound, HashAllocation.OverrideBound, HashAllocation.EntryBound] using bound
      | hash key saved =>
          cases saved with
          | none => simp [Bound, frameRoots]
          | some entry =>
              cases entry with
              | absent => simp [Bound, frameRoots]
              | object object => simp [Bound, frameRoots]
              | cell location => simpa [Bound, frameRoots, FrameBound, UnifiedScopes.FrameBound, HashAllocation.OverrideBound, HashAllocation.EntryBound] using bound

theorem pending_frames_are_bounded (roots : Roots Backend Request Code) (next : Loc)
    (cursor : EffectfulUnwind.Cursor Request Code) (bound : CursorBound roots next cursor) :
    FramesBound roots next (EffectfulUnwind.pendingFrames cursor) := by
  cases cursor with
  | ready pending => exact bound
  | active ticket occurrence request code older =>
      intro frame member
      simp only [EffectfulUnwind.pendingFrames, List.mem_cons] at member
      rcases member with same | member
      · subst frame; exact bound.1
      · exact bound.2.2 frame member

theorem ordinary_projection_is_well_formed (roots : Roots Backend Request Code)
    (pool : Pool Backend Request Reply Code Event) (well : PoolWell roots pool) : UnifiedPool.WellFormed (ordinary pool) := by
  intro task
  refine ⟨(well task).1.1, rfl, ?_⟩
  intro frame member
  change frame ∈ ordinaryFrames (EffectfulUnwind.pendingFrames (pool.tasks task).cursor) at member
  obtain ⟨original, inPending, selected⟩ := List.mem_filterMap.mp member
  have bounded := pending_frames_are_bounded roots pool.next (pool.tasks task).cursor (well task).2 original inPending
  cases original with
  | callback occurrence request => simp at selected
  | ordinary saved =>
      simp only at selected
      cases selected
      exact bounded

/-- Declared semantic cell roots, excluding ghost traces/completions. For
higher-order callbacks, completeness of the descriptor remains an obligation. -/
inductive Root (roots : Roots Backend Request Code) (pool : Pool Backend Request Reply Code Event)
    (task : Nat) (location : Loc) : Prop where
  | ordinary : UnifiedPool.Root (ordinary pool) task location → Root roots pool task location
  | backend : location ∈ roots.backend (pool.tasks task).backend → Root roots pool task location
  | pending (frame : EffectfulUnwind.Frame Request) :
      frame ∈ EffectfulUnwind.pendingFrames (pool.tasks task).cursor →
      location ∈ frameRoots roots frame → Root roots pool task location
  | activeCode (ticket occurrence : Nat) (request : Request) (code : Code) (older : List (EffectfulUnwind.Frame Request)) :
      (pool.tasks task).cursor = .active ticket occurrence request code older →
      location ∈ roots.code code → Root roots pool task location

theorem every_declared_root_precedes_frontier (roots : Roots Backend Request Code)
    (pool : Pool Backend Request Reply Code Event) (well : PoolWell roots pool)
    (task : Nat) (location : Loc) (root : Root roots pool task location) : location < pool.next := by
  have current := well task
  cases root with
  | ordinary root =>
      exact UnifiedPool.every_runtime_root_precedes_shared_frontier (ordinary pool)
        (ordinary_projection_is_well_formed roots pool well) task location root
  | backend member => exact current.1.2.2 location member
  | pending frame member captured =>
      exact bounded_frame_roots roots pool.next frame
        (pending_frames_are_bounded roots pool.next (pool.tasks task).cursor current.2 frame member) location captured
  | activeCode ticket occurrence request code older active member =>
      have bounds : Bound pool.next (roots.request request) ∧ Bound pool.next (roots.code code) ∧ FramesBound roots pool.next older := by
        simpa [snapshot, CursorBound, active] using current.2
      exact bounds.2.1 location member

theorem peer_allocation_cannot_overwrite_declared_root (roots : Roots Backend Request Code)
    (pool : Pool Backend Request Reply Code Event) (well : PoolWell roots pool)
    (task peer : Nat) (value : Datum) (location : Loc) (root : Root roots pool peer location) :
    (allocateAt task value pool).heap.cells location = pool.heap.cells location :=
  fresh_allocation_preserves_every_older_cell task value pool location
    (every_declared_root_precedes_frontier roots pool well peer location root)

def activeRoots (roots : Roots Backend Request Code) : EffectfulUnwind.Cursor Request Code → List Loc
  | .ready _ => []
  | .active _ _ _ code _ => roots.code code

theorem callback_tick_preserves_unlisted_old_cells (encoding : MixedPaths.Encoding)
    (roots : Roots Backend Request Code) (driver : EffectfulUnwind.Driver Backend Request Reply Code Event)
    (safe : Contract roots driver) (pool : Pool Backend Request Reply Code Event) (well : PoolWell roots pool)
    (task : Nat) (location : Loc) (old : location < pool.next)
    (unlisted : location ∉ activeRoots roots (pool.tasks task).cursor) :
    (tickAt encoding driver task pool).heap.cells location = pool.heap.cells location := by
  let state := snapshot pool task
  change (EffectfulUnwind.step encoding driver state).context.machine.core.state.heap.cells location = state.context.machine.core.state.heap.cells location
  cases blocked : state.blocked with
  | true => simp [EffectfulUnwind.step, blocked]
  | false =>
      cases cursor : state.cursor with
      | ready pending =>
          cases pending with
          | nil => simp [EffectfulUnwind.step, blocked, cursor]
          | cons frame older =>
              cases frame with
              | callback occurrence request => simp [EffectfulUnwind.step, blocked, cursor]
              | ordinary frame =>
                  cases restored : UnifiedScopes.restoreFrame encoding frame state.context.machine with
                  | none => simp [EffectfulUnwind.step, blocked, cursor, restored]
                  | some machine =>
                      have kept := UnifiedScopes.restoring_frame_keeps_heap_supply_and_legacy encoding frame _ _ restored
                      simpa [EffectfulUnwind.step, blocked, cursor, restored] using congrArg (fun heap => heap.cells location) kept.1
      | active ticket occurrence request code older =>
          have bounded : CursorBound roots pool.next state.cursor := (well task).2
          rw [cursor] at bounded
          have notListed : location ∉ roots.code code := by
            change location ∉ activeRoots roots state.cursor at unlisted
            simpa [activeRoots, cursor] using unlisted
          have preserved := (safe.tick code state.context (well task).1 bounded.2.1).2.2.2.2.2 location old notListed
          cases outcome : (driver.tick code state.context).result <;>
            simpa [EffectfulUnwind.step, blocked, cursor, outcome] using preserved

end PerlLocal.CallbackPool
