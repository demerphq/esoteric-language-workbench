import PerlLocal.ScalarFinalizationFrames

/-! Publish the parent's actual scalar store before dispatching its old ARRAY
edge. The child starts with the same runtime sidecars and framed inventory. -/
namespace PerlLocal.ScalarFinalizationDispatch
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeFinalizationOwnership ScalarFinalizationFrames

def publishedUndef (parent : Parent size) (runtime : Runtime size) : Runtime size :=
  { runtime with memory := { runtime.memory with cells := runtime.memory.cells.set parent.target (some .undef) } }

def clearChild (cfg : Config) (parent : Parent size) (runtime : Runtime size) : Option (Runtime size) := do
  if runtime.active.isSome ∨ parent.task ≠ runtime.memory.selected ∨ writable runtime parent.target = false then none else
    let old ← CellOwners.lookup runtime.memory.cells parent.target
    dispatch cfg old (publishedUndef parent runtime)

/-- Save the instruction after the store once. The existing start consumes
the child's registration marker; no new runtime or ticket allocator is made. -/
def startChild (cfg : Config) (parent : Parent size) (older : List (Parent size))
    (runtime : Runtime size) (code : List MixedLifetimeCallbackCursor.Instruction) : Option (Nested size) := do
  let runtime ← clearChild cfg parent runtime
  let child ← MixedLifetimeCallbackCursor.start runtime code
  some { parents := { parent with next := parent.next + 1 } :: older, child }

inductive StoreResult (size : Nat) where
  | parent (saved : Parent size) (older : List (Parent size)) (runtime : Runtime size)
  | child (nested : Nested size)
  | done (runtime : Runtime size)

/-- The parent opcode preserves the completed store even when another owner
prevents child dispatch. startChild alone is only a child-entry helper. -/
def stepParentStore (cfg : Config) (parent : Parent size) (older : List (Parent size))
    (runtime : Runtime size) (code : List MixedLifetimeCallbackCursor.Instruction) : Option (StoreResult size) := do
  let runtime ← clearChild cfg parent runtime
  let saved := { parent with next := parent.next + 1 }
  if runtime.active.isSome then
    let child ← MixedLifetimeCallbackCursor.start runtime code
    some (.child { parents := saved :: older,child })
  else some (.parent saved older runtime)

theorem a_store_without_dispatch_keeps_the_updated_runtime_and_advances_parent (cfg : Config)
    (parent : Parent size) (older : List (Parent size)) (before after : Runtime size)
    (code : List MixedLifetimeCallbackCursor.Instruction)
    (stored : clearChild cfg parent before = some after) (inactive : after.active.isSome = false) :
    stepParentStore cfg parent older before code =
      some (.parent { parent with next := parent.next + 1 } older after) := by
  simp only [stepParentStore,Bind.bind,stored,Option.bind_some,inactive,Bool.false_eq_true,↓reduceIte]

/-- Consume the completed child control and retain its updated shared runtime.
The resulting parent state cannot take this transition a second time. -/
def resumeParent : StoreResult size → Option (StoreResult size)
  | .child nested =>
      if nested.child.done ∧ nested.child.runtime.active.isSome = false then
        match nested.parents with
        | parent :: older => some (.parent parent older nested.child.runtime)
        | [] => none
      else none
  | _ => none

/-- This first parent program is `clear child; return`, with one scalar lease.
Only an already-cleared scalar can retire through this bounded epilogue. -/
def finishParent (cfg : Config) : StoreResult size → Option (StoreResult size)
  | .parent parent [] runtime => do
      if parent.next = 1 ∧ runtime.active.isSome = false then
        let .undef ← CellOwners.lookup runtime.memory.cells parent.target | none
        let released ← dropCell cfg parent.target runtime
        some (.done released)
      else none
  | _ => none

def step (cfg : Config) (code : List MixedLifetimeCallbackCursor.Instruction) : StoreResult size → Option (StoreResult size)
  | .parent parent older runtime =>
      if parent.next = 0 then stepParentStore cfg parent older runtime code
      else finishParent cfg (.parent parent older runtime)
  | .child nested =>
      if nested.child.done then resumeParent (.child nested)
      else (MixedLifetimeCallbackCursor.tick cfg nested.child).map fun child => .child { nested with child }
  | .done _ => none

def run (cfg : Config) (code : List MixedLifetimeCallbackCursor.Instruction) : Nat → StoreResult size → Option (StoreResult size)
  | 0, state => some state
  | fuel + 1, state => (step cfg code state).bind (run cfg code fuel)

theorem parent_resumption_consumes_the_child_control_once (nested : Nested size)
    (parent : Parent size) (older : List (Parent size)) (completed : nested.child.done = true)
    (inactive : nested.child.runtime.active.isSome = false) (saved : nested.parents = parent :: older) :
    resumeParent (.child nested) = some (.parent parent older nested.child.runtime) ∧
      resumeParent (.parent parent older nested.child.runtime) = none := by
  simp only [resumeParent,completed,inactive,and_self,↓reduceIte,saved]

theorem completed_scalar_programs_cannot_execute_again (cfg : Config)
    (code : List MixedLifetimeCallbackCursor.Instruction) (runtime : Runtime size) :
    step cfg code (.done runtime) = none := rfl

theorem active_child_prevents_replaying_the_parent_store (cfg : Config) (parent : Parent size)
    (runtime : Runtime size) (active : runtime.active.isSome = true) : clearChild cfg parent runtime = none := by
  simp only [clearChild,active,true_or,↓reduceIte]

theorem actual_child_start_saves_the_instruction_after_the_store (cfg : Config)
    (parent : Parent size) (older : List (Parent size)) (runtime : Runtime size)
    (code : List MixedLifetimeCallbackCursor.Instruction) (nested : Nested size)
    (completed : startChild cfg parent older runtime code = some nested) :
    nested.parents = { parent with next := parent.next + 1 } :: older ∧
      ancestorRoots nested.parents = ancestorRoots (parent :: older) := by
  simp only [startChild,Bind.bind,Option.bind_eq_some_iff] at completed
  rcases completed with ⟨after,stored,child,started,same⟩
  cases same
  exact ⟨rfl,rfl⟩

theorem publishing_parent_undef_removes_exactly_one_child_owner (cfg : Config)
    (parent : Parent size) (runtime : Runtime size)
    (loaded : CellOwners.lookup runtime.memory.cells parent.target = some (.strong cfg.target)) :
    MixedLifetime.owners cfg (publishedUndef parent runtime).memory + 1 = MixedLifetime.owners cfg runtime.memory := by
  have delta := CellOwners.replacing_cell_changes_only_its_value_ownership runtime.memory.cells parent.target
    (.strong cfg.target) (some .undef) cfg.target loaded
  simp only [CellOwners.entryOwns,WeakSlots.owns,↓reduceIte,Nat.add_zero] at delta
  change CellOwners.cellCount cfg.target runtime.memory.cells =
    CellOwners.cellCount cfg.target (runtime.memory.cells.set parent.target (some .undef)) + 1 at delta
  unfold MixedLifetime.owners
  change CellOwners.cellCount cfg.target (runtime.memory.cells.set parent.target (some .undef)) +
    ViewLifetime.total (fun who => (runtime.memory.tasks who).frameOwners + WeakSlots.count cfg.target (runtime.memory.tasks who).copies) + 1 =
    CellOwners.cellCount cfg.target runtime.memory.cells +
      ViewLifetime.total (fun who => (runtime.memory.tasks who).frameOwners + WeakSlots.count cfg.target (runtime.memory.tasks who).copies)
  omega

theorem actual_child_entry_restores_ancestor_relative_ownership (cfg : Config)
    (parent : Parent size) (older : List (Parent size)) (before after : Runtime size)
    (ownership : FramedOwnership cfg (ancestorRoots (parent :: older)) before)
    (inactive : before.active = none) (caller : parent.task = before.memory.selected)
    (writeable : writable before parent.target = true)
    (invocation : before.invocation = none) (arguments : before.arguments = []) (frames : before.argumentFrames = [])
    (loaded : CellOwners.lookup before.memory.cells parent.target = some (.strong cfg.target))
    (entered : after.active.isSome = true) (completed : clearChild cfg parent before = some after) :
    FramedOwnership cfg (ancestorRoots (parent :: older)) after := by
  let staged := publishedUndef parent before
  have dispatched : dispatch cfg (.strong cfg.target) staged = some after := by
    simpa only [clearChild,inactive,Option.isSome_none,Bool.false_eq_true,caller,ne_eq,not_true_eq_false,
      writeable,Bool.true_eq_false,false_or,or_self,↓reduceIte,Bind.bind,loaded,Option.bind_some] using completed
  have initialInactive : staged.active.isSome = false := by change before.active.isSome = false; rw [inactive]; rfl
  rcases (callback_entry_requires_an_actual_last_owner_decrement cfg staged after cfg.target initialInactive entered dispatched).2.2 with
    ⟨counter,released,began⟩
  let consumed : Runtime size := { staged with memory := { staged.memory with objects := counter } }
  have counterDelta := OwnershipCounters.successful_release_decrements_exactly_one_count
    TargetLifetime.encoding staged.memory.objects counter () true released
  have one : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = 1 := by
    exact (counterDelta.2.2).mp rfl
  have zero : OwnershipCounters.get TargetLifetime.encoding counter () = 0 := by
    have delta := counterDelta.2.1 ()
    simp only [↓reduceIte] at delta
    change OwnershipCounters.get TargetLifetime.encoding counter () + 1 =
      OwnershipCounters.get TargetLifetime.encoding before.memory.objects () at delta
    omega
  have ownerDelta := publishing_parent_undef_removes_exactly_one_child_owner cfg parent before loaded
  have noneLeft : MixedLifetime.owners cfg consumed.memory = 0 := by
    change MixedLifetime.owners cfg staged.memory = 0
    have counted := ownership.objects
    change MixedLifetime.owners cfg staged.memory + 1 = MixedLifetime.owners cfg before.memory at ownerDelta
    omega
  have sameRoots : MixedLifetimeFinalization.roots consumed = MixedLifetimeFinalization.roots before := by
    apply MixedLifetimeCallbackPreservation.task_and_canonical_inventory_determine_extended_roots before consumed.memory rfl rfl
  have coherent : CellArenaLaws.Coherent cfg.keys consumed.memory.cells consumed.memory.holders :=
    CellArenaLaws.occupied_replacement_keeps_scalar_occupancy cfg.keys before.memory.cells before.memory.holders
      parent.target (.strong cfg.target) .undef ownership.occupied loaded
  have alive : consumed.memory.registry cfg.target = true := by
    change before.memory.registry cfg.target = true
    rw [ownership.live]
    apply decide_eq_true
    exact Or.inl (by rw [← ownership.objects,one]; decide)
  have canonical : consumed.memory.canonical.isSome = true := ownership.canonical.trans alive
  apply framed_final_owner_callback_entry_restores_exact_ownership cfg (ancestorRoots (parent :: older)) consumed after
    coherent _ noneLeft zero alive canonical invocation arguments frames began
  intro cell
  change OwnershipCounters.get cfg.keys before.memory.holders cell = _
  rw [sameRoots]
  exact ownership.counted cell

end PerlLocal.ScalarFinalizationDispatch
