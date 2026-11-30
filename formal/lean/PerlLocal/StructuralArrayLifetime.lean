import PerlLocal.FramedFinalizationHandoff

/-! One retained outer ARRAY has one authoritative current sequence. Its cells
and saved frames share the existing arena with a tracked ARRAY child. Removed
holders move into an explicit cleanup queue before actual native release.
The callback mode stores that same context and the existing VM cursor once.
Peer visibility and outer ARRAY lifetime are outside this bounded adapter. -/
namespace PerlLocal.StructuralArrayLifetime
open MixedLifetime MixedLifetimeFinalization MixedLifetimeCallbackCursor

structure Config where
  outer : WeakSlots.Handle
  child : MixedLifetime.Config
  callback : List Instruction := [.observe,.clear,.finish]

structure Context where
  object : WeakSlots.Handle
  cells : List (Option Nat)
  pending : List MixedLifetime.Frame := []
  releases : List Nat := []
  aliases : Nat := 1
  scalarObserver : Option Nat := none

/-- Proof projection only. Aliases to the retained outer object do not create
another positional inventory. Cleanup queues are real continuation holders. -/
def Context.roots (context : Context) : List Nat :=
  context.cells.filterMap id ++ context.pending.map MixedLifetime.Frame.cell ++ context.releases

structure State (size : Nat := 1) where
  context : Context
  runtime : Runtime size

inductive Execution (size : Nat := 1) where
  | ready (state : State size)
  | callback (context : Context) (cursor : Cursor size)

variable {size : Nat}

def Execution.quiescent : Execution size → Option (State size)
  | .ready state => if state.runtime.active.isSome ∨ state.context.releases ≠ [] then none else some state
  | .callback _ _ => none

def enterRuntime (cfg : Config) (context : Context) (runtime : Runtime size) : Option (Execution size) := do
  if runtime.active.isSome then
    let cursor ← MixedLifetimeCallbackCursor.start runtime cfg.callback
    some (.callback context cursor)
  else some (.ready { context,runtime })

/-- Process one queued holder or one existing child instruction. The queue tail
and current outer shape remain owned while a child callback is suspended. -/
def step (cfg : Config) : Execution size → Option (Execution size)
  | .ready state =>
      match state.context.releases with
      | [] => none
      | cell :: rest => do
          let context := { state.context with releases := rest }
          let runtime ← dropCell cfg.child cell state.runtime
          enterRuntime cfg context runtime
  | .callback context cursor =>
      if cursor.done then some (.ready { context,runtime := cursor.runtime })
      else (tick cfg.child cursor).map fun cursor => .callback context cursor

def drive (cfg : Config) : Nat → Execution size → Option (Execution size)
  | 0, execution => some execution
  | fuel + 1, execution =>
      if execution.quiescent.isSome then some execution
      else (step cfg execution).bind (drive cfg fuel)

/-- A convenience driver for the admitted finite callback code. The public
Execution/drive interface retains intermediate states when fuel runs out. -/
def finish (cfg : Config) (state : State size) : Option (State size) := do
  let execution ← drive cfg ((state.context.releases.length + 1) * (cfg.callback.length + 3)) (.ready state)
  execution.quiescent

def available (state : State size) : Bool :=
  !state.runtime.active.isSome && state.context.releases.isEmpty && (0 < state.context.aliases)

def enter (cfg : Config) (selector : ArrayLocal.Selector) (text : String) (state : State size) : Option (State size) := do
  if available state then
    let index ← ArrayLocal.resolveIndex selector state.context.cells.length
    let some previous ← ArrayLocal.getAt state.context.cells index | none
    let _ ← CellOwners.lookup state.runtime.memory.cells previous
    let memory ← fresh cfg.child (.text text) state.runtime.memory
    let cell := state.runtime.memory.cells.length
    some { state with
      runtime := { state.runtime with memory }
      context := { state.context with
        cells := ArrayLocal.replace state.context.cells index (some cell)
        pending := .array state.context.object selector previous :: state.context.pending } }
  else none

def push (cfg : Config) (text : String) (state : State size) : Option (State size) := do
  if available state then
    let memory ← fresh cfg.child (.text text) state.runtime.memory
    some { state with
      runtime := { state.runtime with memory }
      context := { state.context with cells := state.context.cells ++ [some state.runtime.memory.cells.length] } }
  else none

def restorationIndex (selector : ArrayLocal.Selector) (length : Nat) : Option Nat :=
  match selector with
  | .fromStart index => some index
  | .fromEnd distance => ArrayLocal.resolveIndex (.fromEnd distance) length

def leave (cfg : Config) (state : State size) : Option (State size) := do
  if available state then
    let .array target selector previous :: rest := state.context.pending | none
    if target = state.context.object then
      let index ← restorationIndex selector state.context.cells.length
      let outgoing := (ArrayLocal.getAt state.context.cells index).getD none
      let expanded := state.context.cells ++ List.replicate (index + 1 - state.context.cells.length) none
      some { state with context := { state.context with
        cells := ArrayLocal.replace expanded index (some previous)
        pending := rest, releases := outgoing.toList } }
    else none
  else none

def shift (_cfg : Config) (state : State size) : Option (State size) :=
  if available state then
    match state.context.cells with
    | [] => some state
    | cell :: rest => some { state with context := { state.context with cells := rest,releases := cell.toList } }
  else none

def removeLast : List α → Option (List α × α)
  | [] => none
  | [last] => some ([],last)
  | head :: next :: rest => (removeLast (next :: rest)).map fun (front,last) => (head :: front,last)

def pop (_cfg : Config) (state : State size) : Option (State size) := do
  if available state then
    match removeLast state.context.cells with
    | none => some state
    | some (remaining,cell) => some { state with context := { state.context with cells := remaining,releases := cell.toList } }
  else none

def splicePrefix (_cfg : Config) (count : Nat) (state : State size) : Option (State size) :=
  if available state then some { state with context := { state.context with
    cells := state.context.cells.drop count, releases := (state.context.cells.take count).filterMap id } }
  else none

/-- Ordinary 5.44 clears in reverse positional order, unlike forward prefix
splice. Callback-visible outer contents during teardown are a separate contract. -/
def clear (_cfg : Config) (state : State size) : Option (State size) :=
  if available state then some { state with context := { state.context with
    cells := [],releases := state.context.cells.reverse.filterMap id } }
  else none

def aliasOuter (state : State size) : State size := { state with context := { state.context with aliases := state.context.aliases + 1 } }

/-- Observe the actual selected scalar weakly. IDs do not reuse arena positions
in this model; no structural or referent owner is acquired. -/
def observeScalar (index : Nat) (state : State size) : Option (State size) := do
  if available state then
    let some cell ← ArrayLocal.getAt state.context.cells index | none
    let _ ← CellOwners.lookup state.runtime.memory.cells cell
    some { state with context := { state.context with scalarObserver := some cell } }
  else none

def weakScalarAlive (state : State size) : Bool :=
  match state.context.scalarObserver with
  | none => false
  | some cell => (CellOwners.lookup state.runtime.memory.cells cell).isSome

def capture (cfg : Config) (index : Nat) (state : State size) : Option (State size) := do
  if available state then
    let some cell ← ArrayLocal.getAt state.context.cells index | none
    let _ ← CellOwners.lookup state.runtime.memory.cells cell
    let memory := state.runtime.memory
    let task := memory.tasks memory.selected
    let published := setTask memory { task with captured := cell :: task.captured }
    let acquired := { published with holders := OwnershipCounters.acquire cfg.child.keys memory.holders cell }
    some { state with runtime := { state.runtime with memory := acquired } }
  else none

def dropCapture (cfg : Config) (state : State size) : Option (Execution size) := do
  if available state then
    let runtime ← dropRescuedCell cfg.child state.runtime
    enterRuntime cfg state.context runtime
  else none

/-- Bootstrap inventories may enumerate initial roots; mutation/release paths
above use only actual positions, frames, queues and maintained counters. -/
def bootstrap (cfg : Config) (cells : CellOwners.Cells) (children : List Nat) (outer : List (Option Nat)) : State :=
  let memory := MixedLifetime.bootstrap cfg.child cells children (fun _ => { binding := 0 }) 0
  let memory := { memory with canonical := if memory.registry cfg.child.target then some children else none }
  let runtime : Runtime 1 := { memory }
  let context : Context := { object := cfg.outer,cells := outer }
  let indexed := { memory with
    holders := OwnershipCounters.fromKeys cfg.child.keys (context.roots ++ MixedLifetimeFinalization.roots runtime) }
  { context,runtime := { runtime with memory := indexed } }

end PerlLocal.StructuralArrayLifetime
