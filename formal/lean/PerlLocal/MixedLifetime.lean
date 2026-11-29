import PerlLocal.HolderDetach
import PerlLocal.ViewLifetime

/-! One scalar-cell table, one target counter and one authoritative tagged
stack. The lexical containing HASH is retained explicitly. A single tracked
ARRAY has plain children; arbitrary graph finalization is a later layer. -/
namespace PerlLocal.MixedLifetime
open WeakSlots

structure Config where
  keys : OwnershipCounters.Encoding Nat
  target : Handle
  observedIndex : Nat

inductive Frame where
  | hash (previous : Nat)
  | array (target : Handle) (selector : ArrayLocal.Selector) (previous : Nat)
  deriving DecidableEq, Repr

def Frame.cell : Frame → Nat
  | .hash previous | .array _ _ previous => previous

def Frame.arrayHold : Frame → Nat
  | .hash _ => 0
  | .array _ _ _ => 1

structure Task where
  binding : Nat
  view : Option (List Nat) := none
  pending : List Frame := []
  arrayDepth : Nat := 0
  captured : List Nat := []
  copies : List WeakSlots.Value := []

def Task.roots (task : Task) : List Nat :=
  task.binding :: (task.view.getD [] ++ task.pending.map Frame.cell ++ task.captured)

def Task.frameOwners (task : Task) : Nat := (task.pending.map Frame.arrayHold).sum

structure State (size : Nat) where
  cells : CellOwners.Cells
  holders : OwnershipCounters.Table
  objects : OwnershipCounters.Table
  registry : Registry
  canonical : Option (List Nat)
  tasks : Fin size → Task
  selected : Fin size
  observer : Option Handle := none
  events : List Event := []

def setTask {size : Nat} (state : State size) (task : Task) : State size :=
  { state with tasks := fun peer => if peer = state.selected then task else state.tasks peer }

def select {size : Nat} (who : Fin size) (state : State size) : State size := { state with selected := who }

def roots {size : Nat} (state : State size) : List Nat :=
  state.canonical.getD [] ++ (List.finRange size).flatMap fun who => (state.tasks who).roots

def holders {size : Nat} (state : State size) (cell : Nat) : Nat := OwnershipCounters.occurrences cell (roots state)

def owners {size : Nat} (cfg : Config) (state : State size) : Nat :=
  CellOwners.cellCount cfg.target state.cells +
    ViewLifetime.total (fun who => (state.tasks who).frameOwners + WeakSlots.count cfg.target (state.tasks who).copies)

def childCells {size : Nat} (state : State size) : List Nat :=
  state.canonical.getD [] ++ (List.finRange size).flatMap fun who =>
    (state.tasks who).view.getD [] ++ (state.tasks who).pending.filterMap fun frame =>
      match frame with | .hash _ => none | .array _ _ previous => some previous

/-- Proof-only capabilities: ordinary parent writes cannot target the bounded
nonstrong-child domain. This is not a guest-language scalar type restriction. -/
def parentCells {size : Nat} (state : State size) : List Nat :=
  (List.finRange size).flatMap fun who =>
    (state.tasks who).binding :: ((state.tasks who).pending.filterMap (fun frame =>
      match frame with | .hash previous => some previous | .array _ _ _ => none) ++
      (state.tasks who).captured)

def noStrongPayload (value : Option WeakSlots.Value) : Bool :=
  match value with
  | some .undef | some (.text _) | some (.weak _) => true
  | _ => false

structure Valid {size : Nat} (cfg : Config) (state : State size) : Prop where
  counted : ∀ cell, OwnershipCounters.get cfg.keys state.holders cell = holders state cell
  occupied : ∀ cell, (CellOwners.lookup state.cells cell).isSome =
    decide (0 < OwnershipCounters.get cfg.keys state.holders cell)
  objects : OwnershipCounters.get TargetLifetime.encoding state.objects () = owners cfg state
  live : state.registry cfg.target = decide (0 < owners cfg state)
  canonical : state.canonical.isSome = state.registry cfg.target
  depths : ∀ who, (state.tasks who).arrayDepth = (state.tasks who).frameOwners
  views : ∀ who, (state.tasks who).view.isSome = decide (0 < (state.tasks who).arrayDepth)
  frameTargets : ∀ who frame, frame ∈ (state.tasks who).pending → match frame with
    | .hash _ => True
    | .array target _ _ => target = cfg.target
  admitted : state.cells.all (fun entry => match entry with
    | some (.strong target) => decide (target = cfg.target) | _ => true) = true
  children : (childCells state).all (fun cell => noStrongPayload (CellOwners.lookup state.cells cell)) = true
  separated : (parentCells state).all (fun parent =>
    (childCells state).all (fun child => decide (parent ≠ child))) = true

/-- The private view is selected by object identity, not by rereading a parent. -/
def shape {size : Nat} (state : State size) (who : Fin size) : Option (List Nat) :=
  match (state.tasks who).view with | some cells => some cells | none => state.canonical

def readArray {size : Nat} (state : State size) (who : Fin size) (index : Nat) : Option String := do
  let cells ← shape state who
  let cell ← ArrayLocal.getAt cells index
  let value ← CellOwners.lookup state.cells cell
  match value with | .text text => some text | _ => none

def readParent {size : Nat} (state : State size) (who : Fin size) : Option WeakSlots.Value :=
  CellOwners.lookup state.cells (state.tasks who).binding

def readCapture {size : Nat} (state : State size) (who : Fin size) (slot : Nat) : Option WeakSlots.Value := do
  let cell ← ArrayLocal.getAt (state.tasks who).captured slot
  CellOwners.lookup state.cells cell

def readWeak {size : Nat} (cfg : Config) (state : State size) (who : Fin size) (index : Nat) : Option String := do
  let target ← state.observer
  if target = cfg.target ∧ state.registry target = true then readArray state who index else none

def observerAlive {size : Nat} (state : State size) : Bool :=
  match state.observer with | none => false | some target => state.registry target

def readParentArray {size : Nat} (cfg : Config) (state : State size) (who : Fin size) (index : Nat) : Option String := do
  let .strong target ← (readParent state who).map (WeakSlots.copyValue state.registry) | none
  if target = cfg.target ∧ state.registry target = true then readArray state who index else none

/-- An actual parent read seeds this nonowning weak observer. -/
def observeParent {size : Nat} (state : State size) : Option (State size) := do
  let .strong target ← (readParent state state.selected).map (WeakSlots.copyValue state.registry) | none
  if state.registry target then some { state with observer := some target } else none

/-- Actual cell detachment; the caller dispatches only the returned old value. -/
def detach {size : Nat} (cfg : Config) (cell : Nat) (state : State size) :
    Option (State size × Option WeakSlots.Value) :=
  (HolderDetach.release cfg.keys state.holders cell state.cells CellOwners.lookup
    (fun cells location => cells.set location none)).map fun result =>
      ({ state with cells := result.storage, holders := result.holders }, result.detached)

/-- Child detachment admits only plain payloads. Strong child graphs are not
silently released through this nonrecursive helper. -/
def releasePlainCell {size : Nat} (cfg : Config) (cell : Nat) (state : State size) : Option (State size) := do
  let (after, value) ← detach cfg cell state
  match value with
  | none | some .undef | some (.text _) | some (.weak _) => some after
  | some (.strong _) => none

def releasePlainMany {size : Nat} (cfg : Config) : List Nat → State size → Option (State size)
  | [], state => some state
  | cell :: rest, state => (releasePlainCell cfg cell state).bind (releasePlainMany cfg rest)

def acquireValue {size : Nat} (cfg : Config) (value : WeakSlots.Value) (state : State size) : Option (State size) :=
  match value with
  | .strong target => if target = cfg.target ∧ state.registry target = true then
      some { state with objects := OwnershipCounters.acquire TargetLifetime.encoding state.objects () } else none
  | .undef | .text _ => some state
  | .weak _ => none

/-- Owner metadata is already removed. The count decides death, never a root
scan. Canonical children retire once; captured cell holders can outlive them. -/
def releaseValue {size : Nat} (cfg : Config) (value : WeakSlots.Value) (state : State size) : Option (State size) :=
  match value with
  | .strong target => if target = cfg.target then do
      let (counter, last) ← OwnershipCounters.release TargetLifetime.encoding state.objects ()
      let updated := { state with objects := counter }
      if last then
        let cells ← state.canonical
        let observed := (readArray state state.selected cfg.observedIndex).map Observed.text |>.getD .undef
        releasePlainMany cfg cells { updated with
          canonical := none
          registry := WeakSlots.retire state.registry target,
          events := state.events ++ [.destroy target observed] }
      else some updated
    else none
  | _ => some state

def releaseCell {size : Nat} (cfg : Config) (cell : Nat) (state : State size) : Option (State size) := do
  let (after, old) ← detach cfg cell state
  match old with | none => some after | some value => releaseValue cfg value after

def fresh {size : Nat} (cfg : Config) (value : WeakSlots.Value) (state : State size) : Option (State size) := do
  let acquired ← acquireValue cfg value state
  some { acquired with
    cells := state.cells ++ [some value]
    holders := OwnershipCounters.acquire cfg.keys state.holders state.cells.length }

def attach {size : Nat} (cfg : Config) : List Nat → State size → State size
  | [], state => state
  | cell :: rest, state => attach cfg rest
      { state with holders := OwnershipCounters.acquire cfg.keys state.holders cell }

def captureParent {size : Nat} (cfg : Config) (state : State size) : Option (State size) := do
  let _ ← readParent state state.selected
  let cell := (state.tasks state.selected).binding
  some { setTask state { state.tasks state.selected with captured := cell :: (state.tasks state.selected).captured } with
    holders := OwnershipCounters.acquire cfg.keys state.holders cell }

def writeCaptured {size : Nat} (cfg : Config) (slot : Nat) (value : WeakSlots.Value) (state : State size) : Option (State size) := do
  let cell ← ArrayLocal.getAt (state.tasks state.selected).captured slot
  let old ← CellOwners.lookup state.cells cell
  let acquired ← acquireValue cfg value state
  releaseValue cfg old { acquired with cells := state.cells.set cell (some value) }

def enterHash {size : Nat} (cfg : Config) (value : WeakSlots.Value) (state : State size) : Option (State size) := do
  let current := state.tasks state.selected
  let _ ← CellOwners.lookup state.cells current.binding
  let allocated ← fresh cfg value state
  some (setTask allocated { current with
    binding := state.cells.length
    pending := .hash current.binding :: current.pending })

def enterArray {size : Nat} (cfg : Config) (selector : ArrayLocal.Selector) (text : String)
    (state : State size) : Option (State size) := do
  let .strong target ← (readParent state state.selected).map (WeakSlots.copyValue state.registry) | none
  if target = cfg.target ∧ state.registry target = true then
    let current := state.tasks state.selected
    let cells ← shape state state.selected
    let index ← ArrayLocal.resolveIndex selector cells.length
    let previous ← ArrayLocal.getAt cells index
    let admitted := if current.view.isSome then state else attach cfg cells state
    let acquired ← acquireValue cfg (.strong target) admitted
    let allocated ← fresh cfg (.text text) acquired
    some (setTask allocated { current with
      view := some (ArrayLocal.replace cells index state.cells.length)
      pending := .array target selector previous :: current.pending
      arrayDepth := current.arrayDepth + 1 })
  else none

/-- Prepare the actual restored selection and drop the displaced child. The
frame target decrement is still pending; keep this view for its observation. -/
def prepareArrayExit {size : Nat} (cfg : Config) (selector : ArrayLocal.Selector)
    (previous : Nat) (rest : List Frame) (state : State size) :
    Option (State size × List Nat × Bool) := do
  let current := state.tasks state.selected
  let cells ← current.view
  let index ← ArrayLocal.resolveIndex selector cells.length
  let outgoing ← ArrayLocal.getAt cells index
  let restored := ArrayLocal.replace cells index previous
  let staged := setTask state { current with
    view := some restored, pending := rest
    arrayDepth := current.arrayDepth - 1 }
  let released ← releasePlainCell cfg outgoing staged
  some (released, restored, decide (current.arrayDepth = 1))

def leave {size : Nat} (cfg : Config) (state : State size) : Option (State size) :=
  match (state.tasks state.selected).pending with
  | [] => none
  | .hash previous :: rest =>
      let current := state.tasks state.selected
      releaseCell cfg current.binding (setTask state { current with binding := previous, pending := rest })
  | .array target selector previous :: rest => do
      let (released, restored, retire) ← prepareArrayExit cfg selector previous rest state
      let releasedTarget ← releaseValue cfg (.strong target) released
      if retire then
        releasePlainMany cfg restored
          (setTask releasedTarget { releasedTarget.tasks releasedTarget.selected with view := none })
      else some releasedTarget

def bootstrap {size : Nat} (cfg : Config) (cells : CellOwners.Cells) (canonical : List Nat)
    (tasks : Fin size → Task) (selected : Fin size) : State size :=
  let initial : State size := {
    cells, holders := .empty, objects := .empty
    registry := fun _ => false
    canonical := some canonical, tasks, selected }
  let count := owners cfg initial
  { initial with
    holders := OwnershipCounters.fromKeys cfg.keys (roots initial)
    objects := Views.put .empty (TargetLifetime.encoding.key ()) count
    registry := fun target => if target = cfg.target then decide (0 < count) else false }

end PerlLocal.MixedLifetime
