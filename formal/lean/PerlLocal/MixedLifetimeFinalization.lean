import PerlLocal.MixedLifetime

/-! Effectful finalization starts at an actual counter decrement in the joined
heap. Invocation/argument roots are explicit continuation-owned cell holders;
ticket metadata and weak observers add no owners. One tracked object only. -/
namespace PerlLocal.MixedLifetimeFinalization
open MixedLifetime

structure PrivateRetirement (size : Nat) where
  task : Fin size
  cells : List Nat

structure Ticket (size : Nat) where
  identity : Nat
  task : Fin size
  argument : Nat
  continuation : Option (PrivateRetirement size)

structure Runtime (size : Nat) where
  memory : State size
  active : Option (Ticket size) := none
  nextTicket : Nat := 0
  awaitingStart : Bool := false
  invocation : Option Nat := none
  arguments : List Nat := []
  argumentFrames : List Nat := []
  readonly : List Nat := []
  weakArgument : Option Nat := none
  waiting : Option (PrivateRetirement size) := none
  dispatched : List Nat := []

/-- These roots are actual invocation and argument-array holdings. The ticket
only names them; it contributes no extra scalar or object owner. -/
def continuationRoots (runtime : Runtime size) : List Nat :=
  runtime.invocation.toList ++ runtime.arguments ++ runtime.argumentFrames

def roots (runtime : Runtime size) : List Nat := MixedLifetime.roots runtime.memory ++ continuationRoots runtime

def weakArgumentAlive (runtime : Runtime size) : Bool :=
  match runtime.weakArgument with
  | none => false
  | some cell => (CellOwners.lookup runtime.memory.cells cell).isSome

/-- Cell IDs never reuse an arena position in this layer. Read-only status
survives escaped aliases and does not attach to copied reference values. -/
def writable (runtime : Runtime size) (cell : Nat) : Bool :=
  !(runtime.readonly.contains cell)

def readArgument (runtime : Runtime size) (slot : Nat) : Option WeakSlots.Value := do
  let cell ← ArrayLocal.getAt runtime.arguments slot
  CellOwners.lookup runtime.memory.cells cell

def observeArgument (runtime : Runtime size) : Option (Runtime size) := do
  let cell ← ArrayLocal.getAt runtime.arguments 0
  let _ ← CellOwners.lookup runtime.memory.cells cell
  some { runtime with weakArgument := some cell }

/-- Administrative suspension keeps the entire continuation and its roots. -/
def suspend (runtime : Runtime size) : Runtime size := runtime

def finishPrivate (cfg : Config) (runtime : Runtime size) : Option (Runtime size) :=
  match runtime.waiting with
  | none => some runtime
  | some pending => do
      let memory := MixedLifetime.select pending.task runtime.memory
      let released ← releasePlainMany cfg pending.cells
        (setTask memory { memory.tasks memory.selected with view := none })
      some { runtime with memory := released, waiting := none }

/-- The incoming state has already consumed the triggering logical owner.
No registry retirement or child detachment happens before callback entry. -/
def beginEpisode (cfg : Config) (runtime : Runtime size) : Option (Runtime size) := do
  if runtime.active.isSome ∨ runtime.invocation.isSome ∨ runtime.arguments ≠ [] ∨ runtime.argumentFrames ≠ [] then none else
    let memory := runtime.memory
    let argument := memory.cells.length
    let allocated ← fresh cfg (.strong cfg.target) memory
    let observed := (readArray memory memory.selected cfg.observedIndex).map WeakSlots.Observed.text |>.getD .undef
    let ticket : Ticket size := {
      identity := runtime.nextTicket, task := memory.selected, argument
      continuation := runtime.waiting }
    some { runtime with
      memory := { allocated with
        holders := OwnershipCounters.acquire cfg.keys allocated.holders argument
        events := memory.events ++ [.destroy cfg.target observed] }
      active := some ticket, nextTicket := runtime.nextTicket + 1, awaitingStart := true
      invocation := some argument, arguments := [argument]
      readonly := argument :: runtime.readonly
      dispatched := runtime.dispatched ++ [ticket.identity] }

/-- All finalizer-layer strong-value releases use this dispatcher, including
rescued values and detached escaped cells. An active episode suppresses only
automatic redispatch; ordinary explicit guest method calls are a later layer. -/
def dispatch (cfg : Config) (value : WeakSlots.Value) (runtime : Runtime size) : Option (Runtime size) :=
  match value with
  | .strong target => if target = cfg.target then do
      let (counter, last) ← OwnershipCounters.release TargetLifetime.encoding runtime.memory.objects ()
      let updated := { runtime with memory := { runtime.memory with objects := counter } }
      if last then
        if runtime.active.isSome then some updated else beginEpisode cfg updated
      else some updated
    else none
  | _ => some runtime

def dropCell (cfg : Config) (cell : Nat) (runtime : Runtime size) : Option (Runtime size) := do
  let (memory, old) ← detach cfg cell runtime.memory
  let updated := { runtime with memory }
  match old with | none => some updated | some value => dispatch cfg value updated

/-- Publish argument-array removal before releasing its actual cell holders.
The invocation root remains independent of mutable argument-array entries. -/
def clearArguments (cfg : Config) : Nat → Runtime size → Option (Runtime size)
  | 0, runtime => if runtime.arguments = [] then some runtime else none
  | fuel + 1, runtime =>
      match runtime.arguments with
      | [] => some runtime
      | cell :: rest => do
          let released ← dropCell cfg cell { runtime with arguments := rest }
          clearArguments cfg fuel released

/-- A real strong value copy lives in the task's ordinary value registers. -/
def rescueValue (cfg : Config) (runtime : Runtime size) : Option (Runtime size) := do
  let value ← readArgument runtime 0
  let copied := WeakSlots.copyValue runtime.memory.registry value
  let acquired ← acquireValue cfg copied runtime.memory
  let task := acquired.tasks acquired.selected
  some { runtime with memory := setTask acquired { task with copies := copied :: task.copies } }

/-- An escaped cell alias lives in an ordinary captured-cell register. It adds
one holder to that cell, not a duplicate strong object-reference occurrence. -/
def rescueCell (cfg : Config) (runtime : Runtime size) : Option (Runtime size) := do
  let cell ← ArrayLocal.getAt runtime.arguments 0
  let _ ← CellOwners.lookup runtime.memory.cells cell
  let task := runtime.memory.tasks runtime.memory.selected
  some { runtime with memory := { setTask runtime.memory { task with captured := cell :: task.captured } with
    holders := OwnershipCounters.acquire cfg.keys runtime.memory.holders cell } }

def dropRescuedValue (cfg : Config) (runtime : Runtime size) : Option (Runtime size) :=
  match (runtime.memory.tasks runtime.memory.selected).copies with
  | [] => none
  | value :: rest =>
      dispatch cfg value { runtime with memory := setTask runtime.memory { runtime.memory.tasks runtime.memory.selected with copies := rest } }

def dropRescuedCell (cfg : Config) (runtime : Runtime size) : Option (Runtime size) :=
  match (runtime.memory.tasks runtime.memory.selected).captured with
  | [] => none
  | cell :: rest =>
      dropCell cfg cell { runtime with memory := setTask runtime.memory { runtime.memory.tasks runtime.memory.selected with captured := rest } }

/-- Every exposed scalar-write route checks the actual scalar identity. -/
def writeCaptured (cfg : Config) (slot : Nat) (value : WeakSlots.Value)
    (runtime : Runtime size) : Option (Runtime size) := do
  let cell ← ArrayLocal.getAt (runtime.memory.tasks runtime.memory.selected).captured slot
  if writable runtime cell then
    let old ← CellOwners.lookup runtime.memory.cells cell
    let acquired ← acquireValue cfg value runtime.memory
    dispatch cfg old { runtime with memory := { acquired with cells := acquired.cells.set cell (some value) } }
  else none

def writeArgument (cfg : Config) (slot : Nat) (value : WeakSlots.Value)
    (runtime : Runtime size) : Option (Runtime size) := do
  let cell ← ArrayLocal.getAt runtime.arguments slot
  if writable runtime cell then
    let old ← CellOwners.lookup runtime.memory.cells cell
    let acquired ← acquireValue cfg value runtime.memory
    dispatch cfg old { runtime with memory := { acquired with cells := acquired.cells.set cell (some value) } }
  else none

/-- Internal arguments have already retired while the ticket stayed active.
Decide rescue before canonical and deferred private-view retirement. -/
def completeEpisode (cfg : Config) (ticket : Ticket size) (runtime : Runtime size) : Option (Runtime size) := do
    let finished := { runtime with active := none, awaitingStart := false, waiting := ticket.continuation }
    if OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = 0 then
      let children ← runtime.memory.canonical
      let detached ← releasePlainMany cfg children { runtime.memory with
        canonical := none, registry := WeakSlots.retire runtime.memory.registry cfg.target }
      finishPrivate cfg { finished with memory := detached }
    else finishPrivate cfg finished

/-- Callback return drops internal argument and invocation holders while the
automatic ticket is active. Only then can external rescue be distinguished. -/
def returnFromCallback (cfg : Config) (runtime : Runtime size) : Option (Runtime size) := do
  let ticket ← runtime.active
  if runtime.argumentFrames ≠ [] then none else
  let cleared ← clearArguments cfg runtime.arguments.length runtime
  let cell ← cleared.invocation
  if cell = ticket.argument then
    let released ← dropCell cfg cell { cleared with invocation := none }
    completeEpisode cfg ticket released
  else none

/-- Enter from the actual joined ARRAY cleanup operation. The saved private
view stays present through any callback and its invocation-cell cleanup. -/
def leaveArray (cfg : Config) (runtime : Runtime size) : Option (Runtime size) :=
  match (runtime.memory.tasks runtime.memory.selected).pending with
  | .array target selector previous :: rest => do
      let (memory, restored, retire) ← prepareArrayExit cfg selector previous rest runtime.memory
      let waiting := if retire then some { task := memory.selected, cells := restored } else none
      let dispatched ← dispatch cfg (.strong target) { runtime with memory, waiting }
      if dispatched.active.isSome then some dispatched else finishPrivate cfg dispatched
  | _ => none


/-- Local rebinding selects a fresh writable argument cell; the saved original
cell remains read-only and owns its existing value once. -/
def localArgument (cfg : Config) (text : String) (runtime : Runtime size) : Option (Runtime size) :=
  match runtime.arguments with
  | [] => none
  | previous :: rest => do
      let _ ← CellOwners.lookup runtime.memory.cells previous
      let memory ← fresh cfg (.text text) runtime.memory
      some { runtime with
        memory, arguments := runtime.memory.cells.length :: rest
        argumentFrames := previous :: runtime.argumentFrames }

def leaveArgument (cfg : Config) (runtime : Runtime size) : Option (Runtime size) :=
  match runtime.arguments, runtime.argumentFrames with
  | outgoing :: rest, previous :: saved =>
      dropCell cfg outgoing { runtime with arguments := previous :: rest, argumentFrames := saved }
  | [], previous :: saved =>
      some { runtime with arguments := [previous], argumentFrames := saved }
  | _, _ => none

/-- Execute real argument-local restorations before retiring invocation roots.
Fuel is the pending frame count, not a scan of reachable object state. -/
def unwindArgumentLocals (cfg : Config) : Nat → Runtime size → Option (Runtime size)
  | 0, runtime => if runtime.argumentFrames = [] then some runtime else none
  | fuel + 1, runtime =>
      match runtime.argumentFrames with
      | [] => some runtime
      | _ :: _ => (leaveArgument cfg runtime).bind (unwindArgumentLocals cfg fuel)

def returnWithArgumentUnwind (cfg : Config) (runtime : Runtime size) : Option (Runtime size) := do
  let restored ← unwindArgumentLocals cfg runtime.argumentFrames.length runtime
  returnFromCallback cfg restored

/-- Referent mutation is distinct from assignment to the read-only argument
scalar. The bounded child API changes only an actual plain text payload. -/
def writeReferentText (cfg : Config) (index : Nat) (text : String)
    (runtime : Runtime size) : Option (Runtime size) := do
  let .strong target ← readArgument runtime 0 | none
  if target = cfg.target ∧ runtime.memory.registry target = true then
    let cells ← shape runtime.memory runtime.memory.selected
    let cell ← ArrayLocal.getAt cells index
    let old ← CellOwners.lookup runtime.memory.cells cell
    if writable runtime cell then
    match old with
    | .text _ | .undef | .weak _ =>
        some { runtime with memory := { runtime.memory with cells := runtime.memory.cells.set cell (some (.text text)) } }
    | _ => none
    else none
  else none

def weakenArgument (cfg : Config) (runtime : Runtime size) : Option (Runtime size) := do
  let cell ← ArrayLocal.getAt runtime.arguments 0
  if writable runtime cell then
    let .strong target ← CellOwners.lookup runtime.memory.cells cell | none
    dispatch cfg (.strong target) { runtime with memory := { runtime.memory with
      cells := runtime.memory.cells.set cell (some (.weak target)) } }
  else none

end PerlLocal.MixedLifetimeFinalization
