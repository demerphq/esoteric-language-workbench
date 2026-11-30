import PerlLocal.StructuralArrayGuestPublication

/-! SV1 experiment: two explicitly admitted structures over one current shared
runtime. This is a proposed view policy, not default cross-task Perl semantics.
The runtime's actual Fin 2 selection supplies finalizer caller identity. -/
namespace PerlLocal.TaskStructuralViews
open StructuralArrayLifetime MixedLifetimeFinalizationLaws

structure Pool where
  contexts : Fin 2 → Context
  runtime : MixedLifetimeFinalization.Runtime 2

/-- Proof/bootstrap projection. Each actual context contributes its real
positions, frames and queued holders once; native roots are separate. -/
def structuralRoots (pool : Pool) : List Nat :=
  (pool.contexts 0).roots ++ (pool.contexts 1).roots

def Owned (cfg : Config) (pool : Pool) : Prop :=
  FramedOwnership cfg.child (structuralRoots pool) pool.runtime

def focus (pool : Pool) : State 2 :=
  { context := pool.contexts pool.runtime.memory.selected,runtime := pool.runtime }

/-- Capture the source context index, update that context and keep the entire
returned shared runtime. No previously saved task heap is installed. -/
def commit (before : Pool) (after : State 2) : Pool := {
  contexts := fun who => if who = before.runtime.memory.selected then after.context else before.contexts who
  runtime := after.runtime }

/-- The initial experiment switches only at guest-quiescent cuts. A saved
local frame is allowed; an active callback or queued release prevents switching. -/
def select (who : Fin 2) (pool : Pool) : Option Pool :=
  if pool.runtime.active.isSome ∨ (pool.contexts pool.runtime.memory.selected).releases ≠ [] then none
  else some { pool with runtime := { pool.runtime with memory := MixedLifetime.select who pool.runtime.memory } }

/-- Shared scalar mutation is distinct from structural rebinding. This bounded
operation writes only an already occupied plain/weak scalar, never a strong edge. -/
def writePlain (index : Nat) (text : String) (state : State 2) : Option (State 2) := do
  if available state then
    let some cell ← ArrayLocal.getAt state.context.cells index | none
    let old ← CellOwners.lookup state.runtime.memory.cells cell
    if MixedLifetime.noStrongPayload (some old) ∧ MixedLifetimeFinalization.writable state.runtime cell = true then
      some { state with runtime := { state.runtime with memory := { state.runtime.memory with
        cells := state.runtime.memory.cells.set cell (some (.text text)) } } }
    else none
  else none

inductive Command where
  | localize (selector : ArrayLocal.Selector) (text : String)
  | shift | leave | pop | push (text : String) | write (index : Nat) (text : String) | observe (index : Nat)

def executeFocused (cfg : Config) (command : Command) : State 2 → Option (State 2) :=
  match command with
  | .localize selector text => enter cfg selector text
  | .shift => StructuralArrayLifetime.shift cfg
  | .leave => StructuralArrayLifetime.leave cfg
  | .pop => StructuralArrayLifetime.pop cfg
  | .push text => StructuralArrayLifetime.push cfg text
  | .write index text => writePlain index text
  | .observe index => observeScalar index

def publish (cfg : Config) (command : Command) (pool : Pool) : Option Pool :=
  (executeFocused cfg command (focus pool)).map (commit pool)

def executeAndDrain (cfg : Config) (command : Command) (pool : Pool) : Option Pool := do
  let published ← executeFocused cfg command (focus pool)
  let finished ← StructuralArrayLifetime.finish cfg published
  some (commit pool finished)

/-- Initialization may enumerate all roots. The operational functions above
use the existing actual point operations and their maintained counters. -/
def bootstrap (cfg : Config) (cells : CellOwners.Cells) (children : List Nat) (outer : List (Option Nat)) : Pool :=
  let memory := MixedLifetime.bootstrap cfg.child cells children (fun _ => { binding := 0 }) (0 : Fin 2)
  let memory := { memory with canonical := if memory.registry cfg.child.target then some children else none }
  let runtime : MixedLifetimeFinalization.Runtime 2 := { memory }
  let context : Context := { object := cfg.outer,cells := outer }
  let pool : Pool := { contexts := fun _ => context,runtime }
  { pool with runtime := { runtime with memory := { memory with
    holders := OwnershipCounters.fromKeys cfg.child.keys (structuralRoots pool ++ MixedLifetimeFinalization.roots runtime) } } }

def readAt (pool : Pool) (who : Fin 2) (index : Nat) : Option WeakSlots.Value := do
  let some cell ← ArrayLocal.getAt (pool.contexts who).cells index | none
  CellOwners.lookup pool.runtime.memory.cells cell

def readSaved (pool : Pool) (who : Fin 2) : Option WeakSlots.Value := do
  let frame ← (pool.contexts who).pending.head?
  CellOwners.lookup pool.runtime.memory.cells frame.cell

def scalarWeakAlive (pool : Pool) (who : Fin 2) : Bool :=
  match (pool.contexts who).scalarObserver with
  | none => false
  | some cell => (CellOwners.lookup pool.runtime.memory.cells cell).isSome

def objectWeakAlive (pool : Pool) : Bool :=
  match (MixedLifetime.readParent pool.runtime.memory 0).getD .undef with
  | .weak target => pool.runtime.memory.registry target
  | _ => false

end PerlLocal.TaskStructuralViews
