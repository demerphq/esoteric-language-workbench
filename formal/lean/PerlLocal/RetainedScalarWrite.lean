import PerlLocal.NegativeLocalRetentionLaws
import PerlLocal.FramedValueDispatch

/-! A bounded weak-scalar write after outer access has gone. The observer is
lookup authority only. The actual writable cell receives undef before its old
payload is dispatched; no copied value or synthetic array context is created. -/
namespace PerlLocal.RetainedScalarWrite

structure Shell where
  retained : List Nat
  scalarObserver : Option Nat

def Shell.fromState (state : NegativeLocalRetention.State) : Shell :=
  { retained := state.retained,scalarObserver := state.scalarObserver }

def Shell.withRuntime (shell : Shell) (runtime : MixedLifetimeFinalization.Runtime 1) : NegativeLocalRetention.State :=
  { outer := none,runtime,retained := shell.retained,scalarObserver := shell.scalarObserver }

inductive Execution where
  | ready (state : NegativeLocalRetention.State)
  | callback (shell : Shell) (cursor : MixedLifetimeCallbackCursor.Cursor 1)

def runtimeOf : Execution → MixedLifetimeFinalization.Runtime 1
  | .ready state => state.runtime
  | .callback _ cursor => cursor.runtime

def shellOf : Execution → Shell
  | .ready state => Shell.fromState state
  | .callback shell _ => shell

def observedValue (execution : Execution) : Option WeakSlots.Value := do
  let cell ← (shellOf execution).scalarObserver
  CellOwners.lookup (runtimeOf execution).memory.cells cell

def publish (cfg : StructuralArrayLifetime.Config) (before : NegativeLocalRetention.State) : Option Execution := do
  if before.outer.isNone && !before.runtime.active.isSome then
    let cell ← before.scalarObserver
    let old ← CellOwners.lookup before.runtime.memory.cells cell
    if MixedLifetimeFinalization.writable before.runtime cell then
      let shell := Shell.fromState before
      let staged : MixedLifetimeFinalization.Runtime 1 := { before.runtime with memory := { before.runtime.memory with
        cells := before.runtime.memory.cells.set cell (some .undef) } }
      let runtime ← MixedLifetimeFinalization.dispatch cfg.child old staged
      if runtime.active.isSome then
        let cursor ← MixedLifetimeCallbackCursor.start runtime cfg.callback
        some (.callback shell cursor)
      else some (.ready (shell.withRuntime runtime))
    else none
  else none

def complete (cfg : StructuralArrayLifetime.Config) : Execution → Option NegativeLocalRetention.State
  | .ready state => some state
  | .callback shell cursor => do
      let finished ← MixedLifetimeCallbackCursor.run cfg.child [.tick,.tick,.tick] cursor
      if finished.done then some (shell.withRuntime finished.runtime) else none

def writeAndFinish (cfg : StructuralArrayLifetime.Config) (before : NegativeLocalRetention.State) : Option NegativeLocalRetention.State :=
  (publish cfg before).bind (complete cfg)

structure CallbackValid (cfg : StructuralArrayLifetime.Config) (shell : Shell) (cursor : MixedLifetimeCallbackCursor.Cursor 1) : Prop where
  boundary : MixedLifetimeCallbackCursor.FramedWellFormed cfg.child shell.retained cursor
  fresh : FramedDefaultCallback.FreshEntry cursor
  code : cursor.code = cfg.callback
  noPrivate : cursor.runtime.waiting = none
  observerBounded : (match shell.scalarObserver with
    | none => true | some cell => decide (cell < cursor.runtime.memory.cells.length)) = true

def Valid (cfg : StructuralArrayLifetime.Config) : Execution → Prop
  | .ready state => NegativeLocalRetention.Valid cfg state
  | .callback shell cursor => CallbackValid cfg shell cursor

end PerlLocal.RetainedScalarWrite
