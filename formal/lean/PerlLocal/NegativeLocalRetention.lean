import PerlLocal.StructuralArrayGuestPublication

/-! Opt-in observational 5.44 negative-underflow provider. The explicit carrier
owns saved scalar occurrences through the bounded observation, independently of
the outer access context. No post-END release rule or interpreter mechanism is
specified. -/
namespace PerlLocal.NegativeLocalRetention
open StructuralArrayLifetime MixedLifetimeFinalizationLaws

inductive Policy where
  | unsupported
  | observed544

structure State where
  outer : Option StructuralArrayLifetime.Context
  runtime : MixedLifetimeFinalization.Runtime 1
  retained : List Nat := []
  scalarObserver : Option Nat := none

/-- Inventory projection only. The carrier is a real owning register, not an
extra copy of a referent and not a second mutable counter table. -/
def roots (state : State) : List Nat :=
  state.retained ++ state.outer.toList.flatMap StructuralArrayLifetime.Context.roots

structure Valid (cfg : Config) (state : State) : Prop where
  ownership : FramedOwnership cfg.child (roots state) state.runtime
  domain : MixedLifetimeCallbackDomain.Domain cfg.child state.runtime
  native : MixedLifetimeCallbackCursor.NativeAlignment cfg.child state.runtime
  alignment : MixedLifetimeCallbackCursor.Aligned cfg.child state.runtime
  inactive : state.runtime.active = none
  registered : state.runtime.awaitingStart = false
  history : FreshHistory state.runtime
  publication : MixedLifetimeCallbackCursor.PublishedHistory state.runtime
  layouts : ∀ context, state.outer = some context →
    StructuralArrayLifetimeLaws.AdmittedLayout cfg { context,runtime := state.runtime }
  observerBounded : (match state.scalarObserver with
    | none => true | some cell => decide (cell < state.runtime.memory.cells.length)) = true

def fromStructural (before : StructuralArrayLifetime.State) : State :=
  { outer := some before.context,runtime := before.runtime }

def commit (before : State) (after : StructuralArrayLifetime.State) : State :=
  { before with outer := some after.context,runtime := after.runtime }

/-- Only the captured head frame is considered. Existing positive selectors
and resolved negative selectors continue through the ordinary provider. -/
def underflow (context : StructuralArrayLifetime.Context) : Option (Nat × List MixedLifetime.Frame) :=
  match context.pending with
  | .array target (.fromEnd distance) previous :: rest =>
      if target = context.object ∧ 0 < distance ∧ context.cells.length < distance then some (previous,rest) else none
  | _ => none

def leave (cfg : Config) (policy : Policy) (before : State) : Option State := do
  let context ← before.outer
  let current : StructuralArrayLifetime.State := { context,runtime := before.runtime }
  if available current then
    match underflow context with
    | some (previous,rest) => match policy with
      | .unsupported => none
      | .observed544 => some { before with outer := some { context with pending := rest },retained := previous :: before.retained }
    | none => (StructuralArrayLifetime.leave cfg current).map (commit before)
  else none

def finishCurrent (cfg : Config) (before : State) : Option State := do
  let context ← before.outer
  let after ← StructuralArrayLifetime.finish cfg { context,runtime := before.runtime }
  some (commit before after)

def leaveAndDrain (cfg : Config) (policy : Policy) (before : State) : Option State :=
  (leave cfg policy before).bind (finishCurrent cfg)

/-- Even nested/older scope exits use the selected provider. Ordinary guest
dispatch must not silently bypass underflow policy through its leave command. -/
def executeAndDrain (cfg : Config) (policy : Policy) (command : StructuralArrayGuestPublication.Command) (before : State) : Option State :=
  match command with
  | .leave => leaveAndDrain cfg policy before
  | command => do
      let context ← before.outer
      let after ← StructuralArrayGuestPublication.executeAndDrain cfg command { context,runtime := before.runtime }
      some (commit before after)

def observeScalar (index : Nat) (before : State) : Option State := do
  let context ← before.outer
  let some cell ← ArrayLocal.getAt context.cells index | none
  let _ ← CellOwners.lookup before.runtime.memory.cells cell
  some { before with scalarObserver := some cell }

def scalarAlive (state : State) : Bool := match state.scalarObserver with
  | none => false
  | some cell => (CellOwners.lookup state.runtime.memory.cells cell).isSome

/-- Forget an empty lexical access context only. This is not aggregate
finalization, and the independent runtime carrier remains present. -/
def forgetEmptyOuter (before : State) : Option State := do
  let context ← before.outer
  if context.cells = [] ∧ context.pending = [] ∧ context.releases = [] ∧ before.runtime.active.isSome = false then
    some { before with outer := none }
  else none

end PerlLocal.NegativeLocalRetention
