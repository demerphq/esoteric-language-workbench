import PerlLocal.StructuralArrayCleanupTotality

/-! Versioned length-only mutation contract. Markers describe physical removal
positions without retaining scalar IDs or adding holders. Actual ownership and
callback execution remain entirely in StructuralArrayLifetime. -/
namespace PerlLocal.StructuralArrayLengthStaging
open StructuralArrayLifetime StructuralArrayLifetimeLaws

inductive Operation where
  | clear
  | prefix (count : Nat)

/-- A true marker belongs to the final physical removed position, not the
last occupied slot. Trailing holes must therefore suppress an earlier marker. -/
def prefixMarkers : List (Option Nat) → List Bool
  | [] => []
  | none :: rest => prefixMarkers rest
  | some _ :: rest => rest.isEmpty :: prefixMarkers rest

structure Plan where
  oldLength : Nat
  pending : List Bool
  currentNew : Bool := false
  completed : Bool := false

structure State where
  execution : Execution
  plan : Plan
  entries : List Nat := []

def visibleLength (state : State) : Nat :=
  if state.plan.completed || state.plan.currentNew then (contextOf state.execution).cells.length
  else state.plan.oldLength

def publish (cfg : Config) (operation : Operation) (before : StructuralArrayLifetime.State) : Option State := do
  let after ← match operation with
    | .clear => StructuralArrayLifetime.clear cfg before
    | .prefix count => splicePrefix cfg count before
  let pending := match operation with
    | .clear => List.replicate (before.context.cells.filterMap id).length false
    | .prefix count => prefixMarkers (before.context.cells.take count)
  some { execution := .ready after,plan := { oldLength := before.context.cells.length,pending } }

/-- Sample only at an actual newly entered callback. Existing callbacks keep
their release marker through body ticks and return. No old owning shape exists. -/
def step (cfg : Config) (before : State) : Option State := do
  match before.execution with
  | .ready _ =>
      let marker :: rest := before.plan.pending | none
      let execution ← StructuralArrayLifetime.step cfg before.execution
      let staged : State := { before with execution,plan := { before.plan with pending := rest,currentNew := marker } }
      match execution with
      | .ready _ => some staged
      | .callback _ _ => some { staged with entries := before.entries ++ [visibleLength staged] }
  | .callback _ _ =>
      let execution ← StructuralArrayLifetime.step cfg before.execution
      some { before with execution }

def drive (cfg : Config) : Nat → State → Option State
  | 0,state => some state
  | fuel + 1,state =>
      if state.execution.quiescent.isSome then some { state with plan := { state.plan with completed := true } }
      else (step cfg state).bind (drive cfg fuel)

def finish (cfg : Config) (before : State) : Option State := do
  let after ← drive cfg (((contextOf before.execution).releases.length + 1) * (cfg.callback.length + 3)) before
  let _ ← after.execution.quiescent
  some { after with plan := { after.plan with completed := true } }

def Marked (state : State) : Prop :=
  state.plan.pending.length = (contextOf state.execution).releases.length

def pause (state : State) : State := match state.execution with
  | .ready _ => state
  | .callback context cursor => { state with execution := .callback context (MixedLifetimeCallbackCursor.pause cursor) }

def resume (state : State) : State := match state.execution with
  | .ready _ => state
  | .callback context cursor => { state with execution := .callback context (MixedLifetimeCallbackCursor.resume cursor) }

end PerlLocal.StructuralArrayLengthStaging
