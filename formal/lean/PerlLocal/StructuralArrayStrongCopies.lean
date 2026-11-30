import PerlLocal.StructuralArrayLengthStagingLaws

/-! Bounded independent-reference copy support for the length-staging controls.
Load the selected array scalar before acquiring a native copied-value owner;
dropping it uses the existing value dispatcher, never a synthetic cell holder. -/
namespace PerlLocal.StructuralArrayStrongCopies
open StructuralArrayLifetime MixedLifetimeFinalizationLaws

def copyAt (cfg : Config) (index : Nat) (before : State size) : Option (State size) := do
  if available before then
    let some cell ← ArrayLocal.getAt before.context.cells index | none
    let .strong target ← CellOwners.lookup before.runtime.memory.cells cell | none
    let acquired ← MixedLifetime.acquireValue cfg.child (.strong target) before.runtime.memory
    let task := acquired.tasks acquired.selected
    let memory := MixedLifetime.setTask acquired { task with copies := .strong target :: task.copies }
    some { before with runtime := { before.runtime with memory } }
  else none

def drop (cfg : Config) (before : State size) : Option (Execution size) := do
  if available before then
    let runtime ← MixedLifetimeFinalization.dropRescuedValue cfg.child before.runtime
    enterRuntime cfg before.context runtime
  else none

def finishDrop (cfg : Config) (before : State size) : Option (State size) := do
  let execution ← drop cfg before
  let finished ← drive cfg (cfg.callback.length + 3) execution
  finished.quiescent

end PerlLocal.StructuralArrayStrongCopies
