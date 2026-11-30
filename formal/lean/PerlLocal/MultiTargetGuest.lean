import PerlLocal.MultiTargetMessaging

/-! Minimal actual guest operations for the overlap construction. Outer
structural arrays are retained separately from the two tracked child objects.
This is not a parser or a complete ordinary Perl array provider. -/
namespace PerlLocal.MultiTargetGuest
open MultiTargetFinalization

def available (cfg : Config) (who : Fin 2) (before : State) : Bool :=
  decide (before.selected = who) && (before.tasks who).callback.isNone && (before.tasks who).peerWork.isNone &&
    (before.tasks who).context.releases.isEmpty && decide (0 < (before.tasks who).context.aliases) &&
      (MultiTargetFinalization.resolve cfg (before.tasks who).context.object).isNone

def select (who : Fin 2) (before : State) : Option State :=
  if (before.tasks before.selected).callback.isSome || (before.tasks before.selected).peerWork.isSome ||
      (before.tasks who).callback.isSome || (before.tasks who).peerWork.isSome then none
  else some { before with selected := who }

/-- Entry moves the actual saved holder into its captured array frame. -/
def localize (cfg : Config) (who : Fin 2) (selector : ArrayLocal.Selector) (text : String) (before : State) : Option State := do
  if available cfg who before then
    let context := (before.tasks who).context
    let index ← ArrayLocal.resolveIndex selector context.cells.length
    let some previous ← ArrayLocal.getAt context.cells index | none
    let _ ← CellOwners.lookup before.cells previous
    let after ← fresh cfg (.text text) before
    some (setTask after who { before.tasks who with context := { context with
      cells := ArrayLocal.replace context.cells index (some before.cells.length)
      pending := .array context.object selector previous :: context.pending } })
  else none

/-- Only a private prepared queue is drained here; callers publish the whole
operation or retain the source with its explicit unsupported Option result. -/
def drainOne (cfg : Config) (who : Fin 2) (site : ReturnSite) (prepared : State) : Option State :=
  match (prepared.tasks who).context.releases with
  | [] => some prepared
  | [cell] =>
      let task := prepared.tasks who
      dropCell cfg site cell (setTask prepared who { task with context := { task.context with releases := [] } })
  | _ => none

def pop (cfg : Config) (who : Fin 2) (before : State) : Option State := do
  if available cfg who before then
    let context := (before.tasks who).context
    let (remaining,removed) ← StructuralArrayLifetime.removeLast context.cells
    let prepared := setTask before who { before.tasks who with context := { context with
      cells := remaining,releases := removed.toList } }
    drainOne cfg who .guest prepared
  else none

/-- Current-shape restoration uses the actual displaced cell. Negative
underflow is unsupported in this new slice, without changing its earlier model. -/
def leave (cfg : Config) (who : Fin 2) (before : State) : Option State := do
  if available cfg who before then
    let context := (before.tasks who).context
    let .array target selector previous :: rest := context.pending | none
    if target = context.object then
      let index ← StructuralArrayLifetime.restorationIndex selector context.cells.length
      let outgoing := (ArrayLocal.getAt context.cells index).getD none
      let expanded := context.cells ++ List.replicate (index+1-context.cells.length) none
      let prepared := setTask before who { before.tasks who with context := { context with
        cells := ArrayLocal.replace expanded index (some previous)
        pending := rest
        releases := outgoing.toList } }
      drainOne cfg who .guest prepared
    else none
  else none


/-- Remove one actual existing position, shifting only its structural view.
This prepares the two tasks' different final-release responsibilities. -/
def removeAt (cfg : Config) (who : Fin 2) (index : Nat) (before : State) : Option State := do
  if available cfg who before then
    let context := (before.tasks who).context
    let removed ← ArrayLocal.getAt context.cells index
    let remaining := context.cells.take index ++ context.cells.drop (index+1)
    let prepared := setTask before who { before.tasks who with context := { context with
      cells := remaining,releases := removed.toList } }
    drainOne cfg who .guest prepared
  else none

end PerlLocal.MultiTargetGuest
