import PerlLocal.ReferentDispatchSingleton
import PerlLocal.TaskFinalizerCapsule
import PerlLocal.StructuralArrayLifetime

/-! Bounded two-target construction under development. One scalar arena and
counter set; target rows and task capsules contain no heap snapshots. The new
representation's full invariant and singleton projection are separate work. -/
namespace PerlLocal.MultiTargetFinalization

inductive Target where
  | first | second
  deriving DecidableEq, Repr

def targetKeys : OwnershipCounters.Encoding Target where
  key := fun target => [match target with | .first => false | .second => true]
  injective := by intro left right same; cases left <;> cases right <;> first | rfl | cases same

structure Config where
  keys : OwnershipCounters.Encoding Nat
  handles : Target → WeakSlots.Handle
  distinctIndex : (handles .first).index ≠ (handles .second).index

/-- Full handle equality includes generation. Fixed nonreused generations are
admitted; native atomic weak upgrade and ID reuse are not supplied here. -/
def resolve (cfg : Config) (handle : WeakSlots.Handle) : Option Target :=
  if handle = cfg.handles .first then some .first else
    if handle = cfg.handles .second then some .second else none

structure Request where
  identity : Nat
  target : Target
  handle : WeakSlots.Handle
  ticket : Nat
  owner : Fin 2
  peer : Fin 2
  position : Nat
  deriving DecidableEq

inductive PeerStage where
  | needsPop | awaitingChild | afterPop
  deriving DecidableEq

structure PeerWork where
  request : Request
  stage : PeerStage

inductive ReturnSite where
  | guest
  | peer (request : Request)
  deriving DecidableEq

inductive CallbackMode where
  | starting | running | waiting (request : Request) | answered (request : Request)

structure Capsule where
  target : Target
  control : TaskFinalizerCapsule.Control 2
  mode : CallbackMode
  returnTo : ReturnSite

structure ObjectRow where
  live : Bool
  canonical : Option (List Nat)
  active : Option (MixedLifetimeFinalization.Ticket 2) := none

structure Task where
  binding : Nat
  argumentObserver : Option Nat := none
  context : StructuralArrayLifetime.Context
  callback : Option Capsule := none
  peerWork : Option PeerWork := none

def Task.roots (task : Task) : List Nat :=
  task.binding :: (task.context.roots ++ task.callback.toList.flatMap fun cap => cap.control.roots)

structure State where
  cells : CellOwners.Cells
  holders : OwnershipCounters.Table
  owners : OwnershipCounters.Table
  rows : Target → ObjectRow
  tasks : Fin 2 → Task
  selected : Fin 2
  readonly : List Nat := []
  nextTicket : Nat := 0
  nextRequest : Nat := 0
  dispatched : List Nat := []
  events : List WeakSlots.Event := []
  returned : List (Target × Nat × Fin 2) := []

def setRow (before : State) (target : Target) (row : ObjectRow) : State :=
  { before with rows := fun query => if query = target then row else before.rows query }

def setTask (before : State) (who : Fin 2) (task : Task) : State :=
  { before with tasks := fun query => if query = who then task else before.tasks query }

/-- Canonical children are held once per live object, not once per reference
or active callback. Private-retirement metadata adds no duplicate child roots. -/
def roots (state : State) : List Nat :=
  ([Target.first,.second].flatMap fun target => (state.rows target).canonical.getD []) ++
    ([0,1] : List (Fin 2)).flatMap fun who => (state.tasks who).roots

def weakAlive (cfg : Config) (state : State) (handle : WeakSlots.Handle) : Bool :=
  match resolve cfg handle with | none => false | some target => (state.rows target).live

/-- A durable nonowning observation survives removal of its callback capsule.
IDs do not reuse arena positions in this bounded representation. -/
def observedArgumentAlive (state : State) (who : Fin 2) : Bool :=
  match (state.tasks who).argumentObserver with
  | none => false
  | some cell => (CellOwners.lookup state.cells cell).isSome


def writable (state : State) (cell : Nat) : Bool := !(state.readonly.contains cell)

def acquireValue (cfg : Config) (value : WeakSlots.Value) (before : State) : Option State :=
  match value with
  | .strong handle => do
      let target ← resolve cfg handle
      if (before.rows target).live then
        some { before with owners := OwnershipCounters.acquire targetKeys before.owners target }
      else none
  | .weak _ => none
  | _ => some before

def fresh (cfg : Config) (value : WeakSlots.Value) (before : State) : Option State := do
  let after ← acquireValue cfg value before
  some { after with
    cells := before.cells ++ [some value]
    holders := OwnershipCounters.acquire cfg.keys before.holders before.cells.length }

def entryTicket (before : State) : MixedLifetimeFinalization.Ticket 2 := {
  identity := before.nextTicket,task := before.selected,argument := before.cells.length,continuation := none }

def entryCapsule (target : Target) (site : ReturnSite) (before : State) : Capsule := {
  target
  control := {
    invocation := some before.cells.length,arguments := [before.cells.length],argumentFrames := [],weakArgument := (before.tasks before.selected).argumentObserver
    waiting := none,awaitingStart := true,code := [.observe,.clear,.finish],next := 0
    ticket := before.nextTicket,task := before.selected,paused := false,done := false }
  mode := .starting
  returnTo := site }

/-- A callback slot is checked before publishing any argument, target guard,
frontier or event. Same-task nested callbacks are outside this bounded gate. -/
def beginEpisode (cfg : Config) (target : Target) (site : ReturnSite) (before : State) : Option State := do
  if (before.rows target).active.isSome || (before.tasks before.selected).callback.isSome then none else
    let argument := before.cells.length
    let allocated ← fresh cfg (.strong (cfg.handles target)) before
    let observed := (((before.rows target).canonical.bind (fun cells => cells.head?.bind (CellOwners.lookup before.cells))).bind
      (fun value => match value with | .text text => some text | _ => none)).map WeakSlots.Observed.text |>.getD .undef
    let ticket := entryTicket before
    let cap := entryCapsule target site before
    let after := setTask (setRow allocated target { before.rows target with active := some ticket }) before.selected
      { before.tasks before.selected with callback := some cap }
    some { after with
      holders := OwnershipCounters.acquire cfg.keys allocated.holders argument
      readonly := argument :: before.readonly
      nextTicket := before.nextTicket+1
      dispatched := before.dispatched ++ [ticket.identity]
      events := before.events ++ [.destroy (cfg.handles target) observed] }

def dispatch (cfg : Config) (site : ReturnSite) (value : WeakSlots.Value) (before : State) : Option State := do
  let released ← ReferentDispatch.release targetKeys (resolve cfg) (fun target => (before.rows target).active.isSome) value before.owners
  let after := { before with owners := released.objects }
  match released.action with
  | .begin target => beginEpisode cfg target site after
  | _ => some after

/-- Prepare an immutable detachment result, then publish only the complete
successful transition. None publishes no partially detached scalar or debt.
Native mutation must implement this atomic boundary or preflight before writes. -/
def dropCell (cfg : Config) (site : ReturnSite) (cell : Nat) (before : State) : Option State := do
  let detached ← CellArenaLaws.kernel cfg.keys before.holders cell before.cells
  let after := { before with cells := detached.storage,holders := detached.holders }
  match detached.detached with | none => some after | some value => dispatch cfg site value after

/-- The public transition boundary retains the input on unsupported failure.
No callback/event prefix is exposed by a rejected immutable preparation. -/
def commitDrop (cfg : Config) (site : ReturnSite) (cell : Nat) (before : State) : State :=
  (dropCell cfg site cell before).getD before

theorem admitted_full_handles_resolve_to_their_own_target_rows (cfg : Config) (target : Target) :
    resolve cfg (cfg.handles target) = some target := by
  cases target with
  | first => simp only [resolve,↓reduceIte]
  | second =>
      have different : cfg.handles .second ≠ cfg.handles .first := by
        intro same
        exact cfg.distinctIndex (congrArg WeakSlots.Handle.index same).symm
      simp only [resolve,different,↓reduceIte]

theorem unknown_or_wrong_generation_handles_cannot_select_an_admitted_row
    (cfg : Config) (handle : WeakSlots.Handle)
    (first : handle ≠ cfg.handles .first) (second : handle ≠ cfg.handles .second) : resolve cfg handle = none := by
  simp only [resolve,first,second,↓reduceIte]

theorem a_rejected_drop_publishes_no_partial_state_or_release_debt
    (cfg : Config) (site : ReturnSite) (cell : Nat) (before : State)
    (rejected : dropCell cfg site cell before = none) : commitDrop cfg site cell before = before := by
  simp only [commitDrop,rejected,Option.getD_none]

end PerlLocal.MultiTargetFinalization
