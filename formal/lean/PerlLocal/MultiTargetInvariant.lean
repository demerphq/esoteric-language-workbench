import PerlLocal.MultiTargetMessaging

/-! Global proof predicates. These inventory folds/checks are specifications,
not extra mutable ledgers or operational root censuses. Preservation for all
commands is distinct from certificates for one executed construction. -/
namespace PerlLocal.MultiTargetInvariant
open MultiTargetFinalization

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl

local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

structure Ownership (cfg : Config) (state : State) : Prop where
  counted : ∀ cell, OwnershipCounters.get cfg.keys state.holders cell =
    OwnershipCounters.occurrences cell (MultiTargetFinalization.roots state)
  occupied : CellArenaLaws.Coherent cfg.keys state.cells state.holders
  objects : ∀ target, OwnershipCounters.get targetKeys state.owners target = CellOwners.cellCount (cfg.handles target) state.cells
  live : ∀ target, (state.rows target).live = decide
    (0 < CellOwners.cellCount (cfg.handles target) state.cells ∨ (state.rows target).active.isSome = true)
  canonical : ∀ target, (state.rows target).canonical.isSome = (state.rows target).live

def observerBound (state : State) : Option Nat → Bool
  | none => true | some cell => decide (cell < state.cells.length)

def requestAligned (cfg : Config) (state : State) (who : Fin 2) (cap : Capsule) (request : Request) : Bool :=
  decide (request.target = cap.target ∧ request.handle = cfg.handles cap.target ∧ request.ticket = cap.control.ticket ∧
    request.owner = who ∧ request.peer ≠ who ∧ request.position = cap.control.next ∧ request.identity < state.nextRequest)

/-- Both directions are checked: every active row names its unique task slot,
and every task capsule is authorized by its own target's actual active row. -/
def guardsAndCapsules (cfg : Config) (state : State) : Bool :=
  ([Target.first,.second].all fun target => match (state.rows target).active with
    | none => true
    | some ticket => match (state.tasks ticket.task).callback with
      | none => false
      | some cap => decide (cap.target = target ∧ cap.control.ticket = ticket.identity ∧ cap.control.task = ticket.task ∧ ticket.identity ∈ state.dispatched)) &&
  (([0,1] : List (Fin 2)).all fun who => match (state.tasks who).callback with
    | none => true
    | some cap => MultiTargetCallback.associated cfg state who cap && observerBound state cap.control.weakArgument &&
        decide (cap.control.weakArgument = (state.tasks who).argumentObserver ∧ cap.control.next ≤ 2 ∧ cap.control.argumentFrames = [] ∧ cap.control.waiting = none ∧
          cap.control.arguments = if cap.control.next < 2 then cap.control.invocation.toList else []) &&
        match cap.mode with
        | .starting => cap.control.awaitingStart && !cap.control.paused && decide (cap.control.next = 0)
        | .running => !cap.control.awaitingStart && !cap.control.paused
        | .waiting request | .answered request =>
            !cap.control.awaitingStart && cap.control.paused && decide (cap.control.next = 1) && requestAligned cfg state who cap request)

def domain (cfg : Config) (state : State) : Bool :=
  (state.cells.all fun entry => match entry with
    | some (.strong handle) => (MultiTargetFinalization.resolve cfg handle).isSome
    | _ => true) &&
  ([Target.first,.second].all fun target => ((state.rows target).canonical.getD []).all fun cell =>
    MixedLifetime.noStrongPayload (CellOwners.lookup state.cells cell)) &&
  (state.readonly.all fun cell => decide (cell < state.cells.length)) &&
  (([0,1] : List (Fin 2)).all fun who =>
    let context := (state.tasks who).context
    observerBound state (state.tasks who).argumentObserver && decide (0 < context.aliases ∧ context.releases = []) && observerBound state context.scalarObserver &&
      (MultiTargetFinalization.resolve cfg context.object).isNone &&
      (context.pending.all fun frame => match frame with
        | .array target _ _ => decide (target = context.object) | .hash _ => false)) &&
  (([0,1] : List (Fin 2)).flatMap (fun who => (state.tasks who).roots)).all (fun parent =>
    ([Target.first,.second].flatMap fun target => (state.rows target).canonical.getD []).all fun child => decide (parent ≠ child))

def peerWorkForward (cfg : Config) (state : State) : Bool :=
  ([0,1] : List (Fin 2)).all fun who => match (state.tasks who).peerWork with
  | none => true
  | some work => decide (work.request.peer = who) && MultiTargetPeerOperation.matchingWaitingRequest cfg work.request state &&
      match work.stage with
      | .needsPop | .afterPop => (state.tasks who).callback.isNone
      | .awaitingChild => match (state.tasks who).callback with
        | none => false
        | some child => decide (child.returnTo = .peer work.request ∧ child.target ≠ work.request.target)

/-- A parked owner has actual matching peer work; a child returning to peer
work is itself the active child of that exact awaitingChild record. -/
def peerContinuations (cfg : Config) (state : State) : Bool :=
  peerWorkForward cfg state && (([0,1] : List (Fin 2)).all fun who => match (state.tasks who).callback with
    | none => true
    | some cap =>
      (match cap.mode with
        | .waiting request => match (state.tasks request.peer).peerWork with
          | none => false | some work => decide (work.request = request)
        | .answered request => (state.tasks request.peer).peerWork.isNone
        | _ => true) &&
      (match cap.returnTo with
        | .guest => (state.tasks who).peerWork.isNone
        | .peer request => match (state.tasks who).peerWork with
          | none => false
          | some work => decide (work.request = request ∧ work.stage = .awaitingChild ∧ request.peer = who)))

/-- This bounded scheduler hands execution to only the selected runnable
capsule. Parked/answered capsules keep their roots without owning selection. -/
def scheduler (state : State) : Bool :=
  ([0,1] : List (Fin 2)).all fun who => match (state.tasks who).callback with
    | none => true
    | some cap => match cap.mode with
      | .starting | .running => decide (state.selected = who)
      | _ => true

/-- Started episodes are partitioned into current target guards and completed
returns. Completion order may differ from dispatch order. -/
def episodeIdentities (state : State) : List Nat :=
  ([Target.first,.second].filterMap fun target => ((state.rows target).active.map fun ticket => ticket.identity)) ++
    state.returned.map (fun entry => entry.2.1)

def publication (state : State) : Bool :=
  decide ((episodeIdentities state).Pairwise (fun first second => first ≠ second)) &&
    decide ((episodeIdentities state).length = state.dispatched.length) &&
      (episodeIdentities state).all (fun identity => decide (identity ∈ state.dispatched))


structure Valid (cfg : Config) (state : State) : Prop where
  ownership : Ownership cfg state
  guards : guardsAndCapsules cfg state = true
  domain : domain cfg state = true
  peers : peerContinuations cfg state = true
  scheduler : scheduler state = true
  publication : publication state = true
  history : state.dispatched.Pairwise (fun first second => first ≠ second) ∧
    ∀ ticket, ticket ∈ state.dispatched → ticket < state.nextTicket

end PerlLocal.MultiTargetInvariant
