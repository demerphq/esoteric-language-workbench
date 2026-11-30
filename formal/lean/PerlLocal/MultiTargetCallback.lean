import PerlLocal.MultiTargetPeerOperationLaws

/-! Fixed observe/clear/finish callbacks on the shared two-target arena.
Private native views and same-task nested callback entry remain unsupported.
Internal return helpers are not standalone source operations. -/
namespace PerlLocal.MultiTargetCallback
open MultiTargetFinalization MultiTargetPeerOperation

/-- Check the actual target row, ticket, owner, invocation payload and readonly
scalar. Another object's guard cannot authorize this task's instruction. -/
def associated (cfg : Config) (before : State) (who : Fin 2) (cap : Capsule) : Bool :=
  match (before.rows cap.target).active with
  | none => false
  | some ticket => decide (ticket.identity = cap.control.ticket ∧ cap.control.code = [.observe,.clear,.finish] ∧ ticket.task = who ∧ cap.control.task = who ∧
      cap.control.invocation = some ticket.argument ∧
      CellOwners.lookup before.cells ticket.argument = some (.strong (cfg.handles cap.target))) &&
      !writable before ticket.argument && !cap.control.done

def setCapsule (before : State) (who : Fin 2) (cap : Capsule) : State :=
  setTask before who { before.tasks who with callback := some cap }

def start (cfg : Config) (who : Fin 2) (before : State) : Option State := do
  let cap ← (before.tasks who).callback
  match cap.mode with
  | .starting =>
      if associated cfg before who cap && cap.control.awaitingStart && decide (before.selected = who) then
        some (setCapsule before who { cap with mode := .running,control := { cap.control with awaitingStart := false } })
      else none
  | _ => none

/-- Internal actual argument removal. Invocation ownership remains independent
until finish; failure exposes no partly cleared argument array to the caller. -/
def clearArguments (cfg : Config) (who : Fin 2) : Nat → State → Option State
  | 0,before => do
      let cap ← (before.tasks who).callback
      if cap.control.arguments = [] then some before else none
  | fuel+1,before => do
      let cap ← (before.tasks who).callback
      match cap.control.arguments with
      | [] => some before
      | cell :: rest =>
          let staged := setCapsule before who { cap with control := { cap.control with arguments := rest } }
          let after ← dropCell cfg cap.returnTo cell staged
          clearArguments cfg who fuel after

/-- Canonical children in this fragment are plain, so retirement cannot start
another callback through this helper. Actual holder multiplicity is retained. -/
def releasePlainMany (cfg : Config) : List Nat → State → Option State
  | [],before => some before
  | cell :: rest,before => do
      let detached ← CellArenaLaws.kernel cfg.keys before.holders cell before.cells
      match detached.detached with
      | some (.strong _) => none
      | _ => releasePlainMany cfg rest { before with cells := detached.storage,holders := detached.holders }

/-- Internal return dispatch. The public finish must supply its actual saved
capsule; callback/target guard removal precedes this exact caller handoff. -/
def completeReturn (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State) : Option State := do
  if (before.tasks who).callback.isSome || (before.rows cap.target).active.isSome then none else
    let completed := { before with returned := before.returned ++ [(cap.target,cap.control.ticket,who)] }
    match cap.returnTo with
    | .guest => if (before.tasks who).peerWork.isNone then some completed else none
    | .peer request =>
        if matchingWaitingRequest cfg request before && decide (request.peer = who ∧ who ≠ request.owner) then
          let work ← (before.tasks who).peerWork
          if work.request = request ∧ work.stage = .awaitingChild then
            some (setTask completed who { before.tasks who with peerWork := some { request,stage := .afterPop } })
          else none
        else none

/-- Finish uses the current shared arena and actual invocation. Rescued owners
keep the target/canonical children live; only zero-owner retirement drops them. -/
def finish (cfg : Config) (who : Fin 2) (before : State) : Option State := do
  let cap ← (before.tasks who).callback
  if associated cfg before who cap && decide (before.selected = who ∧ cap.control.next = 2 ∧
      cap.control.arguments = [] ∧ cap.control.argumentFrames = [] ∧ cap.control.waiting = none) &&
      !cap.control.awaitingStart && !cap.control.paused then
    match cap.mode with
    | .running =>
        let cell ← cap.control.invocation
        let staged := setCapsule before who { cap with control := { cap.control with invocation := none } }
        let released ← dropCell cfg cap.returnTo cell staged
        let returned ←
          if OwnershipCounters.get targetKeys released.owners cap.target = 0 then do
            let children ← (released.rows cap.target).canonical
            let detached := setRow released cap.target { released.rows cap.target with canonical := none }
            let cleared ← releasePlainMany cfg children detached
            some (setRow cleared cap.target { cleared.rows cap.target with live := false,active := none })
          else some (setRow released cap.target { released.rows cap.target with active := none })
        let after := setTask returned who { returned.tasks who with callback := none }
        completeReturn cfg who cap after
    | _ => none
  else none

/-- Only this bounded instruction tape is admitted. Every operation rereads its
actual task slot instead of accepting a historical cursor supplied by a caller. -/
def tick (cfg : Config) (who : Fin 2) (before : State) : Option State := do
  let cap ← (before.tasks who).callback
  match cap.mode with
  | .running =>
      if associated cfg before who cap && decide (before.selected = who) &&
          !cap.control.awaitingStart && !cap.control.paused then
        match cap.control.next with
        | 0 =>
            let cell ← cap.control.arguments.head?
            let _ ← CellOwners.lookup before.cells cell
            some (setTask before who { before.tasks who with
              callback := some { cap with control := { cap.control with weakArgument := some cell,next := 1 } }
              argumentObserver := some cell })
        | 1 => do
            let after ← clearArguments cfg who cap.control.arguments.length before
            let current ← (after.tasks who).callback
            some (setCapsule after who { current with control := { current.control with next := 2 } })
        | 2 => finish cfg who before
        | _ => none
      else none
  | _ => none

end PerlLocal.MultiTargetCallback
