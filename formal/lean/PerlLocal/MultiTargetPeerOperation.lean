import PerlLocal.MultiTargetFinalizationLaws

/-! The whole peer pop is one publication boundary. Its prepared context owns
the removed holder in the existing release queue. A failed later dispatch
publishes neither the pop nor an advanced pending-peer continuation. -/
namespace PerlLocal.MultiTargetPeerOperation
open MultiTargetFinalization

def matchingWaitingRequest (cfg : Config) (request : Request) (before : State) : Bool :=
  match (before.tasks request.owner).callback with
  | none => false
  | some cap => match cap.mode with
    | .waiting saved => match (before.rows request.target).active with
      | none => false
      | some ticket => decide (saved = request ∧ request.handle = cfg.handles request.target ∧ cap.target = request.target ∧
          cap.control.task = request.owner ∧ cap.control.ticket = request.ticket ∧ cap.control.next = request.position ∧
          ticket.identity = request.ticket ∧ ticket.task = request.owner) && cap.control.paused && !cap.control.awaitingStart
    | _ => false

/-- This is internal preparation, not an exposed guest transition. Moving the
removed position into Context.releases preserves its actual owning occurrence. -/
def prepare (cfg : Config) (request : Request) (before : State) : Option State := do
  if (before.tasks request.peer).callback.isSome then none else
    if matchingWaitingRequest cfg request before &&
        decide (before.selected = request.peer ∧ request.peer ≠ request.owner) then
      let work ← (before.tasks request.peer).peerWork
      if work.request = request ∧ work.stage = .needsPop then
        let context := (before.tasks request.peer).context
        if context.releases.isEmpty && decide (0 < context.aliases) then
          let (remaining,removed) ← StructuralArrayLifetime.removeLast context.cells
          some (setTask before request.peer { before.tasks request.peer with
            context := { context with cells := remaining,releases := removed.toList }
            peerWork := some { request := work.request,stage := .awaitingChild } })
        else none
      else none
    else none

def readyToReply (request : Request) (state : State) : State :=
  setTask state request.peer { state.tasks request.peer with peerWork := some { request,stage := .afterPop } }

/-- The supplied return site is selected by matched actual pending work above.
A B callback keeps awaitingChild; only its eventual return may advance it. -/
def pop (cfg : Config) (request : Request) (before : State) : Option State := do
  let prepared ← prepare cfg request before
  match (prepared.tasks request.peer).context.releases with
  | [] => some (readyToReply request prepared)
  | [cell] =>
      let task := prepared.tasks request.peer
      let staged := setTask prepared request.peer { task with context := { task.context with releases := [] } }
      let after ← MultiTargetFinalization.dropCell cfg (.peer request) cell staged
      if (after.tasks request.peer).callback.isSome then some after else some (readyToReply request after)
  | _ => none

/-- Explicit failure projection only; callers retain the Option status. -/
def commitPop (cfg : Config) (request : Request) (before : State) : State :=
  (pop cfg request before).getD before

theorem an_already_busy_peer_cannot_publish_a_view_pop_or_pending_work_change
    (cfg : Config) (request : Request) (before : State)
    (busy : (before.tasks request.peer).callback.isSome = true) :
    pop cfg request before = none ∧ commitPop cfg request before = before := by
  have rejected : pop cfg request before = none := by
    simp only [pop,prepare,busy,↓reduceIte,Bind.bind,Option.bind_none]
  exact ⟨rejected,by simp only [commitPop,rejected,Option.getD_none]⟩

theorem failure_after_preparing_the_actual_pop_keeps_the_entire_prepop_source
    (cfg : Config) (request : Request) (before prepared : State) (cell : Nat)
    (preparation : prepare cfg request before = some prepared)
    (queue : (prepared.tasks request.peer).context.releases = [cell])
    (rejected : MultiTargetFinalization.dropCell cfg (.peer request) cell
      (setTask prepared request.peer { prepared.tasks request.peer with
        context := { (prepared.tasks request.peer).context with releases := [] } }) = none) :
    pop cfg request before = none ∧ commitPop cfg request before = before := by
  have whole : pop cfg request before = none := by
    simp only [pop,preparation,Bind.bind,Option.bind_some,queue,rejected,Option.bind_none]
  exact ⟨whole,by simp only [commitPop,whole,Option.getD_none]⟩

end PerlLocal.MultiTargetPeerOperation
