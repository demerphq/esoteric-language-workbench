import PerlLocal.MultiTargetCallbackLaws

/-! Request, actual post-child peer write/reply and identity-checked owner
resume. Messages carry metadata; they do not duplicate callback roots/heap. -/
namespace PerlLocal.MultiTargetMessaging
open MultiTargetFinalization MultiTargetPeerOperation MultiTargetCallback

def requestPeer (cfg : Config) (who peer : Fin 2) (before : State) : Option State := do
  let cap ← (before.tasks who).callback
  match cap.mode with
  | .running =>
      if associated cfg before who cap && decide (before.selected = who ∧ cap.control.next = 1 ∧ who ≠ peer) &&
          !cap.control.awaitingStart && !cap.control.paused &&
          (before.tasks peer).callback.isNone && (before.tasks peer).peerWork.isNone then
        let request : Request := {
          identity := before.nextRequest
          target := cap.target
          handle := cfg.handles cap.target
          ticket := cap.control.ticket
          owner := who
          peer
          position := cap.control.next }
        let parked := setCapsule before who { cap with mode := .waiting request,control := { cap.control with paused := true } }
        let after := setTask parked peer { parked.tasks peer with peerWork := some { request,stage := .needsPop } }
        some { after with selected := peer,nextRequest := before.nextRequest+1 }
      else none
  | _ => none

/-- Child completion must already have returned this peer to afterPop. Access
uses the actual peer view and loaded scalar; target owners are never copied. -/
def reply (cfg : Config) (request : Request) (index : Nat) (text : String) (before : State) : Option State := do
  if (before.tasks request.peer).callback.isSome then none else
    if matchingWaitingRequest cfg request before && decide (before.selected = request.peer) then
      let work ← (before.tasks request.peer).peerWork
      if work.request = request ∧ work.stage = .afterPop then
        let cap ← (before.tasks request.owner).callback
        if associated cfg before request.owner cap then
          let some cell ← ArrayLocal.getAt (before.tasks request.peer).context.cells index | none
          let old ← CellOwners.lookup before.cells cell
          if MixedLifetime.noStrongPayload (some old) && writable before cell then
            let written := { before with cells := before.cells.set cell (some (.text text)) }
            let answered := setCapsule written request.owner { cap with mode := .answered request }
            some (setTask answered request.peer { answered.tasks request.peer with peerWork := none })
          else none
        else none
      else none
    else none

/-- Match the full actual request, including transport ID, full target handle,
owner, ticket and saved PC. The shared frontier may have advanced under B. -/
def resumeMatched (cfg : Config) (request : Request) (before : State) : Option State := do
  let cap ← (before.tasks request.owner).callback
  match cap.mode with
  | .answered saved =>
      if decide (saved = request ∧ cap.target = request.target ∧ request.handle = cfg.handles cap.target ∧
          cap.control.ticket = request.ticket ∧ cap.control.next = request.position ∧ request.peer ≠ request.owner) &&
          associated cfg before request.owner cap && cap.control.paused && !cap.control.awaitingStart then
        let after := setCapsule before request.owner { cap with mode := .running,control := { cap.control with paused := false } }
        some { after with selected := request.owner }
      else none
  | _ => none

/-- Scheduler handoff is separate from identity matching. An answered owner
cannot steal selection from a peer's newly active callback or pending work. -/
def peerReadyToHandoff (request : Request) (before : State) : Bool :=
  decide (before.selected = request.peer) && (before.tasks request.peer).callback.isNone &&
    (before.tasks request.peer).peerWork.isNone

def resumeAck (cfg : Config) (request : Request) (before : State) : Option State :=
  if peerReadyToHandoff request before then resumeMatched cfg request before else none


theorem an_unfinished_peer_child_blocks_reply_publication
    (cfg : Config) (request : Request) (index : Nat) (text : String) (before : State)
    (busy : (before.tasks request.peer).callback.isSome = true) : reply cfg request index text before = none := by
  simp only [reply,busy,↓reduceIte]

theorem a_waiting_owner_cannot_resume_before_its_actual_reply
    (cfg : Config) (request : Request) (cap : Capsule) (before : State)
    (stored : (before.tasks request.owner).callback = some cap) (waiting : cap.mode = .waiting request) :
    resumeAck cfg request before = none := by
  unfold resumeAck
  split
  · simp only [resumeMatched,stored,Bind.bind,Option.bind_some,waiting]
  · rfl

theorem successful_resume_keeps_the_current_shared_storage_and_ticket_frontier
    (cfg : Config) (request : Request) (before after : State)
    (completed : resumeAck cfg request before = some after) :
    after.cells = before.cells ∧ after.holders = before.holders ∧ after.owners = before.owners ∧
      after.rows = before.rows ∧ after.nextTicket = before.nextTicket ∧ after.dispatched = before.dispatched ∧
      after.nextRequest = before.nextRequest ∧ after.selected = request.owner ∧
      ∃ cap, (before.tasks request.owner).callback = some cap ∧
        (after.tasks request.owner).callback = some { cap with mode := .running,control := { cap.control with paused := false } } := by
  unfold resumeAck at completed
  split at completed
  ·
    unfold resumeMatched at completed
    simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨cap,stored,completed⟩ := completed
    cases mode : cap.mode <;> simp only [mode] at completed
    all_goals first | cases completed | skip
    split at completed
    · cases completed
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,cap,stored,by simp only [setCapsule,setTask,↓reduceIte]⟩
    · cases completed

  · cases completed


theorem a_successful_ack_handoff_requires_the_selected_peer_to_be_idle
    (cfg : Config) (request : Request) (before after : State)
    (completed : resumeAck cfg request before = some after) :
    before.selected = request.peer ∧ (before.tasks request.peer).callback = none ∧ (before.tasks request.peer).peerWork = none := by
  unfold resumeAck at completed
  split at completed
  · rename_i ready
    simp only [peerReadyToHandoff,Bool.and_eq_true] at ready
    exact ⟨of_decide_eq_true ready.1.1,Option.isNone_iff_eq_none.mp ready.1.2,Option.isNone_iff_eq_none.mp ready.2⟩
  · cases completed

end PerlLocal.MultiTargetMessaging
