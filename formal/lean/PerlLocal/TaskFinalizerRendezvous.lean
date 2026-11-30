import PerlLocal.TaskFinalizerPeerWrite
import PerlLocal.TaskStructuralViews

/-! One target episode and one task-owned capsule, with a real peer request
and acknowledgement. Only guarded plain peer writes are admitted; no second
death, general mailbox, fairness or cancellation protocol is claimed. -/
namespace PerlLocal.TaskFinalizerRendezvous
open TaskFinalizerCapsule MixedLifetimeCallbackCursor

structure Request where
  identity : Nat
  ticket : Nat
  owner : Fin 2
  peer : Fin 2
  position : Nat

inductive Mode where
  | running
  | waiting (request : Request)
  | answered (request : Request)
  | finished

/-- Nonowning observations. Recorded text is a value observation, not an
additional scalar holder; target IDs and PC/ticket metadata own nothing. -/
inductive Event where
  | requested (identity position : Nat) (localText : String) (argumentTarget : Option WeakSlots.Handle)
  | replied (identity : Nat) (localText : String)
  | resumed (identity position : Nat) (localText : String)
  | instruction (position : Nat)

structure Pool where
  state : Packed 2
  contexts : Fin 2 → StructuralArrayLifetime.Context
  mode : Mode := .running
  nextRequest : Nat := 0
  events : List Event := []

def retained (pool : Pool) : List Nat := (pool.contexts 0).roots ++ (pool.contexts 1).roots

def Boundary (cfg : MixedLifetime.Config) (pool : Pool) : Prop :=
  FramedWellFormed cfg (retained pool) (focus pool.state.shared pool.state.control)

def readAt (pool : Pool) (who : Fin 2) (index : Nat) : Option WeakSlots.Value := do
  let some cell ← ArrayLocal.getAt (pool.contexts who).cells index | none
  CellOwners.lookup pool.state.shared.memory.cells cell

def readText (pool : Pool) (who : Fin 2) (index : Nat) : Option String := do
  let .text text ← readAt pool who index | none
  some text

def argumentTarget (pool : Pool) : Option WeakSlots.Handle := do
  let .strong target ← MixedLifetimeFinalization.readArgument (focus pool.state.shared pool.state.control).runtime 0 | none
  some target

/-- The shared active record is the target guard. A capsule cannot create
another episode merely by supplying a matching-looking program counter. -/
def associated (pool : Pool) : Bool :=
  match pool.state.shared.active with
  | none => false
  | some ticket => decide (ticket.identity = pool.state.control.ticket ∧ ticket.task = pool.state.control.task) &&
      !pool.state.control.done && !pool.state.control.awaitingStart

def requestMatches (pool : Pool) (request : Request) : Bool :=
  associated pool && decide (request.ticket = pool.state.control.ticket ∧ request.owner = pool.state.control.task ∧
    request.position = pool.state.control.next ∧ request.peer ≠ request.owner)

/-- Consumes running mode; the only capsule is parked and the peer is selected.
No saved heap is installed. The request carries the exact active ticket/PC. -/
def requestPeer (peer : Fin 2) (before : Pool) : Option Pool := do
  match before.mode with
  | .running =>
      if associated before && !before.state.control.paused &&
          decide (before.state.shared.memory.selected = before.state.control.task ∧ peer ≠ before.state.control.task) then
        let text ← readText before before.state.control.task 0
        let request : Request := {
          identity := before.nextRequest
          ticket := before.state.control.ticket
          owner := before.state.control.task
          peer
          position := before.state.control.next }
        let state := selectPeer peer { before.state with control := { before.state.control with paused := true } }
        some { before with
          state
          mode := .waiting request
          nextRequest := before.nextRequest+1
          events := before.events ++ [.requested request.identity request.position text (argumentTarget before)] }
      else none
  | _ => none

/-- Only the selected requested peer can acknowledge, and only after publishing
an actual allowed write through its own admitted structural view. -/
def reply (index : Nat) (text : String) (before : Pool) : Option Pool := do
  match before.mode with
  | .waiting request =>
      if requestMatches before request && before.state.control.paused &&
          decide (before.state.shared.memory.selected = request.peer) then
        let peerText ← readText before request.peer 0
        let some cell ← ArrayLocal.getAt (before.contexts request.peer).cells index | none
        let state ← TaskFinalizerPeerWrite.publish cell text before.state
        some { before with
          state
          mode := .answered request
          events := before.events ++ [.replied request.identity peerText] }
      else none
  | _ => none

/-- Transport entry matches the actual request identity before acknowledging.
Ticket and PC may remain unchanged across several successive waits. -/
def deliver (identity index : Nat) (text : String) (before : Pool) : Option Pool :=
  match before.mode with
  | .waiting request => if identity = request.identity then reply index text before else none
  | _ => none

/-- Acknowledgement is consumed once. The current shared heap is retained;
only scheduler selection and the capsule pause bit change. -/
def resumeOwner (before : Pool) : Option Pool := do
  match before.mode with
  | .answered request =>
      if requestMatches before request && before.state.control.paused then
        let text ← readText before request.owner 0
        let state := selectPeer request.owner { before.state with control := { before.state.control with paused := false } }
        some { before with
          state
          mode := .running
          events := before.events ++ [.resumed request.identity before.state.control.next text] }
      else none
  | _ => none

/-- A delivered acknowledgement must name the answered request, even if an
older request used exactly the same target ticket and instruction position. -/
def resumeFromAck (identity : Nat) (before : Pool) : Option Pool :=
  match before.mode with
  | .answered request => if identity = request.identity then resumeOwner before else none
  | _ => none

/-- Existing native code executes only in running owner mode. Returned current
heap/control replace the authoritative pair; no second runnable copy is stored. -/
def tick (cfg : MixedLifetime.Config) (before : Pool) : Option Pool := do
  match before.mode with
  | .running =>
      if associated before && decide (before.state.shared.memory.selected = before.state.control.task) then
        let cursor ← MixedLifetimeCallbackCursor.tick cfg (focus before.state.shared before.state.control)
        some { before with
          state := pack cursor
          mode := if cursor.done then .finished else .running
          events := before.events ++ [.instruction before.state.control.next] }
      else none
  | _ => none

/-- A release cannot expose ordinary owner execution before the actual native
callback return. This is a continuation-return gate, not a guest interpreter. -/
def guestReturn (before : Pool) : Option (MixedLifetimeFinalization.Runtime 2) :=
  match before.mode with
  | .finished => if before.state.control.done && before.state.shared.active.isNone then
      some (focus before.state.shared before.state.control).runtime else none
  | _ => none

theorem waiting_for_a_peer_blocks_owner_instruction_and_guest_return
    (cfg : MixedLifetime.Config) (before : Pool) (request : Request) (waiting : before.mode = .waiting request) :
    tick cfg before = none ∧ guestReturn before = none ∧ resumeOwner before = none := by
  simp only [tick,guestReturn,resumeOwner,waiting,and_self]

theorem an_answered_request_cannot_receive_another_reply (before : Pool) (request : Request)
    (answered : before.mode = .answered request) (index : Nat) (text : String) : reply index text before = none := by
  simp only [reply,answered]

theorem running_owner_cannot_consume_a_second_resume (before : Pool) (running : before.mode = .running) :
    resumeOwner before = none := by simp only [resumeOwner,running]


inductive Action where
  | tick | request (peer : Fin 2) | reply (identity index : Nat) (text : String) | resume (identity : Nat)

def execute (cfg : MixedLifetime.Config) : Action → Pool → Option Pool
  | .tick,before => tick cfg before
  | .request peer,before => requestPeer peer before
  | .reply identity index text,before => deliver identity index text before
  | .resume identity,before => resumeFromAck identity before

/-- A single state-threaded schedule is authoritative. Reusing an old
mathematical state is not another live scheduler registration. -/
def run (cfg : MixedLifetime.Config) : List Action → Pool → Option Pool
  | [],before => some before
  | action :: rest,before => (execute cfg action before).bind (run cfg rest)

end PerlLocal.TaskFinalizerRendezvous
