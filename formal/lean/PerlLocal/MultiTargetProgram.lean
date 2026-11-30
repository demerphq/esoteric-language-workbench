import PerlLocal.MultiTargetGuest

/-! A trusted state-threaded schedule. Individual actions have actual authority
and phase guards; this adapter does not install historical snapshots. -/
namespace PerlLocal.MultiTargetProgram
open MultiTargetFinalization

inductive Action where
  | localize (who : Fin 2) (selector : ArrayLocal.Selector) (text : String)
  | select (who : Fin 2)
  | pop (who : Fin 2)
  | removeAt (who : Fin 2) (index : Nat)
  | start (who : Fin 2)
  | tick (who : Fin 2)
  | request (who peer : Fin 2)
  | peerPop (request : Request)
  | reply (request : Request) (index : Nat) (text : String)
  | resume (request : Request)
  | leave (who : Fin 2)

def execute (cfg : Config) : Action → State → Option State
  | .localize who selector text,before => MultiTargetGuest.localize cfg who selector text before
  | .select who,before => MultiTargetGuest.select who before
  | .pop who,before => MultiTargetGuest.pop cfg who before
  | .removeAt who index,before => MultiTargetGuest.removeAt cfg who index before
  | .start who,before => MultiTargetCallback.start cfg who before
  | .tick who,before => MultiTargetCallback.tick cfg who before
  | .request who peer,before => MultiTargetMessaging.requestPeer cfg who peer before
  | .peerPop request,before => MultiTargetPeerOperation.pop cfg request before
  | .reply request index text,before => MultiTargetMessaging.reply cfg request index text before
  | .resume request,before => MultiTargetMessaging.resumeAck cfg request before
  | .leave who,before => MultiTargetGuest.leave cfg who before

def run (cfg : Config) : List Action → State → Option State
  | [],before => some before
  | action :: rest,before => (execute cfg action before).bind (run cfg rest)

end PerlLocal.MultiTargetProgram
