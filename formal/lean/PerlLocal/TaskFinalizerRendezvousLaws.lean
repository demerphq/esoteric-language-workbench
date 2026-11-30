import PerlLocal.TaskFinalizerRendezvous

namespace PerlLocal.TaskFinalizerRendezvousLaws
open TaskFinalizerRendezvous TaskFinalizerCapsule MixedLifetimeCallbackCursor

theorem associated_capsule_names_the_actual_active_episode (before : Pool)
    (matched : associated before = true) :
    ∃ ticket, before.state.shared.active = some ticket ∧ ticket.identity = before.state.control.ticket ∧
      ticket.task = before.state.control.task ∧ before.state.control.done = false ∧
      before.state.control.awaitingStart = false := by
  cases active : before.state.shared.active with
  | none => simp only [associated,active] at matched; cases matched
  | some ticket =>
      simp only [associated,active,Bool.and_eq_true,Bool.not_eq_true'] at matched
      have identity := of_decide_eq_true matched.1.1
      exact ⟨ticket,rfl,identity.1,identity.2,matched.1.2,matched.2⟩

theorem successful_request_preserves_full_boundary_and_parks_the_actual_position
    (cfg : MixedLifetime.Config) (peer : Fin 2) (before after : Pool)
    (valid : Boundary cfg before) (completed : requestPeer peer before = some after) :
    Boundary cfg after ∧ after.state.control.next = before.state.control.next ∧
      after.state.shared.memory.cells = before.state.shared.memory.cells ∧
      after.state.shared.active = before.state.shared.active ∧ after.state.control.paused = true ∧
      ∃ request, after.mode = .waiting request ∧ request.ticket = before.state.control.ticket ∧
        request.owner = before.state.control.task ∧ request.peer = peer ∧ request.position = before.state.control.next := by
  unfold requestPeer at completed
  cases mode : before.mode <;> simp only [mode] at completed
  all_goals first | cases completed | skip
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨text,_read,completed⟩ := completed
    cases completed
    exact ⟨scheduler_pause_preserves_framed_callback_boundary cfg (retained before)
      (focus before.state.shared before.state.control) valid,rfl,rfl,rfl,rfl,_,rfl,rfl,rfl,rfl,rfl⟩
  · cases completed

theorem successful_peer_reply_preserves_full_boundary_and_saved_cursor
    (cfg : MixedLifetime.Config) (index : Nat) (text : String) (before after : Pool)
    (valid : Boundary cfg before) (completed : reply index text before = some after) :
    Boundary cfg after ∧ after.state.control = before.state.control ∧
      after.state.shared.active = before.state.shared.active ∧ after.state.shared.nextTicket = before.state.shared.nextTicket ∧
      TaskFinalizerCapsule.roots after.state = TaskFinalizerCapsule.roots before.state ∧
      ∃ request, before.mode = .waiting request ∧ after.mode = .answered request := by
  unfold reply at completed
  cases mode : before.mode <;> simp only [mode] at completed
  all_goals first | cases completed | skip
  split at completed
  · rename_i guarded
    have matched : associated before = true := ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp guarded).1).1).1
    obtain ⟨ticket,_active,_identity,_owner,ongoing,_registered⟩ :=
      associated_capsule_names_the_actual_active_episode before matched
    simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨peerText,_read,slot,_selected,completed⟩ := completed
    cases slot with
    | none => cases completed
    | some cell =>
        simp only [Option.bind_eq_some_iff] at completed
        obtain ⟨published,publishedActual,completed⟩ := completed
        have post := TaskFinalizerPeerWrite.successful_peer_publication_preserves_the_focused_full_boundary
          cfg (retained before) before.state published cell text valid ongoing publishedActual
        cases completed
        exact ⟨post.1,post.2.1,post.2.2.1,post.2.2.2.1,post.2.2.2.2,_,rfl,rfl⟩
  · cases completed

theorem successful_acknowledged_resume_preserves_full_boundary_and_current_heap
    (cfg : MixedLifetime.Config) (before after : Pool) (valid : Boundary cfg before)
    (completed : resumeOwner before = some after) :
    Boundary cfg after ∧ after.state.control.next = before.state.control.next ∧
      after.state.shared.memory.cells = before.state.shared.memory.cells ∧
      after.state.shared.active = before.state.shared.active ∧ after.state.control.paused = false ∧
      after.mode = .running ∧ ∃ request, before.mode = .answered request := by
  unfold resumeOwner at completed
  cases mode : before.mode <;> simp only [mode] at completed
  all_goals first | cases completed | skip
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨text,_read,completed⟩ := completed
    cases completed
    exact ⟨scheduler_resume_preserves_framed_callback_boundary cfg (retained before)
      (focus before.state.shared before.state.control) valid,rfl,rfl,rfl,rfl,rfl,_,rfl⟩
  · cases completed


theorem an_ongoing_full_boundary_has_the_actual_episode_association
    (cfg : MixedLifetime.Config) (before : Pool) (valid : Boundary cfg before)
    (ongoing : before.state.control.done = false) : associated before = true := by
  have phase := valid.phase
  change (if before.state.control.done then _ else _) at phase
  rw [ongoing] at phase
  obtain ⟨ticket,active,identity,owner⟩ := phase
  change ticket.identity = before.state.control.ticket at identity
  change ticket.task = before.state.control.task at owner
  change before.state.shared.active = some ticket at active
  unfold associated
  rw [active]
  have registered : before.state.control.awaitingStart = false := valid.registered
  simp only [identity,owner,ongoing,registered,and_self,decide_true,Bool.not_false,Bool.and_self,eq_self]

theorem actual_default_owner_tick_preserves_full_boundary_and_advances_once
    (cfg : MixedLifetime.Config) (before after : Pool) (valid : Boundary cfg before)
    (code : before.state.control.code = [.observe,.clear,.finish])
    (waiting : before.state.control.waiting = none) (completed : TaskFinalizerRendezvous.tick cfg before = some after) :
    Boundary cfg after ∧ after.state.control.next = before.state.control.next+1 ∧
      after.state.control.code = [.observe,.clear,.finish] ∧ after.state.control.waiting = none := by
  unfold TaskFinalizerRendezvous.tick at completed
  cases mode : before.mode <;> simp only [mode] at completed
  all_goals first | cases completed | skip
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨cursor,ticked,completed⟩ := completed
    have post := FramedDefaultCallback.actual_default_tick_preserves_the_native_framed_boundary cfg (retained before)
      (focus before.state.shared before.state.control) cursor valid code waiting ticked
    have footprint := FramedDefaultCallback.actual_default_tick_preserves_storage_roles_and_selected_task cfg (retained before)
      (focus before.state.shared before.state.control) cursor valid code waiting ticked
    have step := completed_tick_advances_exactly_once cfg (focus before.state.shared before.state.control) cursor ticked
    have owner : cursor.runtime.memory.selected = cursor.task := footprint.2.2.trans step.2.2.2.symm
    have roundtrip := packing_and_owner_focus_recover_the_actual_cursor cursor owner
    cases completed
    refine ⟨?_,step.1,post.2.1,post.2.2⟩
    change FramedWellFormed cfg (retained before) (focus (pack cursor).shared (pack cursor).control)
    rw [roundtrip]
    exact post.1
  · cases completed


theorem transport_rejects_an_earlier_request_identity_without_acknowledging
    (before : Pool) (request : Request) (identity index : Nat) (text : String)
    (waiting : before.mode = .waiting request) (different : identity ≠ request.identity) :
    deliver identity index text before = none := by
  simp only [deliver,waiting,different,↓reduceIte]

theorem successful_transport_delivery_is_an_actual_current_peer_reply
    (before after : Pool) (identity index : Nat) (text : String)
    (completed : deliver identity index text before = some after) :
    reply index text before = some after ∧
      ∃ request, before.mode = .waiting request ∧ identity = request.identity := by
  unfold deliver at completed
  cases mode : before.mode <;> simp only [mode] at completed
  all_goals first | cases completed | skip
  split at completed
  · rename_i same
    exact ⟨completed,_,rfl,same⟩
  · cases completed


theorem transport_rejects_an_old_ack_even_after_the_new_reply_is_ready
    (before : Pool) (request : Request) (identity : Nat)
    (answered : before.mode = .answered request) (different : identity ≠ request.identity) :
    resumeFromAck identity before = none := by
  simp only [resumeFromAck,answered,different,↓reduceIte]

theorem successful_acknowledgement_delivery_is_the_actual_current_resume
    (before after : Pool) (identity : Nat) (completed : resumeFromAck identity before = some after) :
    resumeOwner before = some after ∧ ∃ request, before.mode = .answered request ∧ identity = request.identity := by
  unfold resumeFromAck at completed
  cases mode : before.mode <;> simp only [mode] at completed
  all_goals first | cases completed | skip
  split at completed
  · rename_i same
    exact ⟨completed,_,rfl,same⟩
  · cases completed

end PerlLocal.TaskFinalizerRendezvousLaws
