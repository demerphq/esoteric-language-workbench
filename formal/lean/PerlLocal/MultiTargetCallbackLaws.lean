import PerlLocal.MultiTargetCallback

namespace PerlLocal.MultiTargetCallbackLaws
open MultiTargetFinalization MultiTargetPeerOperation MultiTargetCallback

theorem a_child_return_consumes_actual_waiting_peer_work_and_preserves_the_owner
    (cfg : Config) (who : Fin 2) (cap : Capsule) (request : Request) (before after : State)
    (site : cap.returnTo = .peer request)
    (completed : completeReturn cfg who cap before = some after) :
    matchingWaitingRequest cfg request before = true ∧ who = request.peer ∧ who ≠ request.owner ∧
      (∃ work, (before.tasks who).peerWork = some work ∧ work.request = request ∧ work.stage = .awaitingChild) ∧
      (after.tasks who).peerWork = some { request,stage := .afterPop } ∧
      after.tasks request.owner = before.tasks request.owner ∧ after.rows = before.rows ∧
      after.cells = before.cells ∧ after.holders = before.holders ∧ after.owners = before.owners ∧
      after.nextTicket = before.nextTicket ∧
      after.returned = before.returned ++ [(cap.target,cap.control.ticket,who)] := by
  unfold completeReturn at completed
  split at completed
  · cases completed
  · simp only [site] at completed
    split at completed
    · rename_i allowed
      have checks := (Bool.and_eq_true _ _).mp allowed
      have selection := of_decide_eq_true checks.2
      simp only [Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨work,stored,completed⟩ := completed
      split at completed
      · rename_i actual
        cases completed
        refine ⟨checks.1,selection.1.symm,selection.2,⟨work,stored,actual.1,actual.2⟩,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
        · simp only [setTask,↓reduceIte]
        · simp only [setTask,Ne.symm selection.2,↓reduceIte]
      · cases completed
    · cases completed

theorem completed_peer_handoff_cannot_consume_awaiting_child_again
    (cfg : Config) (who : Fin 2) (cap : Capsule) (request : Request) (before : State)
    (site : cap.returnTo = .peer request)
    (advanced : (before.tasks who).peerWork = some { request,stage := .afterPop }) :
    completeReturn cfg who cap before = none := by
  unfold completeReturn
  split
  · rfl
  · simp only [site]
    split
    · simp only [advanced,Bind.bind,Option.bind_some,reduceCtorEq,and_false,↓reduceIte]
    · rfl


theorem an_actual_return_handoff_keeps_the_current_task_without_a_callback
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before after : State)
    (completed : completeReturn cfg who cap before = some after) : (after.tasks who).callback = none := by
  have idle : (before.tasks who).callback = none := by
    cases saved : (before.tasks who).callback with
    | none => rfl
    | some current =>
        simp only [completeReturn,saved,Option.isSome_some,Bool.true_or,↓reduceIte] at completed
        cases completed
  unfold completeReturn at completed
  split at completed
  · cases completed
  · cases site : cap.returnTo with
    | guest =>
        simp only [site] at completed
        split at completed
        · cases completed; exact idle
        · cases completed
    | peer request =>
        simp only [site] at completed
        split at completed
        · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
          obtain ⟨work,_stored,completed⟩ := completed
          split at completed
          · cases completed
            simpa only [setTask,↓reduceIte] using idle
          · cases completed
        · cases completed

theorem successful_finish_consumes_the_actual_current_callback_slot
    (cfg : Config) (who : Fin 2) (before after : State) (completed : finish cfg who before = some after) :
    (after.tasks who).callback = none ∧ finish cfg who after = none ∧ tick cfg who after = none ∧ start cfg who after = none := by
  unfold finish at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨cap,_stored,completed⟩ := completed
  split at completed
  · cases mode : cap.mode <;> simp only [mode] at completed
    all_goals first | cases completed | skip
    simp only [Option.bind_eq_some_iff] at completed
    obtain ⟨cell,_invocation,released,_dropped,completed⟩ := completed
    have close (current : State) (actual : completeReturn cfg who cap current = some after) :
        (after.tasks who).callback = none ∧ finish cfg who after = none ∧ tick cfg who after = none ∧ start cfg who after = none := by
      have idle := an_actual_return_handoff_keeps_the_current_task_without_a_callback cfg who cap current after actual
      exact ⟨idle,by simp only [finish,idle,Bind.bind,Option.bind_none],
        by simp only [tick,idle,Bind.bind,Option.bind_none],by simp only [start,idle,Bind.bind,Option.bind_none]⟩
    split at completed
    · simp only [Option.bind_eq_some_iff,Option.bind_some] at completed
      obtain ⟨children,_canonical,cleared,_cleared,completed⟩ := completed
      exact close _ completed
    · try simp only [Option.bind_some] at completed
      exact close _ completed
  · cases completed


theorem successful_finish_hands_off_the_actual_stored_capsule
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before after : State)
    (stored : (before.tasks who).callback = some cap) (completed : finish cfg who before = some after) :
    ∃ current, completeReturn cfg who cap current = some after := by
  unfold finish at completed
  simp only [stored,Bind.bind,Option.bind_some] at completed
  split at completed
  · cases mode : cap.mode <;> simp only [mode] at completed
    all_goals first | cases completed | skip
    simp only [Option.bind_eq_some_iff] at completed
    obtain ⟨cell,_invocation,released,_dropped,completed⟩ := completed
    split at completed
    · simp only [Option.bind_eq_some_iff,Option.bind_some] at completed
      obtain ⟨children,_canonical,cleared,_cleared,completed⟩ := completed
      exact ⟨_,completed⟩
    · try simp only [Option.bind_some] at completed
      exact ⟨_,completed⟩
  · cases completed

theorem public_child_finish_advances_the_matched_peer_but_leaves_the_owner_parked
    (cfg : Config) (who : Fin 2) (cap : Capsule) (request : Request) (before after : State)
    (stored : (before.tasks who).callback = some cap) (site : cap.returnTo = .peer request)
    (completed : finish cfg who before = some after) :
    (after.tasks who).peerWork = some { request,stage := .afterPop } ∧
      matchingWaitingRequest cfg request after = true ∧ (after.tasks who).callback = none ∧
      completeReturn cfg who cap after = none := by
  obtain ⟨current,returned⟩ := successful_finish_hands_off_the_actual_stored_capsule cfg who cap before after stored completed
  obtain ⟨waiting,_peer,_different,_work,advanced,owner,rows,_cells,_holders,_owners,_frontier,_history⟩ :=
    a_child_return_consumes_actual_waiting_peer_work_and_preserves_the_owner cfg who cap request current after site returned
  have stillWaiting : matchingWaitingRequest cfg request after = true := by
    simpa only [matchingWaitingRequest,owner,rows] using waiting
  exact ⟨advanced,stillWaiting,(successful_finish_consumes_the_actual_current_callback_slot cfg who before after completed).1,
    completed_peer_handoff_cannot_consume_awaiting_child_again cfg who cap request after site advanced⟩

end PerlLocal.MultiTargetCallbackLaws
