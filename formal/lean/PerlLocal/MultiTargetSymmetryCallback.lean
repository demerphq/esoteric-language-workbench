import PerlLocal.MultiTargetSymmetryEntry

/-! Actual public and callback transitions under logical target renaming.
Physical heap effects and saved peer capabilities remain current. -/
namespace PerlLocal.MultiTargetSymmetryCallback
open MultiTargetFinalization MultiTargetSymmetry MultiTargetSymmetryEntry
set_option autoImplicit false

theorem current_capsule_association_is_invariant_under_target_swap
    (cfg : Config) (before : State) (who : Fin 2) (cap : Capsule) :
    MultiTargetCallback.associated (swapConfig cfg) (swapState before) who (swapCapsule cap) =
      MultiTargetCallback.associated cfg before who cap := by
  simp only [MultiTargetCallback.associated,swapState,swapCapsule,swapConfig,
    swapping_target_names_twice_is_identity,writable]

theorem actual_capsule_update_commutes_with_target_swap
    (before : State) (who : Fin 2) (cap : Capsule) :
    swapState (MultiTargetCallback.setCapsule before who cap) =
      MultiTargetCallback.setCapsule (swapState before) who (swapCapsule cap) := by
  unfold MultiTargetCallback.setCapsule
  rw [logical_relabeling_commutes_with_actual_task_update]
  rfl

theorem actual_guest_availability_is_invariant_under_target_swap
    (cfg : Config) (who : Fin 2) (before : State) :
    MultiTargetGuest.available (swapConfig cfg) who (swapState before) = MultiTargetGuest.available cfg who before := by
  have resolved := relabeled_full_handle_resolution_keeps_physical_identity cfg (before.tasks who).context.object
  simp only [MultiTargetGuest.available,swapState,swapTask]
  cases callback : (before.tasks who).callback <;> cases work : (before.tasks who).peerWork <;>
    simp only [callback,work,Option.map_none,Option.map_some,Option.isNone_none,Option.isNone_some,Bool.and_false,Bool.false_and,Bool.and_true]
  cases object : MultiTargetFinalization.resolve cfg (before.tasks who).context.object <;>
    simp only [swapTask,relabeled_full_handle_resolution_keeps_physical_identity,object,Option.map_none,Option.map_some] <;> rfl

theorem actual_callback_registration_commutes_including_failure
    (cfg : Config) (who : Fin 2) (before : State) :
    MultiTargetCallback.start (swapConfig cfg) who (swapState before) =
      (MultiTargetCallback.start cfg who before).map swapState := by
  have slot : ((swapState before).tasks who).callback = (before.tasks who).callback.map swapCapsule := rfl
  unfold MultiTargetCallback.start
  rw [slot]
  cases callback : (before.tasks who).callback with
  | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
  | some cap =>
    simp only [Option.map_some,Bind.bind,Option.bind_some,current_capsule_association_is_invariant_under_target_swap]
    have swappedMode : (swapCapsule cap).mode = swapMode cap.mode := rfl
    have sameControl : (swapCapsule cap).control = cap.control := rfl
    have sameSelected : (swapState before).selected = before.selected := rfl
    rw [swappedMode]
    cases mode : cap.mode with
    | running | waiting request | answered request => simp only [swapMode,Option.map_none]
    | starting =>
      simp only [swapMode,current_capsule_association_is_invariant_under_target_swap,sameControl,sameSelected]
      split
      · rename_i accepted
        simp only [accepted,↓reduceIte,Option.map_some]
        exact congrArg some (actual_capsule_update_commutes_with_target_swap before who
          { cap with mode := .running,control := { cap.control with awaitingStart := false } }).symm
      · rename_i rejected
        simp only [rejected,↓reduceIte,Option.map_none]

theorem actual_prepared_guest_release_commutes_including_failure
    (cfg : Config) (who : Fin 2) (site : ReturnSite) (before : State) :
    MultiTargetGuest.drainOne (swapConfig cfg) who (swapReturnSite site) (swapState before) =
      (MultiTargetGuest.drainOne cfg who site before).map swapState := by
  have queue : ((swapState before).tasks who).context.releases = (before.tasks who).context.releases := rfl
  unfold MultiTargetGuest.drainOne
  rw [queue]
  cases releases : (before.tasks who).context.releases with
  | nil => rfl
  | cons cell rest =>
    cases rest with
    | cons next tail => rfl
    | nil =>
      change dropCell (swapConfig cfg) (swapReturnSite site) cell
          (setTask (swapState before) who (swapTask { before.tasks who with context := { (before.tasks who).context with releases := [] } })) = _
      rw [← logical_relabeling_commutes_with_actual_task_update,whole_actual_scalar_drop_commutes_including_failure]

theorem actual_public_guest_pop_commutes_including_failure
    (cfg : Config) (who : Fin 2) (before : State) :
    MultiTargetGuest.pop (swapConfig cfg) who (swapState before) =
      (MultiTargetGuest.pop cfg who before).map swapState := by
  have sameCells : ((swapState before).tasks who).context.cells = (before.tasks who).context.cells := rfl
  unfold MultiTargetGuest.pop
  rw [actual_guest_availability_is_invariant_under_target_swap]
  split
  · dsimp only
    rw [sameCells]
    cases removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells with
    | none => simp only [Bind.bind,Option.bind_none,Option.map_none]
    | some result =>
      obtain ⟨remaining,outgoing⟩ := result
      simp only [Bind.bind,Option.bind_some]
      change MultiTargetGuest.drainOne (swapConfig cfg) who .guest
          (setTask (swapState before) who (swapTask { before.tasks who with context := { (before.tasks who).context with cells := remaining,releases := outgoing.toList } })) = _
      rw [← logical_relabeling_commutes_with_actual_task_update]
      exact actual_prepared_guest_release_commutes_including_failure cfg who .guest _
  · rfl

theorem actual_argument_list_cleanup_commutes_including_failure
    (cfg : Config) (who : Fin 2) (fuel : Nat) (before : State) :
    MultiTargetCallback.clearArguments (swapConfig cfg) who fuel (swapState before) =
      (MultiTargetCallback.clearArguments cfg who fuel before).map swapState := by
  induction fuel generalizing before with
  | zero =>
    have slot : ((swapState before).tasks who).callback = (before.tasks who).callback.map swapCapsule := rfl
    simp only [MultiTargetCallback.clearArguments,slot]
    cases callback : (before.tasks who).callback with
    | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
    | some cap =>
      simp only [Option.map_some,Bind.bind,Option.bind_some]
      change (if cap.control.arguments = [] then some (swapState before) else none) = _
      split <;> rfl
  | succ fuel ih =>
    have slot : ((swapState before).tasks who).callback = (before.tasks who).callback.map swapCapsule := rfl
    simp only [MultiTargetCallback.clearArguments,slot]
    cases callback : (before.tasks who).callback with
    | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
    | some cap =>
      simp only [Option.map_some,Bind.bind,Option.bind_some]
      have arguments : (swapCapsule cap).control.arguments = cap.control.arguments := rfl
      rw [arguments]
      cases actualArguments : cap.control.arguments with
      | nil => rfl
      | cons cell rest =>
        dsimp only
        have staged := actual_capsule_update_commutes_with_target_swap before who
          { cap with control := { cap.control with arguments := rest } }
        have actualStage : MultiTargetCallback.setCapsule (swapState before) who
            { swapCapsule cap with control := { (swapCapsule cap).control with arguments := rest } } =
            swapState (MultiTargetCallback.setCapsule before who { cap with control := { cap.control with arguments := rest } }) := staged.symm
        have sameSite : (swapCapsule cap).returnTo = swapReturnSite cap.returnTo := rfl
        rw [actualStage,sameSite,whole_actual_scalar_drop_commutes_including_failure]
        cases dropped : dropCell cfg cap.returnTo cell
            (MultiTargetCallback.setCapsule before who { cap with control := { cap.control with arguments := rest } }) with
        | none => simp only [Option.map_none,Option.bind_none]
        | some after => simp only [Option.map_some,Option.bind_some]; exact ih after

theorem actual_plain_canonical_cleanup_commutes_including_failure
    (cfg : Config) (children : List Nat) (before : State) :
    MultiTargetCallback.releasePlainMany (swapConfig cfg) children (swapState before) =
      (MultiTargetCallback.releasePlainMany cfg children before).map swapState := by
  induction children generalizing before with
  | nil => rfl
  | cons cell rest ih =>
    have kernel : CellArenaLaws.kernel (swapConfig cfg).keys (swapState before).holders cell (swapState before).cells =
        CellArenaLaws.kernel cfg.keys before.holders cell before.cells := rfl
    simp only [MultiTargetCallback.releasePlainMany]
    rw [kernel]
    cases detached : CellArenaLaws.kernel cfg.keys before.holders cell before.cells with
    | none => simp only [Bind.bind,Option.bind_none,Option.map_none]
    | some result =>
      simp only [Bind.bind,Option.bind_some]
      cases payload : result.detached with
      | none => exact ih { before with cells := result.storage,holders := result.holders }
      | some value =>
        cases value with
        | strong handle => rfl
        | undef | text text | weak handle => exact ih { before with cells := result.storage,holders := result.holders }

theorem swapped_target_equality_is_exact (left right : Target) :
    swapTarget left = swapTarget right ↔ left = right := by
  constructor
  · intro same
    have restored := congrArg swapTarget same
    simpa only [swapping_target_names_twice_is_identity] using restored
  · intro same; exact congrArg swapTarget same

theorem swapped_request_equality_is_exact (left right : Request) :
    swapRequest left = swapRequest right ↔ left = right := by
  constructor
  · intro same
    have restored := congrArg swapRequest same
    simpa only [(swapping_request_tags_preserves_every_physical_capability left).2.2.2.2.2.2,
      (swapping_request_tags_preserves_every_physical_capability right).2.2.2.2.2.2] using restored
  · intro same; exact congrArg swapRequest same

theorem actual_waiting_request_matching_is_invariant_under_target_swap
    (cfg : Config) (request : Request) (before : State) :
    MultiTargetPeerOperation.matchingWaitingRequest (swapConfig cfg) (swapRequest request) (swapState before) =
      MultiTargetPeerOperation.matchingWaitingRequest cfg request before := by
  have slot : ((swapState before).tasks (swapRequest request).owner).callback =
      (before.tasks request.owner).callback.map swapCapsule := rfl
  unfold MultiTargetPeerOperation.matchingWaitingRequest
  rw [slot]
  cases callback : (before.tasks request.owner).callback with
  | none => rfl
  | some cap =>
    simp only [Option.map_some]
    have mode : (swapCapsule cap).mode = swapMode cap.mode := rfl
    rw [mode]
    cases capMode : cap.mode with
    | starting | running | answered saved => simp only [swapMode]
    | waiting saved =>
      have requestEquality := swapped_request_equality_is_exact saved request
      simp only [swapRequest] at requestEquality
      simp only [swapMode,swapState,swapCapsule,swapRequest,swapConfig,
        swapping_target_names_twice_is_identity]
      cases active : (before.rows request.target).active with
      | none => rfl
      | some ticket => simp only [requestEquality,swapped_target_equality_is_exact]

theorem actual_callback_return_commutes_including_failure
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State) :
    MultiTargetCallback.completeReturn (swapConfig cfg) who (swapCapsule cap) (swapState before) =
      (MultiTargetCallback.completeReturn cfg who cap before).map swapState := by
  have callback : ((swapState before).tasks who).callback.isSome = (before.tasks who).callback.isSome := by
    cases slot : (before.tasks who).callback <;> simp only [swapState,swapTask,slot,Option.map_none,Option.map_some,Option.isSome_some]
  have row : ((swapState before).rows (swapCapsule cap).target).active.isSome = (before.rows cap.target).active.isSome := by
    simp only [swapState,swapCapsule,swapping_target_names_twice_is_identity]
  have site : (swapCapsule cap).returnTo = swapReturnSite cap.returnTo := rfl
  have workSlot : ((swapState before).tasks who).peerWork = (before.tasks who).peerWork.map swapPeerWork := rfl
  have completed : swapState { before with returned := before.returned ++ [(cap.target,cap.control.ticket,who)] } =
      { swapState before with returned := (swapState before).returned ++ [((swapCapsule cap).target,(swapCapsule cap).control.ticket,who)] } := by
    simp only [swapState,List.map_append,List.map_cons,List.map_nil,swapReturn,swapCapsule]
  unfold MultiTargetCallback.completeReturn
  rw [callback,row]
  split
  · rfl
  · dsimp only
    rw [site]
    cases returnSite : cap.returnTo with
    | guest =>
      simp only [swapReturnSite,workSlot]
      cases work : (before.tasks who).peerWork <;>
        simp only [Option.map_none,Option.map_some,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
      exact congrArg some completed.symm
    | peer request =>
      simp only [swapReturnSite,actual_waiting_request_matching_is_invariant_under_target_swap]
      have samePeer : (swapRequest request).peer = request.peer := rfl
      have sameOwner : (swapRequest request).owner = request.owner := rfl
      rw [samePeer,sameOwner]
      split
      · rw [workSlot]
        cases work : (before.tasks who).peerWork with
        | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
        | some pending =>
          simp only [Option.map_some,Bind.bind,Option.bind_some]
          have sameRequest : (swapPeerWork pending).request = swapRequest pending.request := rfl
          have sameStage : (swapPeerWork pending).stage = pending.stage := rfl
          simp only [sameRequest,sameStage,swapped_request_equality_is_exact]
          split
          · rename_i accepted
            simp only [accepted,↓reduceIte,Option.map_some]
            rw [logical_relabeling_commutes_with_actual_task_update,completed]
            rfl
          · rename_i rejected
            simp only [rejected,↓reduceIte,Option.map_none]
      · rfl

end PerlLocal.MultiTargetSymmetryCallback
