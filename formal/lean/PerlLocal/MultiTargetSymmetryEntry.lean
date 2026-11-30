import PerlLocal.MultiTargetSymmetry

/-! Whole-state involution and actual allocation/entry under logical target
renaming. This transformation changes no physical handles or event order. -/
namespace PerlLocal.MultiTargetSymmetryEntry
open MultiTargetFinalization MultiTargetSymmetry
set_option autoImplicit false

theorem swapping_peer_work_twice_is_identity (work : PeerWork) :
    swapPeerWork (swapPeerWork work) = work := by
  have request := (swapping_request_tags_preserves_every_physical_capability work.request).2.2.2.2.2.2
  cases work
  simp only [swapPeerWork] at request ⊢
  rw [request]

theorem swapping_task_control_twice_is_identity (task : MultiTargetFinalization.Task) :
    swapTask (swapTask task) = task := by
  have callbacks : (task.callback.map swapCapsule).map swapCapsule = task.callback := by
    cases callback : task.callback with
    | none => rfl
    | some cap => exact congrArg some (swapping_capsules_twice_is_identity_and_keeps_control cap).2
  have works : (task.peerWork.map swapPeerWork).map swapPeerWork = task.peerWork := by
    cases work : task.peerWork with
    | none => rfl
    | some pending => exact congrArg some (swapping_peer_work_twice_is_identity pending)
  cases task
  simp only [swapTask] at callbacks works ⊢
  rw [callbacks,works]

theorem swapping_return_tags_twice_is_identity (entry : Target × Nat × Fin 2) :
    swapReturn (swapReturn entry) = entry := by
  obtain ⟨target,ticket,task⟩ := entry
  cases target <;> rfl

theorem swapping_the_entire_state_twice_is_identity (state : State) :
    swapState (swapState state) = state := by
  simp only [swapState,swapping_owner_subtrees_twice_is_identity,
    swapping_task_control_twice_is_identity,swapping_target_names_twice_is_identity,
    List.map_map,Function.comp_def,swapping_return_tags_twice_is_identity,List.map_id]
  change { state with returned := state.returned.map id } = state
  rw [List.map_id]

theorem swapping_logical_config_twice_is_identity (cfg : Config) :
    swapConfig (swapConfig cfg) = cfg := by
  cases cfg
  simp only [swapConfig,swapping_target_names_twice_is_identity]

theorem actual_value_acquisition_commutes_including_failure
    (cfg : Config) (value : WeakSlots.Value) (before : State) :
    acquireValue (swapConfig cfg) value (swapState before) = (acquireValue cfg value before).map swapState := by
  cases value with
  | undef | text text | weak handle => rfl
  | strong handle =>
    simp only [acquireValue,relabeled_full_handle_resolution_keeps_physical_identity]
    cases resolved : MultiTargetFinalization.resolve cfg handle with
    | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
    | some target =>
      simp only [Option.map_some,Bind.bind,Option.bind_some]
      change (if (before.rows (swapTarget (swapTarget target))).live then
          some { swapState before with owners := OwnershipCounters.acquire targetKeys (swapOwnerTable before.owners) (swapTarget target) } else none) = _
      rw [swapping_target_names_twice_is_identity,owner_acquisition_commutes_with_logical_target_swap]
      cases live : (before.rows target).live <;> simp only [live,Bool.false_eq_true,↓reduceIte,Option.map_none,Option.map_some] <;> rfl

theorem actual_scalar_allocation_commutes_including_failure
    (cfg : Config) (value : WeakSlots.Value) (before : State) :
    fresh (swapConfig cfg) value (swapState before) = (fresh cfg value before).map swapState := by
  simp only [fresh,actual_value_acquisition_commutes_including_failure]
  cases allocated : acquireValue cfg value before with
  | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
  | some after => simp only [Option.map_some,Bind.bind,Option.bind_some]; rfl

theorem logical_relabeling_commutes_with_actual_row_update
    (before : State) (target : Target) (row : ObjectRow) :
    swapState (setRow before target row) = setRow (swapState before) (swapTarget target) row := by
  unfold swapState setRow
  congr 1
  funext query
  cases target <;> cases query <;> rfl

theorem logical_relabeling_commutes_with_actual_task_update
    (before : State) (who : Fin 2) (task : MultiTargetFinalization.Task) :
    swapState (setTask before who task) = setTask (swapState before) who (swapTask task) := by
  unfold swapState setTask
  congr 1
  funext query
  by_cases selected : query = who <;> simp only [selected,↓reduceIte]

theorem actual_entry_capsule_and_ticket_keep_physical_invocation_identity
    (target : Target) (site : ReturnSite) (before : State) :
    swapCapsule (entryCapsule target site before) =
      entryCapsule (swapTarget target) (swapReturnSite site) (swapState before) ∧
      entryTicket (swapState before) = entryTicket before := by exact ⟨rfl,rfl⟩

theorem whole_actual_episode_entry_commutes_including_failure
    (cfg : Config) (target : Target) (site : ReturnSite) (before : State) :
    beginEpisode (swapConfig cfg) (swapTarget target) (swapReturnSite site) (swapState before) =
      (beginEpisode cfg target site before).map swapState := by
  have sameRow : (swapState before).rows (swapTarget target) = before.rows target := by
    simp only [swapState,swapping_target_names_twice_is_identity]
  have sameBusy : (((swapState before).tasks (swapState before).selected).callback).isSome =
      ((before.tasks before.selected).callback).isSome := by
    cases callback : (before.tasks before.selected).callback <;> simp only [swapState,swapTask,callback,Option.map_none,Option.map_some,Option.isSome_some]
  have sameHandle : (swapConfig cfg).handles (swapTarget target) = cfg.handles target := by
    simp only [swapConfig,swapping_target_names_twice_is_identity]
  unfold beginEpisode
  rw [sameRow,sameBusy]
  split
  · rfl
  · rw [sameHandle,actual_scalar_allocation_commutes_including_failure]
    cases allocated : fresh cfg (.strong (cfg.handles target)) before with
    | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
    | some after =>
      simp only [Option.map_some,Bind.bind,Option.bind_some]
      simp only [swapState,setTask,setRow,swapTask,swapCapsule,entryCapsule,entryTicket,swapConfig,
        swapping_target_names_twice_is_identity]
      congr 2
      · funext query
        cases target <;> cases query <;> rfl
      · funext query
        by_cases selected : query = before.selected
        · simp only [selected,↓reduceIte,Option.map_some,swapCapsule,swapMode]
        · simp only [selected,↓reduceIte]

theorem whole_actual_dispatch_commutes_including_failure
    (cfg : Config) (site : ReturnSite) (value : WeakSlots.Value) (before : State) :
    MultiTargetFinalization.dispatch (swapConfig cfg) (swapReturnSite site) value (swapState before) =
      (MultiTargetFinalization.dispatch cfg site value before).map swapState := by
  have kernel := whole_referent_dispatch_commutes_including_failure cfg
    (fun target => (before.rows target).active.isSome) value before.owners
  have sameKernel : ReferentDispatch.release targetKeys (MultiTargetFinalization.resolve (swapConfig cfg))
      (fun target => ((swapState before).rows target).active.isSome) value (swapState before).owners =
      (ReferentDispatch.release targetKeys (MultiTargetFinalization.resolve cfg)
        (fun target => (before.rows target).active.isSome) value before.owners).map swapDispatchResult := kernel
  unfold MultiTargetFinalization.dispatch
  rw [sameKernel]
  cases released : ReferentDispatch.release targetKeys (MultiTargetFinalization.resolve cfg)
      (fun target => (before.rows target).active.isSome) value before.owners with
  | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
  | some result =>
    simp only [Option.map_some,Bind.bind,Option.bind_some,swapDispatchResult]
    cases action : result.action with
    | keep | suppressed target => simp only [swapAction]; rfl
    | begin target =>
      simp only [swapAction]
      exact whole_actual_episode_entry_commutes_including_failure cfg target site { before with owners := result.objects }

theorem whole_actual_scalar_drop_commutes_including_failure
    (cfg : Config) (site : ReturnSite) (cell : Nat) (before : State) :
    dropCell (swapConfig cfg) (swapReturnSite site) cell (swapState before) =
      (dropCell cfg site cell before).map swapState := by
  have sameKernel : CellArenaLaws.kernel (swapConfig cfg).keys (swapState before).holders cell (swapState before).cells =
      CellArenaLaws.kernel cfg.keys before.holders cell before.cells := rfl
  unfold dropCell
  rw [sameKernel]
  cases detached : CellArenaLaws.kernel cfg.keys before.holders cell before.cells with
  | none => simp only [Bind.bind,Option.bind_none,Option.map_none]
  | some result =>
    simp only [Bind.bind,Option.bind_some]
    cases payload : result.detached with
    | none => simp only [Option.map_some]; rfl
    | some value => exact whole_actual_dispatch_commutes_including_failure cfg site value { before with cells := result.storage,holders := result.holders }

end PerlLocal.MultiTargetSymmetryEntry
