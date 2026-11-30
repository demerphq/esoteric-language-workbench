import PerlLocal.MultiTargetSymmetryCallback

/-! Factor the actual finish expression for its target-renaming proof. The
branch is definitionally the existing callback code, not another execution path. -/
namespace PerlLocal.MultiTargetSymmetryFinish
open MultiTargetFinalization MultiTargetSymmetry MultiTargetSymmetryEntry MultiTargetSymmetryCallback
set_option autoImplicit false

def retirementBranch (cfg : Config) (target : Target) (before : State) : Option State :=
  if OwnershipCounters.get targetKeys before.owners target = 0 then do
    let children ← (before.rows target).canonical
    let detached := setRow before target { before.rows target with canonical := none }
    let cleared ← MultiTargetCallback.releasePlainMany cfg children detached
    some (setRow cleared target { cleared.rows target with live := false,active := none })
  else some (setRow before target { before.rows target with active := none })

theorem actual_retirement_branch_commutes_including_failure
    (cfg : Config) (target : Target) (before : State) :
    retirementBranch (swapConfig cfg) (swapTarget target) (swapState before) =
      (retirementBranch cfg target before).map swapState := by
  have counter : OwnershipCounters.get targetKeys (swapState before).owners (swapTarget target) =
      OwnershipCounters.get targetKeys before.owners target := owner_lookup_commutes_with_logical_target_swap before.owners target
  have row : (swapState before).rows (swapTarget target) = before.rows target := by
    simp only [swapState,swapping_target_names_twice_is_identity]
  unfold retirementBranch
  rw [counter]
  split
  · rw [row]
    cases canonical : (before.rows target).canonical with
    | none => simp only [Bind.bind,Option.bind_none,Option.map_none]
    | some children =>
      simp only [Bind.bind,Option.bind_some]
      have detached := logical_relabeling_commutes_with_actual_row_update before target { before.rows target with canonical := none }
      rw [← detached,actual_plain_canonical_cleanup_commutes_including_failure]
      cases cleanup : MultiTargetCallback.releasePlainMany cfg children
          (setRow before target { before.rows target with canonical := none }) with
      | none => simp only [Option.map_none,Option.bind_none]
      | some cleared =>
        simp only [Option.map_some,Option.bind_some]
        have clearedRow : (swapState cleared).rows (swapTarget target) = cleared.rows target := by
          simp only [swapState,swapping_target_names_twice_is_identity]
        rw [clearedRow]
        exact congrArg some (logical_relabeling_commutes_with_actual_row_update cleared target
          { cleared.rows target with live := false,active := none }).symm
  · rw [row]
    exact congrArg some (logical_relabeling_commutes_with_actual_row_update before target
      { before.rows target with active := none }).symm

theorem whole_actual_finish_commutes_including_failure
    (cfg : Config) (who : Fin 2) (before : State) :
    MultiTargetCallback.finish (swapConfig cfg) who (swapState before) =
      (MultiTargetCallback.finish cfg who before).map swapState := by
  have slot : ((swapState before).tasks who).callback = (before.tasks who).callback.map swapCapsule := rfl
  unfold MultiTargetCallback.finish
  rw [slot]
  cases callback : (before.tasks who).callback with
  | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
  | some cap =>
    simp only [Option.map_some,Bind.bind,Option.bind_some,current_capsule_association_is_invariant_under_target_swap]
    have control : (swapCapsule cap).control = cap.control := rfl
    have selected : (swapState before).selected = before.selected := rfl
    have mode : (swapCapsule cap).mode = swapMode cap.mode := rfl
    simp only [control,selected]
    split
    · rename_i accepted
      try simp only [accepted,↓reduceIte]
      rw [mode]
      cases actualMode : cap.mode with
      | starting | waiting request | answered request => simp only [swapMode,Option.map_none]
      | running =>
        simp only [swapMode]
        cases invocation : cap.control.invocation with
        | none => simp only [Option.map_none,Option.bind_none]
        | some cell =>
          simp only [Option.map_some,Option.bind_some]
          have staged := actual_capsule_update_commutes_with_target_swap before who
            { cap with control := { cap.control with invocation := none } }
          have actualStage : MultiTargetCallback.setCapsule (swapState before) who
              { swapCapsule cap with control := { cap.control with invocation := none } } =
              swapState (MultiTargetCallback.setCapsule before who { cap with control := { cap.control with invocation := none } }) := staged.symm
          dsimp only at actualStage
          simp only [mode,actualMode,swapMode] at actualStage
          have site : (swapCapsule cap).returnTo = swapReturnSite cap.returnTo := rfl
          rw [actualStage,site,whole_actual_scalar_drop_commutes_including_failure]
          cases dropped : dropCell cfg cap.returnTo cell
              (MultiTargetCallback.setCapsule before who { cap with mode := .running,control := { cap.control with invocation := none } }) with
          | none => simp only [Option.map_none,Option.bind_none]
          | some released =>
            simp only [Option.map_some,Option.bind_some]
            have counter : OwnershipCounters.get targetKeys (swapState released).owners (swapTarget cap.target) =
                OwnershipCounters.get targetKeys released.owners cap.target := owner_lookup_commutes_with_logical_target_swap released.owners cap.target
            have actualCounter : OwnershipCounters.get targetKeys (swapState released).owners (swapCapsule cap).target =
                OwnershipCounters.get targetKeys released.owners cap.target := counter
            have target : (swapCapsule cap).target = swapTarget cap.target := rfl
            suffices joined : (do
                let returned ← retirementBranch (swapConfig cfg) (swapTarget cap.target) (swapState released)
                MultiTargetCallback.completeReturn (swapConfig cfg) who (swapCapsule cap)
                  (setTask returned who { returned.tasks who with callback := none })) =
              (do
                let returned ← retirementBranch cfg cap.target released
                MultiTargetCallback.completeReturn cfg who cap
                  (setTask returned who { returned.tasks who with callback := none })).map swapState by
              by_cases zero : OwnershipCounters.get targetKeys released.owners cap.target = 0
              all_goals simpa only [retirementBranch,Bind.bind,counter,actualCounter,target,zero,↓reduceIte,Option.bind_assoc,Option.bind_some] using joined
            rw [actual_retirement_branch_commutes_including_failure]
            cases retired : retirementBranch cfg cap.target released with
            | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
            | some returned =>
              simp only [Option.map_some,Bind.bind,Option.bind_some]
              have after := logical_relabeling_commutes_with_actual_task_update returned who { returned.tasks who with callback := none }
              have actualAfter : setTask (swapState returned) who { (swapState returned).tasks who with callback := none } =
                  swapState (setTask returned who { returned.tasks who with callback := none }) := after.symm
              rw [actualAfter]
              exact actual_callback_return_commutes_including_failure cfg who cap _
    · rename_i rejected
      simp only [rejected,↓reduceIte,Option.map_none]

theorem whole_actual_callback_tick_commutes_including_failure
    (cfg : Config) (who : Fin 2) (before : State) :
    MultiTargetCallback.tick (swapConfig cfg) who (swapState before) =
      (MultiTargetCallback.tick cfg who before).map swapState := by
  have slot : ((swapState before).tasks who).callback = (before.tasks who).callback.map swapCapsule := rfl
  unfold MultiTargetCallback.tick
  rw [slot]
  cases callback : (before.tasks who).callback with
  | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
  | some cap =>
    simp only [Option.map_some,Bind.bind,Option.bind_some]
    have control : (swapCapsule cap).control = cap.control := rfl
    have selected : (swapState before).selected = before.selected := rfl
    have mode : (swapCapsule cap).mode = swapMode cap.mode := rfl
    rw [mode]
    cases actualMode : cap.mode with
    | starting | waiting request | answered request => simp only [swapMode,Option.map_none]
    | running =>
      simp only [swapMode,current_capsule_association_is_invariant_under_target_swap,control,selected]
      split
      · rename_i accepted
        try simp only [accepted,↓reduceIte]
        rcases position : cap.control.next with _ | (_ | (_ | rest))
        · have cells : (swapState before).cells = before.cells := rfl
          rw [cells]
          cases argument : cap.control.arguments.head? with
          | none => simp only [Option.bind_none,Option.map_none]
          | some cell =>
            simp only [Option.bind_some]
            cases loaded : CellOwners.lookup before.cells cell with
            | none => simp only [Option.bind_none,Option.map_none]
            | some value =>
              simp only [Option.bind_some,Option.map_some]
              change some (setTask (swapState before) who (swapTask { before.tasks who with
                callback := some { cap with mode := .running,control := { cap.control with weakArgument := some cell,next := 1 } }
                argumentObserver := some cell })) = _
              exact congrArg some (logical_relabeling_commutes_with_actual_task_update before who _).symm
        · rw [actual_argument_list_cleanup_commutes_including_failure]
          cases cleaned : MultiTargetCallback.clearArguments cfg who cap.control.arguments.length before with
          | none => simp only [Option.map_none,Option.bind_none]
          | some after =>
            simp only [Option.map_some,Option.bind_some]
            have currentSlot : ((swapState after).tasks who).callback = (after.tasks who).callback.map swapCapsule := rfl
            rw [currentSlot]
            cases current : (after.tasks who).callback with
            | none => simp only [Option.map_none,Option.bind_none]
            | some currentCap =>
              simp only [Option.map_some,Option.bind_some]
              change some (MultiTargetCallback.setCapsule (swapState after) who
                  (swapCapsule { currentCap with control := { currentCap.control with next := 2 } })) = _
              exact congrArg some (actual_capsule_update_commutes_with_target_swap after who _).symm
        · exact whole_actual_finish_commutes_including_failure cfg who before
        · rfl
      · rename_i rejected
        simp only [rejected,↓reduceIte,Option.map_none]

end PerlLocal.MultiTargetSymmetryFinish
