import PerlLocal.MultiTargetFinishAlias

/-! Actual final invocation-holder detachment. Its strong payload decrements
only its full-handle target; the active guard suppresses automatic redispatch.
The intermediate capsule remains internal and cannot be scheduled. -/
namespace PerlLocal.MultiTargetFinishDetach
open MultiTargetFinalization MultiTargetFinishSource MultiTargetFinishAlias
set_option autoImplicit false

def staged (who : Fin 2) (cap : Capsule) (before : State) : State :=
  MultiTargetCallback.setCapsule before who { cap with control := { cap.control with invocation := none } }

def detached (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat)
    (ownerTable : OwnershipCounters.Table) (before : State) : State :=
  { staged who cap before with
    cells := before.cells.set cell none
    holders := Views.erase before.holders (cfg.keys.key cell)
    owners := ownerTable }

theorem actual_last_invocation_holder_has_the_actual_tombstoned_kernel_result
    (cfg : Config) (cell : Nat) (handle : WeakSlots.Handle) (before : State)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong handle)) :
    CellArenaLaws.kernel cfg.keys before.holders cell before.cells = some {
      holders := Views.erase before.holders (cfg.keys.key cell),storage := before.cells.set cell none,
      detached := some (.strong handle) } := by
  apply HolderDetach.final_release_returns_actual_contents_after_tombstoning cfg.keys before.holders _ cell before.cells
    CellOwners.lookup (fun cells location => cells.set location none) (.strong handle) _ loaded
  simp only [OwnershipCounters.release,count]

theorem guarded_actual_invocation_detachment_does_not_redispatch
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (ownerTable : OwnershipCounters.Table) (last : Bool) (ready : Ready cfg who cap before)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)))
    (released : OwnershipCounters.release targetKeys before.owners cap.target = some (ownerTable,last)) :
    dropCell cfg cap.returnTo cell (staged who cap before) = some (detached cfg who cap cell ownerTable before) := by
  have kernel := actual_last_invocation_holder_has_the_actual_tombstoned_kernel_result cfg cell (cfg.handles cap.target) before count loaded
  obtain ⟨ticket,active,_task,_identity,_invocation,_loaded,_readonly⟩ :=
    ready_finish_has_the_actual_guard_and_strong_readonly_invocation cfg who cap before ready
  unfold dropCell
  change (CellArenaLaws.kernel cfg.keys before.holders cell before.cells).bind _ = _
  rw [kernel]
  cases last <;>
    simp only [Option.bind_some,dispatch,ReferentDispatch.release,
      admitted_full_handles_resolve_to_their_own_target_rows,released,Bind.bind,Option.bind_some,
      staged,MultiTargetCallback.setCapsule,setTask,active,Option.isSome_some,↓reduceIte,Bool.false_eq_true,detached]

theorem detached_invocation_has_the_same_actual_roots_as_consumed_alias_storage
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell remaining : Nat)
    (ownerTable : OwnershipCounters.Table) (before : State)
    (arguments : cap.control.arguments = []) (frames : cap.control.argumentFrames = []) :
    roots (detached cfg who cap cell ownerTable before) = roots (consumedAlias cfg who cap cell remaining before) := by
  have tasks (task : Fin 2) : ((detached cfg who cap cell ownerTable before).tasks task).roots =
      ((consumedAlias cfg who cap cell remaining before).tasks task).roots := by
    by_cases same : task = who <;>
      simp only [detached,staged,MultiTargetCallback.setCapsule,consumedAlias,setTask,setRow,same,↓reduceIte,
        MultiTargetFinalization.Task.roots,TaskFinalizerCapsule.Control.roots,Option.toList_none,Option.toList_some,
        List.flatMap_cons,List.flatMap_nil,arguments,frames,List.nil_append,List.append_nil]
  have rows (target : Target) : ((detached cfg who cap cell ownerTable before).rows target).canonical =
      ((consumedAlias cfg who cap cell remaining before).rows target).canonical := by
    by_cases same : target = cap.target <;> simp only [detached,staged,MultiTargetCallback.setCapsule,consumedAlias,setTask,setRow,same,↓reduceIte]
  simp only [roots,rows,tasks]

theorem physical_target_handles_identify_their_logical_target
    (cfg : Config) (first second : Target) : cfg.handles first = cfg.handles second ↔ first = second := by
  constructor
  · intro same
    have resolved := congrArg (MultiTargetFinalization.resolve cfg) same
    rw [admitted_full_handles_resolve_to_their_own_target_rows,admitted_full_handles_resolve_to_their_own_target_rows] at resolved
    exact Option.some.inj resolved
  · intro same; rw [same]

theorem actual_detachment_derives_complete_internal_storage_ownership
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (ownerTable : OwnershipCounters.Table) (last : Bool)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (invocation : cap.control.invocation = some cell)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)))
    (released : OwnershipCounters.release targetKeys before.owners cap.target = some (ownerTable,last)) :
    MultiTargetInvariant.Ownership cfg (detached cfg who cap cell ownerTable before) := by
  let current := detached cfg who cap cell ownerTable before
  have kernel := actual_last_invocation_holder_has_the_actual_tombstoned_kernel_result cfg cell (cfg.handles cap.target) before count loaded
  have scalarRelease : OwnershipCounters.release cfg.keys before.holders cell = some (Views.erase before.holders (cfg.keys.key cell),true) := by
    simp only [OwnershipCounters.release,count]
  have scalarDelta := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys before.holders _ cell true scalarRelease).2.1
  have ownerDelta := (OwnershipCounters.successful_release_decrements_exactly_one_count targetKeys before.owners ownerTable cap.target last released).2.1
  have coherent := CellArenaLaws.successful_release_preserves_occupancy cfg.keys before.holders before.cells cell _ valid.ownership.occupied kernel
  have rootDelta := actual_alias_finish_removes_only_the_invocation_root cfg who cap cell 0 before ready.stored invocation ready.arguments ready.frames
  have sameRoots := detached_invocation_has_the_same_actual_roots_as_consumed_alias_storage cfg who cap cell 0 ownerTable before ready.arguments ready.frames
  have objects (target : Target) : OwnershipCounters.get targetKeys ownerTable target = CellOwners.cellCount (cfg.handles target) current.cells := by
    have payloads := CellArenaLaws.detached_payload_accounts_for_the_only_removed_owner cfg.keys before.holders before.cells cell _ (cfg.handles target) kernel
    simp only [CellArenaLaws.detachedOwner,WeakSlots.owns,physical_target_handles_identify_their_logical_target] at payloads
    have owners := ownerDelta target
    have source := valid.ownership.objects target
    by_cases same : target = cap.target
    · simp only [same,↓reduceIte] at owners payloads
      change OwnershipCounters.get targetKeys ownerTable target = CellOwners.cellCount (cfg.handles target) (before.cells.set cell none)
      subst target; omega
    · have reverse : cap.target ≠ target := Ne.symm same
      simp only [ite_eq_right same,ite_eq_right reverse,Nat.add_zero] at owners payloads
      change OwnershipCounters.get targetKeys ownerTable target = CellOwners.cellCount (cfg.handles target) (before.cells.set cell none)
      omega
  obtain ⟨ticket,active,_task,_identity,_invocation,_loaded,_readonly⟩ :=
    ready_finish_has_the_actual_guard_and_strong_readonly_invocation cfg who cap before ready
  refine ⟨?_,coherent,objects,?_,valid.ownership.canonical⟩
  · intro query
    have source := valid.ownership.counted query
    have delta := scalarDelta query
    have actualRoots := rootDelta query
    rw [← sameRoots] at actualRoots
    change OwnershipCounters.get cfg.keys (Views.erase before.holders (cfg.keys.key cell)) query = _
    omega
  · intro target
    have payloads := CellArenaLaws.detached_payload_accounts_for_the_only_removed_owner cfg.keys before.holders before.cells cell _ (cfg.handles target) kernel
    simp only [CellArenaLaws.detachedOwner,WeakSlots.owns,physical_target_handles_identify_their_logical_target] at payloads
    change (before.rows target).live = decide (0 < CellOwners.cellCount (cfg.handles target) (before.cells.set cell none) ∨ (before.rows target).active.isSome = true)
    by_cases same : target = cap.target
    · subst target
      rw [valid.ownership.live,active]
      simp only [Option.isSome_some,or_true,decide_true]
    · have reverse : cap.target ≠ target := Ne.symm same
      simp only [ite_eq_right reverse,Nat.add_zero] at payloads
      rw [← payloads]
      exact valid.ownership.live target

end PerlLocal.MultiTargetFinishDetach
