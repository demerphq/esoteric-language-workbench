import PerlLocal.MultiTargetFinishDetach

/-! Final invocation scalar detaches, but an independent occupied strong
payload keeps the target alive. No historical count or observer identity. -/
namespace PerlLocal.MultiTargetFinishRescued
open MultiTargetFinalization MultiTargetFinishSource MultiTargetFinishPrefix MultiTargetFinishClosure
open MultiTargetFinishAlias MultiTargetFinishDetach
set_option autoImplicit false

def consumedDetached (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat)
    (ownerTable : OwnershipCounters.Table) (before : State) : State :=
  { consumedAlias cfg who cap cell 0 before with
    cells := before.cells.set cell none
    holders := Views.erase before.holders (cfg.keys.key cell)
    owners := ownerTable }

theorem actual_final_holder_detachment_derives_the_consumed_footprint
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (ownerTable : OwnershipCounters.Table)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target))) :
    Consumed who cap before (consumedDetached cfg who cap cell ownerTable before) := by
  have old := surviving_invocation_alias_derives_the_actual_consumed_footprint cfg who cap cell 0 before
  have kernel := actual_last_invocation_holder_has_the_actual_tombstoned_kernel_result cfg cell (cfg.handles cap.target) before count loaded
  have subheap := CellArenaLaws.detachment_erases_without_replacing_payloads cfg.keys before.holders before.cells cell _ kernel
  exact ⟨subheap,List.length_set,old.readonly,old.callback,old.guard,old.foreignTask,old.foreignRow,old.binding,old.context,
    old.observer,old.peerWork,old.canonical,old.selected,old.nextTicket,old.nextRequest,old.dispatched,old.returned,old.events⟩

theorem rescued_target_derives_complete_consumed_ownership
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (ownerTable : OwnershipCounters.Table) (last : Bool)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (invocation : cap.control.invocation = some cell)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)))
    (released : OwnershipCounters.release targetKeys before.owners cap.target = some (ownerTable,last))
    (positive : 0 < OwnershipCounters.get targetKeys ownerTable cap.target) :
    MultiTargetInvariant.Ownership cfg (consumedDetached cfg who cap cell ownerTable before) := by
  have owned := actual_detachment_derives_complete_internal_storage_ownership cfg who cap cell before ownerTable last valid ready invocation count loaded released
  have sameRoots := detached_invocation_has_the_same_actual_roots_as_consumed_alias_storage cfg who cap cell 0 ownerTable before ready.arguments ready.frames
  have roots : roots (consumedDetached cfg who cap cell ownerTable before) = roots (consumedAlias cfg who cap cell 0 before) := rfl
  have actualPositive : 0 < CellOwners.cellCount (cfg.handles cap.target) (before.cells.set cell none) := by
    have balance : OwnershipCounters.get targetKeys ownerTable cap.target = CellOwners.cellCount (cfg.handles cap.target) (before.cells.set cell none) := owned.objects cap.target
    rw [← balance]; exact positive
  refine ⟨?_,owned.occupied,owned.objects,?_,?_⟩
  · intro query
    rw [roots,← sameRoots]; exact owned.counted query
  · intro target
    by_cases same : target = cap.target
    · subst target
      have alive : (before.rows cap.target).live = true := (owned.live cap.target).trans (decide_eq_true (Or.inl actualPositive))
      simp only [consumedDetached,consumedAlias,setTask,setRow,↓reduceIte]
      rw [alive]
      exact (decide_eq_true (Or.inl actualPositive)).symm
    · simpa only [consumedDetached,consumedAlias,detached,staged,MultiTargetCallback.setCapsule,setTask,setRow,same,↓reduceIte] using owned.live target
  · intro target
    by_cases same : target = cap.target <;>
      simpa only [consumedDetached,consumedAlias,detached,staged,MultiTargetCallback.setCapsule,setTask,setRow,same,↓reduceIte] using owned.canonical target

theorem actual_finish_with_a_rescued_target_uses_the_final_scalar_release
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (ownerTable : OwnershipCounters.Table) (last : Bool) (ready : Ready cfg who cap before)
    (invocation : cap.control.invocation = some cell)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)))
    (released : OwnershipCounters.release targetKeys before.owners cap.target = some (ownerTable,last))
    (positive : 0 < OwnershipCounters.get targetKeys ownerTable cap.target) :
    MultiTargetCallback.finish cfg who before =
      MultiTargetCallback.completeReturn cfg who cap (consumedDetached cfg who cap cell ownerTable before) := by
  have guard : (MultiTargetCallback.associated cfg before who cap &&
      decide (before.selected = who ∧ cap.control.next = 2 ∧ cap.control.arguments = [] ∧
        cap.control.argumentFrames = [] ∧ cap.control.waiting = none) &&
      !cap.control.awaitingStart && !cap.control.paused) = true := by
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨ready.associated,decide_eq_true
        ⟨ready.selected,ready.position,ready.arguments,ready.frames,ready.waiting⟩⟩,ready.registered⟩,ready.unpaused⟩
  have actualDrop := guarded_actual_invocation_detachment_does_not_redispatch cfg who cap cell before ownerTable last ready count loaded released
  have nonzero : OwnershipCounters.get targetKeys ownerTable cap.target ≠ 0 := Nat.ne_of_gt positive
  simp only [MultiTargetCallback.finish,ready.stored,Bind.bind,Option.bind_some,guard,↓reduceIte,ready.running,invocation]
  simp only [staged,ready.running] at actualDrop
  rw [actualDrop]
  simp only [Option.bind_some,detached,nonzero,↓reduceIte,consumedDetached,consumedAlias,staged,MultiTargetCallback.setCapsule,setTask,setRow]
  congr 2
  funext query
  by_cases same : query = who <;> simp only [same,↓reduceIte]

theorem current_finish_is_total_and_valid_when_another_strong_payload_keeps_target_alive
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (invocation : cap.control.invocation = some cell)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (rescued : 2 ≤ OwnershipCounters.get targetKeys before.owners cap.target) :
    ∃ after, MultiTargetCallback.finish cfg who before = some after ∧ MultiTargetInvariant.Valid cfg after ∧
      (after.tasks who).callback = none ∧ CellOwners.lookup after.cells cell = none ∧
      (after.rows cap.target).live = true ∧
      OwnershipCounters.get targetKeys after.owners cap.target + 1 = OwnershipCounters.get targetKeys before.owners cap.target ∧
      (after.rows cap.target).canonical = (before.rows cap.target).canonical ∧
      (after.tasks who).argumentObserver = (before.tasks who).argumentObserver := by
  let extra := OwnershipCounters.get targetKeys before.owners cap.target - 2
  have owners : OwnershipCounters.get targetKeys before.owners cap.target = extra+2 := by dsimp only [extra]; omega
  let ownerTable := Views.put before.owners (targetKeys.key cap.target) (extra+1)
  have released : OwnershipCounters.release targetKeys before.owners cap.target = some (ownerTable,false) := by simp only [OwnershipCounters.release,owners,ownerTable]
  have positive : 0 < OwnershipCounters.get targetKeys ownerTable cap.target := by
    simp only [ownerTable,OwnershipCounters.get,Views.get_put_here,Option.getD_some]; omega
  obtain ⟨ticket,_guard,_task,_identity,actualInvocation,actualLoaded,_readonly⟩ := ready_finish_has_the_actual_guard_and_strong_readonly_invocation cfg who cap before ready
  have same : cell = ticket.argument := Option.some.inj (invocation.symm.trans actualInvocation)
  have loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)) := by rw [same]; exact actualLoaded
  let current := consumedDetached cfg who cap cell ownerTable before
  have footprint := actual_final_holder_detachment_derives_the_consumed_footprint cfg who cap cell before ownerTable count loaded
  have owned := rescued_target_derives_complete_consumed_ownership cfg who cap cell before ownerTable false valid ready invocation count loaded released positive
  obtain ⟨returned,closed⟩ := derived_consumed_storage_closes_to_complete_current_validity cfg who cap before current valid ready footprint owned
  have actual := actual_finish_with_a_rescued_target_uses_the_final_scalar_release cfg who cap cell before ownerTable false ready invocation count loaded released positive
  rw [returned] at actual
  obtain ⟨cells,_holders,ownerState,rows,_roots⟩ := consumed_return_preserves_current_storage_and_every_owning_root who cap current
  refine ⟨returnedState who cap current,actual,closed,?_,?_,?_,?_,?_,?_⟩
  · exact (MultiTargetCallbackLaws.successful_finish_consumes_the_actual_current_callback_slot cfg who before _ actual).1
  · rw [cells]
    exact CellOwners.lookup_set_here before.cells cell none (CellOwners.occupied_location_is_within_table _ _ _ loaded)
  · rw [closed.ownership.live,cells]
    have actualPositive : 0 < CellOwners.cellCount (cfg.handles cap.target) current.cells := by rw [← owned.objects]; exact positive
    exact decide_eq_true (Or.inl actualPositive)
  · rw [ownerState,owners]
    change OwnershipCounters.get targetKeys ownerTable cap.target + 1 = extra+2
    simp only [ownerTable,OwnershipCounters.get,Views.get_put_here,Option.getD_some]
  · rw [rows]; simp only [current,consumedDetached,consumedAlias,setTask,setRow,↓reduceIte]
  · rw [(actual_return_keeps_all_capsule_context_observer_and_selection_fields who cap current).2.2.1]
    exact footprint.observer

end PerlLocal.MultiTargetFinishRescued
