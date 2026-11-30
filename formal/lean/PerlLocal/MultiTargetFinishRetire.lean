import PerlLocal.MultiTargetFinishRescued

/-! Total canonical retirement from actual zero-owner released storage.
Multiplicity includes duplicate children and holdings in the other target. -/
namespace PerlLocal.MultiTargetFinishRetire
open MultiTargetFinalization MultiTargetFinishSource MultiTargetFinishPrefix MultiTargetFinishClosure
open MultiTargetFinishAlias MultiTargetFinishDetach MultiTargetFinishRescued
set_option autoImplicit false

def canonicalInput (target : Target) (released : State) : State :=
  setRow released target { released.rows target with canonical := none }

def retired (who : Fin 2) (target : Target) (drained : State) : State :=
  let unguarded := setRow drained target { drained.rows target with live := false,active := none }
  setTask unguarded who { drained.tasks who with callback := none }

theorem actual_canonical_occurrences_have_enough_cached_holders_for_retirement
    (cfg : Config) (target : Target) (children : List Nat) (released : State)
    (owned : MultiTargetInvariant.Ownership cfg released)
    (canonical : (released.rows target).canonical = some children) :
    ∀ query, OwnershipCounters.occurrences query children ≤ OwnershipCounters.get cfg.keys released.holders query := by
  intro query
  rw [owned.counted]
  cases target <;> simp only [roots,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    canonical,Option.getD_some,CounterRelease.occurrences_append] <;> omega

theorem source_plain_canonical_payloads_survive_actual_invocation_detachment
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (ownerTable : OwnershipCounters.Table) (children : List Nat)
    (valid : MultiTargetInvariant.Valid cfg before)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)))
    (canonical : (before.rows cap.target).canonical = some children) :
    ∀ child, child ∈ children → MixedLifetime.noStrongPayload
      (CellOwners.lookup (detached cfg who cap cell ownerTable before).cells child) = true := by
  have original := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original
  have member : cap.target ∈ [Target.first,.second] := by cases cap.target <;> simp only [List.mem_cons,List.not_mem_nil,or_false,or_true,true_or]
  have admitted := List.all_eq_true.mp original.1.1.1.2 cap.target member
  rw [canonical] at admitted
  intro child inChildren
  have plain := List.all_eq_true.mp admitted child inChildren
  have different : cell ≠ child := by
    intro same
    rw [← same,loaded] at plain
    cases plain
  change MixedLifetime.noStrongPayload (CellOwners.lookup (before.cells.set cell none) child) = true
  rw [CellOwners.lookup_set_elsewhere _ cell child none different]
  exact plain

theorem actual_canonical_drain_is_total_from_released_ownership_and_plain_children
    (cfg : Config) (target : Target) (children : List Nat) (released : State)
    (owned : MultiTargetInvariant.Ownership cfg released)
    (canonical : (released.rows target).canonical = some children)
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup released.cells child) = true) :
    ∃ drained, MultiTargetPlainRetirement.Drain cfg children (canonicalInput target released) drained := by
  apply MultiTargetPlainRetirement.enough_actual_plain_holders_make_the_whole_drain_total cfg children (canonicalInput target released)
  · exact owned.occupied
  · exact actual_canonical_occurrences_have_enough_cached_holders_for_retirement cfg target children released owned canonical
  · exact plain

theorem drained_canonical_storage_contains_only_retained_released_payloads
    (cfg : Config) (target : Target) (children : List Nat) (released drained : State)
    (drain : MultiTargetPlainRetirement.Drain cfg children (canonicalInput target released) drained) :
    CellArenaLaws.Subheap released.cells drained.cells := by
  intro cell value loaded
  have coherent := drain.coherent cell
  rw [loaded] at coherent
  have positive := of_decide_eq_true coherent.symm
  have retained := drain.retainedPayload cell positive
  rw [retained] at loaded
  exact loaded

theorem actual_retirement_removes_exactly_the_canonical_root_multiplicity
    (cfg : Config) (who : Fin 2) (target : Target) (children : List Nat) (released drained : State)
    (cap : Capsule) (stored : (released.tasks who).callback = some cap)
    (empty : cap.control.roots = []) (canonical : (released.rows target).canonical = some children)
    (drain : MultiTargetPlainRetirement.Drain cfg children (canonicalInput target released) drained) :
    ∀ query, OwnershipCounters.occurrences query (roots released) =
      OwnershipCounters.occurrences query (roots (retired who target drained)) + OwnershipCounters.occurrences query children := by
  obtain ⟨cells,holders,same⟩ := drain.nonstorage
  have tasks (task : Fin 2) : ((retired who target drained).tasks task).roots = (released.tasks task).roots := by
    by_cases own : task = who
    · subst task
      simp only [retired,same,canonicalInput,setTask,setRow,↓reduceIte,MultiTargetFinalization.Task.roots,
        stored,Option.toList_some,Option.toList_none,List.flatMap_cons,List.flatMap_nil,empty,List.append_nil]
    · simp only [retired,same,canonicalInput,setTask,setRow,own,↓reduceIte]
  have parents : MultiTargetGuestDomain.parentRoots (retired who target drained) = MultiTargetGuestDomain.parentRoots released := by
    simp only [MultiTargetGuestDomain.parentRoots,tasks]
  intro query
  have canonicalDelta : OwnershipCounters.occurrences query (MultiTargetGuestDomain.canonicalRoots released) =
      OwnershipCounters.occurrences query (MultiTargetGuestDomain.canonicalRoots (retired who target drained)) +
      OwnershipCounters.occurrences query children := by
    cases target <;> simp only [MultiTargetGuestDomain.canonicalRoots,retired,same,canonicalInput,setTask,setRow,
      List.flatMap_cons,List.flatMap_nil,reduceCtorEq,↓reduceIte,canonical,Option.getD_some,Option.getD_none,
      List.nil_append,List.append_nil,CounterRelease.occurrences_append] <;> omega
  change OwnershipCounters.occurrences query (MultiTargetGuestDomain.canonicalRoots released ++ MultiTargetGuestDomain.parentRoots released) =
    OwnershipCounters.occurrences query (MultiTargetGuestDomain.canonicalRoots (retired who target drained) ++ MultiTargetGuestDomain.parentRoots (retired who target drained)) + _
  rw [parents]
  simp only [CounterRelease.occurrences_append]
  omega


theorem zero_owner_canonical_drain_derives_complete_retired_storage_ownership
    (cfg : Config) (who : Fin 2) (target : Target) (children : List Nat) (released drained : State)
    (cap : Capsule) (stored : (released.tasks who).callback = some cap) (empty : cap.control.roots = [])
    (owned : MultiTargetInvariant.Ownership cfg released)
    (canonical : (released.rows target).canonical = some children)
    (zero : OwnershipCounters.get targetKeys released.owners target = 0)
    (drain : MultiTargetPlainRetirement.Drain cfg children (canonicalInput target released) drained) :
    MultiTargetInvariant.Ownership cfg (retired who target drained) := by
  have rootDelta := actual_retirement_removes_exactly_the_canonical_root_multiplicity cfg who target children released drained cap stored empty canonical drain
  obtain ⟨cells,holders,same⟩ := drain.nonstorage
  have actualCells : (retired who target drained).cells = drained.cells := rfl
  have owners : (retired who target drained).owners = released.owners := by simp only [retired,same,canonicalInput,setTask,setRow]
  have ownRow : (retired who target drained).rows target = { live := false,canonical := none,active := none } := by
    simp only [retired,same,canonicalInput,setTask,setRow,↓reduceIte]
  have foreignRow (other : Target) (different : other ≠ target) : (retired who target drained).rows other = released.rows other := by
    simp only [retired,same,canonicalInput,setTask,setRow,different,↓reduceIte]
  have payloads (other : Target) : CellOwners.cellCount (cfg.handles other) (retired who target drained).cells = CellOwners.cellCount (cfg.handles other) released.cells :=
    drain.payloadOwners (cfg.handles other)
  have noOwners : CellOwners.cellCount (cfg.handles target) released.cells = 0 := by rw [← owned.objects,zero]
  refine ⟨?_,drain.coherent,?_,?_,?_⟩
  · intro query
    have delta := drain.holderDelta query
    have roots := rootDelta query
    have source := owned.counted query
    change OwnershipCounters.get cfg.keys drained.holders query = _
    change OwnershipCounters.get cfg.keys drained.holders query + _ = OwnershipCounters.get cfg.keys released.holders query at delta
    omega
  · intro other
    rw [owners,payloads]; exact owned.objects other
  · intro other
    by_cases equal : other = target
    · subst other
      rw [ownRow,payloads,noOwners]
      rfl
    · rw [foreignRow other equal,payloads]; exact owned.live other
  · intro other
    by_cases equal : other = target
    · subst other; rw [ownRow]; rfl
    · rw [foreignRow other equal]; exact owned.canonical other

theorem actual_zero_owner_retirement_derives_the_original_consumed_footprint
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before drained : State)
    (ownerTable : OwnershipCounters.Table) (children : List Nat)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)))
    (drain : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cap.target (detached cfg who cap cell ownerTable before)) drained) :
    Consumed who cap before (retired who cap.target drained) := by
  obtain ⟨cells,holders,same⟩ := drain.nonstorage
  have kernel := actual_last_invocation_holder_has_the_actual_tombstoned_kernel_result cfg cell (cfg.handles cap.target) before count loaded
  have first := CellArenaLaws.detachment_erases_without_replacing_payloads cfg.keys before.holders before.cells cell _ kernel
  have second := drained_canonical_storage_contains_only_retained_released_payloads cfg cap.target children (detached cfg who cap cell ownerTable before) drained drain
  have length := MultiTargetGuestControl.actual_plain_cleanup_keeps_the_allocated_arena_length cfg children _ drained drain.actual
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,Or.inr ?_,?_,?_,?_,?_,?_,?_⟩
  · intro query value present
    exact first query value (second query value present)
  · change drained.cells.length = before.cells.length
    rw [length]; exact List.length_set
  all_goals first
    | (intro other different; simp only [retired,same,canonicalInput,detached,staged,MultiTargetCallback.setCapsule,setTask,setRow,different,↓reduceIte])
    | simp only [retired,same,canonicalInput,detached,staged,MultiTargetCallback.setCapsule,setTask,setRow,↓reduceIte]


theorem actual_zero_owner_finish_uses_the_total_canonical_drain
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before drained : State)
    (ownerTable : OwnershipCounters.Table) (last : Bool) (children : List Nat)
    (ready : Ready cfg who cap before) (invocation : cap.control.invocation = some cell)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)))
    (released : OwnershipCounters.release targetKeys before.owners cap.target = some (ownerTable,last))
    (zero : OwnershipCounters.get targetKeys ownerTable cap.target = 0)
    (canonical : (before.rows cap.target).canonical = some children)
    (drain : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cap.target (detached cfg who cap cell ownerTable before)) drained) :
    MultiTargetCallback.finish cfg who before =
      MultiTargetCallback.completeReturn cfg who cap (retired who cap.target drained) := by
  have guard : (MultiTargetCallback.associated cfg before who cap &&
      decide (before.selected = who ∧ cap.control.next = 2 ∧ cap.control.arguments = [] ∧
        cap.control.argumentFrames = [] ∧ cap.control.waiting = none) &&
      !cap.control.awaitingStart && !cap.control.paused) = true := by
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨ready.associated,decide_eq_true
        ⟨ready.selected,ready.position,ready.arguments,ready.frames,ready.waiting⟩⟩,ready.registered⟩,ready.unpaused⟩
  have actualDrop := guarded_actual_invocation_detachment_does_not_redispatch cfg who cap cell before ownerTable last ready count loaded released
  have actualDrain := drain.actual
  simp only [staged,ready.running] at actualDrop
  simp only [MultiTargetCallback.finish,ready.stored,Bind.bind,Option.bind_some,guard,↓reduceIte,ready.running,invocation]
  rw [actualDrop]
  simp only [Option.bind_some,detached,zero,↓reduceIte,canonical,staged,ready.running,MultiTargetCallback.setCapsule,setTask]
  simp only [canonicalInput,detached,staged,ready.running,MultiTargetCallback.setCapsule,setTask] at actualDrain
  rw [actualDrain]
  rfl

theorem current_finish_is_total_and_valid_when_scalar_and_target_ownership_end
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (invocation : cap.control.invocation = some cell)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (lastOwner : OwnershipCounters.get targetKeys before.owners cap.target = 1) :
    ∃ after, MultiTargetCallback.finish cfg who before = some after ∧ MultiTargetInvariant.Valid cfg after ∧
      (after.tasks who).callback = none ∧ CellOwners.lookup after.cells cell = none ∧
      (after.rows cap.target).live = false ∧ (after.rows cap.target).canonical = none ∧
      OwnershipCounters.get targetKeys after.owners cap.target = 0 ∧
      (after.tasks who).argumentObserver = (before.tasks who).argumentObserver := by
  let ownerTable := Views.erase before.owners (targetKeys.key cap.target)
  have released : OwnershipCounters.release targetKeys before.owners cap.target = some (ownerTable,true) := by
    simp only [OwnershipCounters.release,lastOwner,ownerTable]
  have zero : OwnershipCounters.get targetKeys ownerTable cap.target = 0 := by
    simp only [ownerTable,OwnershipCounters.get,Views.erased_key_falls_through,Option.getD_none]
  obtain ⟨ticket,active,_task,_identity,actualInvocation,actualLoaded,_readonly⟩ := ready_finish_has_the_actual_guard_and_strong_readonly_invocation cfg who cap before ready
  have same : cell = ticket.argument := Option.some.inj (invocation.symm.trans actualInvocation)
  have loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)) := by rw [same]; exact actualLoaded
  let current := detached cfg who cap cell ownerTable before
  have owned := actual_detachment_derives_complete_internal_storage_ownership cfg who cap cell before ownerTable true valid ready invocation count loaded released
  have live : (before.rows cap.target).live = true := by
    rw [valid.ownership.live,active]
    simp only [Option.isSome_some,or_true,decide_true]
  have hasCanonical := valid.ownership.canonical cap.target
  rw [live] at hasCanonical
  cases canonical : (before.rows cap.target).canonical with
  | none => rw [canonical] at hasCanonical; cases hasCanonical
  | some children =>
    have canonicalNow : (current.rows cap.target).canonical = some children := canonical
    have plain := source_plain_canonical_payloads_survive_actual_invocation_detachment cfg who cap cell before ownerTable children valid loaded canonical
    obtain ⟨drained,drain⟩ := actual_canonical_drain_is_total_from_released_ownership_and_plain_children cfg cap.target children current owned canonicalNow plain
    have stored : (current.tasks who).callback = some { cap with control := { cap.control with invocation := none } } := by
      simp only [current,detached,staged,MultiTargetCallback.setCapsule,setTask,↓reduceIte]
    have empty : ({ cap with control := { cap.control with invocation := none } } : Capsule).control.roots = [] := by
      simp only [TaskFinalizerCapsule.Control.roots,Option.toList_none,ready.arguments,ready.frames,List.nil_append]
    have retiredOwned := zero_owner_canonical_drain_derives_complete_retired_storage_ownership cfg who cap.target children current drained _ stored empty owned canonicalNow zero drain
    have footprint := actual_zero_owner_retirement_derives_the_original_consumed_footprint cfg who cap cell before drained ownerTable children count loaded drain
    obtain ⟨returned,closed⟩ := derived_consumed_storage_closes_to_complete_current_validity cfg who cap before (retired who cap.target drained) valid ready footprint retiredOwned
    have actual := actual_zero_owner_finish_uses_the_total_canonical_drain cfg who cap cell before drained ownerTable true children ready invocation count loaded released zero canonical drain
    rw [returned] at actual
    let after := returnedState who cap (retired who cap.target drained)
    obtain ⟨cells,_holders,owners,rows,_roots⟩ := consumed_return_preserves_current_storage_and_every_owning_root who cap (retired who cap.target drained)
    obtain ⟨drainedCells,drainedHolders,drainedSame⟩ := drain.nonstorage
    refine ⟨after,actual,closed,?_,?_,?_,?_,?_,?_⟩
    · exact (MultiTargetCallbackLaws.successful_finish_consumes_the_actual_current_callback_slot cfg who before _ actual).1
    · have subheap := drained_canonical_storage_contains_only_retained_released_payloads cfg cap.target children current drained drain
      have absent : CellOwners.lookup current.cells cell = none := CellOwners.lookup_set_here _ cell none (CellOwners.occupied_location_is_within_table _ _ _ loaded)
      rw [cells]
      change CellOwners.lookup drained.cells cell = none
      cases present : CellOwners.lookup drained.cells cell with
      | none => rfl
      | some value => have impossible := subheap cell value present; rw [absent] at impossible; cases impossible
    · rw [rows]; simp only [retired,setTask,setRow,↓reduceIte]
    · rw [rows]; simp only [retired,drainedSame,canonicalInput,setTask,setRow,↓reduceIte]
    · rw [owners]
      change OwnershipCounters.get targetKeys drained.owners cap.target = 0
      rw [drainedSame]; exact zero
    · rw [(actual_return_keeps_all_capsule_context_observer_and_selection_fields who cap (retired who cap.target drained)).2.2.1]
      exact footprint.observer

end PerlLocal.MultiTargetFinishRetire
