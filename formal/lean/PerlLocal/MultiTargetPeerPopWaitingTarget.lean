import PerlLocal.MultiTargetPeerPopSource

/-! A peer popping a reference to its waiting owner's target cannot start a
second destructor for that target. Actual parked roots make zero owners
unreachable, independently of the defensive active-guard suppression branch. -/
namespace PerlLocal.MultiTargetPeerPopWaitingTarget
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetGuestGuards
set_option autoImplicit false

theorem waiting_owner_keeps_its_actual_readonly_strong_invocation_and_argument_holder
    (cfg : Config) (request : Request) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before) :
    ∃ cap cell, (before.tasks request.owner).callback = some cap ∧ cap.target = request.target ∧
      cap.mode = .waiting request ∧ cap.control.invocation = some cell ∧ cap.control.arguments = [cell] ∧
      CellOwners.lookup before.cells cell = some (.strong (cfg.handles request.target)) ∧
      writable before cell = false ∧ 2 ≤ OwnershipCounters.get cfg.keys before.holders cell := by
  obtain ⟨cap,stored,waiting,_ownerWork,_site⟩ := authority.owner
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before request.owner cap valid stored
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have mode := contract.2
  simp only [waiting,Bool.and_eq_true] at mode
  have position := of_decide_eq_true mode.1.2
  obtain ⟨cell,invocation,arguments,_frames,_waiting,loaded,readonly,count⟩ :=
    MultiTargetCurrentClear.valid_one_position_capsule_derives_actual_invocation_argument_shape_and_support cfg request.owner cap before valid stored position
  have matched := authority.matched
  simp only [MultiTargetPeerOperation.matchingWaitingRequest,stored,waiting] at matched
  cases active : (before.rows request.target).active with
  | none => rw [active] at matched; cases matched
  | some ticket =>
    simp only [active,Bool.and_eq_true] at matched
    have target := (of_decide_eq_true matched.1.1).2.2.1
    exact ⟨cap,cell,stored,target,waiting,invocation,arguments,by simpa only [target] using loaded,readonly,count⟩

theorem two_distinct_actual_strong_scalars_supply_two_target_payload_owners
    (cells : CellOwners.Cells) (first second : Nat) (handle : WeakSlots.Handle)
    (different : first ≠ second)
    (firstLoaded : CellOwners.lookup cells first = some (.strong handle))
    (secondLoaded : CellOwners.lookup cells second = some (.strong handle)) :
    2 ≤ CellOwners.cellCount handle cells := by
  have retained : CellOwners.lookup (cells.set first none) second = some (.strong handle) := by
    rw [CellOwners.lookup_set_elsewhere _ first second none different]; exact secondLoaded
  have positive := MultiTargetFinishSource.occupied_strong_scalar_has_a_positive_actual_payload_owner_count (cells.set first none) second handle retained
  have delta := CellOwners.replacing_cell_changes_only_its_value_ownership cells first (.strong handle) none handle firstLoaded
  simp only [CellOwners.entryOwns,WeakSlots.owns,↓reduceIte,Nat.add_zero] at delta
  omega

theorem a_final_peer_scalar_for_the_waiting_target_has_an_independent_surviving_payload_owner
    (cfg : Config) (request : Request) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles request.target)))
    (single : OwnershipCounters.get cfg.keys before.holders cell = 1) :
    2 ≤ OwnershipCounters.get targetKeys before.owners request.target := by
  obtain ⟨_cap,argument,_stored,_target,_waiting,_invocation,_arguments,argumentLoaded,_readonly,holders⟩ :=
    waiting_owner_keeps_its_actual_readonly_strong_invocation_and_argument_holder cfg request before valid authority
  have different : cell ≠ argument := by intro same; rw [← same,single] at holders; omega
  rw [valid.ownership.objects]
  exact two_distinct_actual_strong_scalars_supply_two_target_payload_owners before.cells cell argument (cfg.handles request.target) different loaded argumentLoaded

theorem a_waiting_target_reference_uses_either_nonfinal_scalar_or_nonfinal_target_release
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles request.target))) :
    2 ≤ OwnershipCounters.get cfg.keys before.holders cell ∨
      (OwnershipCounters.get cfg.keys before.holders cell = 1 ∧ 2 ≤ OwnershipCounters.get targetKeys before.owners request.target) := by
  have positive := actual_needs_pop_position_supplies_a_positive_scalar_holder_count cfg request remaining cell before valid authority actualPosition
  by_cases shared : 2 ≤ OwnershipCounters.get cfg.keys before.holders cell
  · exact Or.inl shared
  · have single : OwnershipCounters.get cfg.keys before.holders cell = 1 := by omega
    exact Or.inr ⟨single,a_final_peer_scalar_for_the_waiting_target_has_an_independent_surviving_payload_owner cfg request cell before valid authority loaded single⟩


theorem actual_scalar_release_for_the_waiting_target_is_total_without_child_entry
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles request.target))) :
    ∃ after, dropCell cfg (.peer request) cell (dequeued request remaining before) = some after ∧
      (after.tasks request.peer).callback = none ∧ after.tasks request.owner = before.tasks request.owner ∧
      after.rows = before.rows ∧ after.nextTicket = before.nextTicket ∧ after.dispatched = before.dispatched ∧
      after.events = before.events := by
  have cases := a_waiting_target_reference_uses_either_nonfinal_scalar_or_nonfinal_target_release cfg request remaining cell before valid authority actualPosition loaded
  rcases cases with shared | ⟨single,rescued⟩
  · let extra := OwnershipCounters.get cfg.keys before.holders cell - 2
    have count : OwnershipCounters.get cfg.keys before.holders cell = extra+2 := by dsimp only [extra]; omega
    let after := { dequeued request remaining before with holders := Views.put before.holders (cfg.keys.key cell) (extra+1) }
    have actual : dropCell cfg (.peer request) cell (dequeued request remaining before) = some after := by
      simp only [dropCell,CellArenaLaws.kernel,HolderDetach.release,dequeued,setTask,OwnershipCounters.release,count,
        Bind.bind,Option.bind_some,Bool.false_eq_true,↓reduceIte,after]
    refine ⟨after,actual,?_,?_,rfl,rfl,rfl,rfl⟩
    · simpa only [after,dequeued,setTask,↓reduceIte] using authority.idle
    · simp only [after,dequeued,setTask,Ne.symm authority.different,↓reduceIte]
  · let extra := OwnershipCounters.get targetKeys before.owners request.target - 2
    have count : OwnershipCounters.get targetKeys before.owners request.target = extra+2 := by dsimp only [extra]; omega
    let ownerTable := Views.put before.owners (targetKeys.key request.target) (extra+1)
    let after := { dequeued request remaining before with
      cells := before.cells.set cell none
      holders := Views.erase before.holders (cfg.keys.key cell)
      owners := ownerTable }
    have actual : dropCell cfg (.peer request) cell (dequeued request remaining before) = some after := by
      simp only [dropCell,CellArenaLaws.kernel,HolderDetach.release,dequeued,setTask,OwnershipCounters.release,single,
        Bind.bind,Option.bind_some,↓reduceIte,loaded,Option.map_some,dispatch,ReferentDispatch.release,
        admitted_full_handles_resolve_to_their_own_target_rows,count,Bool.false_eq_true,after,ownerTable]
    refine ⟨after,actual,?_,?_,rfl,rfl,rfl,rfl⟩
    · simpa only [after,dequeued,setTask,↓reduceIte] using authority.idle
    · simp only [after,dequeued,setTask,Ne.symm authority.different,↓reduceIte]

theorem public_peer_pop_of_the_waiting_target_advances_work_without_new_finalizer_dispatch
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles request.target))) :
    ∃ after, MultiTargetPeerOperation.pop cfg request before = some after ∧
      (after.tasks request.peer).callback = none ∧
      (after.tasks request.peer).peerWork = some { request,stage := .afterPop } ∧
      after.tasks request.owner = before.tasks request.owner ∧
      MultiTargetPeerOperation.matchingWaitingRequest cfg request after = true ∧
      after.nextTicket = before.nextTicket ∧ after.dispatched = before.dispatched ∧ after.events = before.events := by
  obtain ⟨released,actual,idle,owner,rows,frontier,history,events⟩ :=
    actual_scalar_release_for_the_waiting_target_is_total_without_child_entry cfg request remaining cell before valid authority actualPosition loaded
  have published := actual_needs_pop_decomposes_at_its_real_dequeued_scalar_release cfg request remaining cell before authority selected actualPosition
  rw [actual] at published
  simp only [Option.bind_some,idle,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at published
  let after := MultiTargetPeerOperation.readyToReply request released
  have ownerAfter : after.tasks request.owner = before.tasks request.owner := by
    simp only [after,MultiTargetPeerOperation.readyToReply,setTask,Ne.symm authority.different,↓reduceIte,owner]
  refine ⟨after,published,?_,?_,ownerAfter,?_,frontier,history,events⟩
  · simpa only [after,MultiTargetPeerOperation.readyToReply,setTask,↓reduceIte] using idle
  · simp only [after,MultiTargetPeerOperation.readyToReply,setTask,↓reduceIte]
  · have rowsAfter : after.rows = before.rows := rows
    simpa only [MultiTargetPeerOperation.matchingWaitingRequest,ownerAfter,rowsAfter] using authority.matched


theorem a_distinct_child_target_has_no_active_guard_at_the_actual_needs_pop_source
    (cfg : Config) (request : Request) (target : Target) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (different : target ≠ request.target) : (before.rows target).active = none := by
  obtain ⟨owner,_cell,stored,ownerTarget,_waiting,_invocation,_arguments,_loaded,_readonly,_count⟩ :=
    waiting_owner_keeps_its_actual_readonly_strong_invocation_and_argument_holder cfg request before valid authority
  have member : target ∈ [Target.first,.second] := by cases target <;> simp only [List.mem_cons,List.not_mem_nil,or_false,or_true,true_or]
  have forward := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.guards).1 target member
  cases active : (before.rows target).active with
  | none => rfl
  | some ticket =>
    simp only [active] at forward
    have tasks : ticket.task = request.peer ∨ ticket.task = request.owner := by have distinct := authority.different; omega
    rcases tasks with peer | owning
    · rw [peer,authority.idle] at forward; cases forward
    · rw [owning,stored] at forward
      have fields := of_decide_eq_true forward
      exact False.elim (different (fields.1.symm.trans ownerTarget))

end PerlLocal.MultiTargetPeerPopWaitingTarget
