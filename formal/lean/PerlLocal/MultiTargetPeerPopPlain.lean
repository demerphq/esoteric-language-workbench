import PerlLocal.MultiTargetPeerPopWaitingValid

/-! Actual final-holder release of plain scalars, including live or expired
weak payloads. Removing a weak scalar never decrements referent ownership. -/
namespace PerlLocal.MultiTargetPeerPopPlain
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetPeerPopClosure
set_option autoImplicit false

def result (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (before : State) : State :=
  { publishedView request remaining before with
    cells := before.cells.set cell none
    holders := Views.erase before.holders (cfg.keys.key cell) }

theorem a_loaded_plain_scalar_contributes_no_strong_payload_owner
    (value : WeakSlots.Value) (plain : MixedLifetime.noStrongPayload (some value) = true) :
    ∀ handle, WeakSlots.owns handle value = 0 := by
  intro handle
  cases value <;> first | rfl | cases plain

theorem final_plain_scalar_release_has_the_actual_tombstoned_kernel_result
    (cfg : Config) (cell : Nat) (value : WeakSlots.Value) (before : State)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some value) :
    CellArenaLaws.kernel cfg.keys before.holders cell before.cells = some {
      holders := Views.erase before.holders (cfg.keys.key cell),storage := before.cells.set cell none,detached := some value } := by
  apply HolderDetach.final_release_returns_actual_contents_after_tombstoning cfg.keys before.holders _ cell before.cells
    CellOwners.lookup (fun cells location => cells.set location none) value _ loaded
  simp only [OwnershipCounters.release,count]

theorem final_plain_peer_pop_derives_its_no_child_footprint
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (value : WeakSlots.Value) (before : State)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some value) :
    MultiTargetPeerPopClosure.Frame request remaining before (result cfg request remaining cell before) := by
  have kernel := final_plain_scalar_release_has_the_actual_tombstoned_kernel_result cfg cell value before count loaded
  exact ⟨⟨_,_,_,rfl⟩,CellArenaLaws.detachment_erases_without_replacing_payloads cfg.keys before.holders before.cells cell _ kernel,List.length_set⟩

theorem final_plain_peer_pop_derives_complete_current_storage_ownership
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (value : WeakSlots.Value) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some value)
    (plain : MixedLifetime.noStrongPayload (some value) = true) :
    MultiTargetInvariant.Ownership cfg (result cfg request remaining cell before) := by
  let after := result cfg request remaining cell before
  have release : OwnershipCounters.release cfg.keys before.holders cell = some (Views.erase before.holders (cfg.keys.key cell),true) := by
    simp only [OwnershipCounters.release,count]
  have kernel := final_plain_scalar_release_has_the_actual_tombstoned_kernel_result cfg cell value before count loaded
  have coherent := CellArenaLaws.successful_release_preserves_occupancy cfg.keys before.holders before.cells cell _ valid.ownership.occupied kernel
  have delta := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys before.holders _ cell true release).2.1
  have frame := final_plain_peer_pop_derives_its_no_child_footprint cfg request remaining cell value before count loaded
  have rootEq := no_child_publication_keeps_the_actual_dequeued_roots request remaining before after frame
  have debt := actual_needs_pop_dequeue_has_exactly_one_root_occurrence_debt cfg request remaining cell before authority actualPosition
  have payloads (handle : WeakSlots.Handle) : CellOwners.cellCount handle after.cells = CellOwners.cellCount handle before.cells := by
    have actual := CellArenaLaws.detached_payload_accounts_for_the_only_removed_owner cfg.keys before.holders before.cells cell _ handle kernel
    simp only [CellArenaLaws.detachedOwner,a_loaded_plain_scalar_contributes_no_strong_payload_owner value plain handle,Nat.add_zero] at actual
    exact actual.symm
  refine ⟨?_,coherent,?_,?_,valid.ownership.canonical⟩
  · intro query
    have source := valid.ownership.counted query
    have actualRoots := debt query
    rw [← rootEq] at actualRoots
    have sourceRoots : OwnershipCounters.get cfg.keys before.holders query = OwnershipCounters.occurrences query (roots after) + (if query = cell then 1 else 0) := by
      rw [valid.ownership.counted]; exact actualRoots
    have cacheDelta := delta query
    change OwnershipCounters.get cfg.keys (Views.erase before.holders (cfg.keys.key cell)) query = OwnershipCounters.occurrences query (roots after)
    omega
  · intro target
    change OwnershipCounters.get targetKeys before.owners target = CellOwners.cellCount (cfg.handles target) after.cells
    rw [payloads]; exact valid.ownership.objects target
  · intro target
    change (before.rows target).live = decide (0 < CellOwners.cellCount (cfg.handles target) after.cells ∨ (before.rows target).active.isSome = true)
    rw [payloads]; exact valid.ownership.live target

theorem final_plain_peer_pop_is_the_exact_forward_public_operation
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (value : WeakSlots.Value) (before : State)
    (authority : Authority cfg request before) (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some value)
    (plain : MixedLifetime.noStrongPayload (some value) = true) :
    MultiTargetPeerOperation.pop cfg request before = some (result cfg request remaining cell before) := by
  have actualDrop : dropCell cfg (.peer request) cell (dequeued request remaining before) =
      some { dequeued request remaining before with
        cells := before.cells.set cell none
        holders := Views.erase before.holders (cfg.keys.key cell) } := by
    cases value <;> first | cases plain | skip
    all_goals simp only [dropCell,CellArenaLaws.kernel,HolderDetach.release,dequeued,setTask,OwnershipCounters.release,count,
      Bind.bind,Option.bind_some,↓reduceIte,loaded,Option.map_some,dispatch,ReferentDispatch.release]
  have operation := actual_needs_pop_decomposes_at_its_real_dequeued_scalar_release cfg request remaining cell before authority selected actualPosition
  rw [operation,actualDrop]
  simp only [Option.bind_some,dequeued,setTask,↓reduceIte,authority.idle,Option.isSome_none,Bool.false_eq_true,
    MultiTargetPeerOperation.readyToReply,result,publishedView,setTask]
  congr 2
  funext task
  by_cases same : task = request.peer <;> simp only [same,↓reduceIte]

theorem final_plain_or_weak_peer_pop_is_total_and_completely_valid_without_object_owner_changes
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (value : WeakSlots.Value) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (storedWork : (before.tasks request.peer).peerWork = some { request,stage := .needsPop })
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some value)
    (plain : MixedLifetime.noStrongPayload (some value) = true)
    (single : OwnershipCounters.get cfg.keys before.holders cell = 1) :
    ∃ after, MultiTargetPeerOperation.pop cfg request before = some after ∧ MultiTargetInvariant.Valid cfg after ∧
      (after.tasks request.peer).callback = none ∧ (after.tasks request.peer).peerWork = some { request,stage := .afterPop } ∧
      CellOwners.lookup after.cells cell = none ∧ after.owners = before.owners ∧ after.rows = before.rows ∧
      after.tasks request.owner = before.tasks request.owner := by
  have authority := valid_needs_pop_work_derives_the_actual_waiting_owner_and_idle_peer_authority cfg request before valid storedWork
  let after := result cfg request remaining cell before
  have actual := final_plain_peer_pop_is_the_exact_forward_public_operation cfg request remaining cell value before authority selected actualPosition single loaded plain
  have frame := final_plain_peer_pop_derives_its_no_child_footprint cfg request remaining cell value before single loaded
  have owned := final_plain_peer_pop_derives_complete_current_storage_ownership cfg request remaining cell value before valid authority actualPosition single loaded plain
  have closed := derived_no_child_storage_closes_to_complete_current_validity cfg request remaining (some cell) before after valid authority frame owned actualPosition
  refine ⟨after,actual,closed,?_,?_,?_,rfl,rfl,?_⟩
  · simpa only [after,result,publishedView,setTask,↓reduceIte] using authority.idle
  · simp only [after,result,publishedView,setTask,↓reduceIte]
  · exact CellOwners.lookup_set_here _ cell none (CellOwners.occupied_location_is_within_table _ _ _ loaded)
  · simp only [after,result,publishedView,setTask,Ne.symm authority.different,↓reduceIte]

end PerlLocal.MultiTargetPeerPopPlain
