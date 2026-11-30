import PerlLocal.MultiTargetPeerPopNonfinal

/-! Final peer scalar release with another strong owner of its target.
The scalar expires; the target stays live without child entry. -/
namespace PerlLocal.MultiTargetPeerPopOwnerKept
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetPeerPopClosure
set_option autoImplicit false

def result (cfg : Config) (request : Request) (remaining : List (Option Nat))
    (cell : Nat) (target : Target) (extra : Nat) (before : State) : State :=
  { publishedView request remaining before with
    cells := before.cells.set cell none
    holders := Views.erase before.holders (cfg.keys.key cell)
    owners := Views.put before.owners (targetKeys.key target) (extra+1) }

theorem actual_final_scalar_with_another_target_owner_has_its_no_child_footprint
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target)
    (extra : Nat) (before : State)
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target))) :
    MultiTargetPeerPopClosure.Frame request remaining before (result cfg request remaining cell target extra before) := by
  have kernel := MultiTargetFinishDetach.actual_last_invocation_holder_has_the_actual_tombstoned_kernel_result cfg cell (cfg.handles target) before count loaded
  have subheap := CellArenaLaws.detachment_erases_without_replacing_payloads cfg.keys before.holders before.cells cell _ kernel
  exact ⟨⟨_,_,_,rfl⟩,subheap,List.length_set⟩

theorem actual_final_scalar_with_another_target_owner_derives_complete_storage_ownership
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target)
    (extra : Nat) (before : State) (valid : MultiTargetInvariant.Valid cfg before)
    (authority : Authority cfg request before)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (owners : OwnershipCounters.get targetKeys before.owners target = extra+2)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target))) :
    MultiTargetInvariant.Ownership cfg (result cfg request remaining cell target extra before) := by
  let after := result cfg request remaining cell target extra before
  have scalarRelease : OwnershipCounters.release cfg.keys before.holders cell = some (Views.erase before.holders (cfg.keys.key cell),true) := by
    simp only [OwnershipCounters.release,count]
  have ownerRelease : OwnershipCounters.release targetKeys before.owners target = some (Views.put before.owners (targetKeys.key target) (extra+1),false) := by
    simp only [OwnershipCounters.release,owners]
  have kernel := MultiTargetFinishDetach.actual_last_invocation_holder_has_the_actual_tombstoned_kernel_result cfg cell (cfg.handles target) before count loaded
  have scalarDelta := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys before.holders _ cell true scalarRelease).2.1
  have ownerDelta := (OwnershipCounters.successful_release_decrements_exactly_one_count targetKeys before.owners _ target false ownerRelease).2.1
  have coherent := CellArenaLaws.successful_release_preserves_occupancy cfg.keys before.holders before.cells cell _ valid.ownership.occupied kernel
  have frame := actual_final_scalar_with_another_target_owner_has_its_no_child_footprint cfg request remaining cell target extra before count loaded
  have rootEq := no_child_publication_keeps_the_actual_dequeued_roots request remaining before after frame
  have debt := actual_needs_pop_dequeue_has_exactly_one_root_occurrence_debt cfg request remaining cell before authority actualPosition
  have objects (query : Target) : OwnershipCounters.get targetKeys after.owners query = CellOwners.cellCount (cfg.handles query) after.cells := by
    have payloads := CellArenaLaws.detached_payload_accounts_for_the_only_removed_owner cfg.keys before.holders before.cells cell _ (cfg.handles query) kernel
    simp only [CellArenaLaws.detachedOwner,WeakSlots.owns,MultiTargetFinishDetach.physical_target_handles_identify_their_logical_target] at payloads
    have decrement := ownerDelta query
    have original := valid.ownership.objects query
    change OwnershipCounters.get targetKeys (Views.put before.owners (targetKeys.key target) (extra+1)) query = CellOwners.cellCount (cfg.handles query) (before.cells.set cell none)
    by_cases same : query = target
    · subst query
      simp only [↓reduceIte] at decrement payloads
      omega
    · have reverse : target ≠ query := Ne.symm same
      simp only [ite_eq_right same,ite_eq_right reverse,Nat.add_zero] at decrement payloads
      omega
  have positive : 0 < CellOwners.cellCount (cfg.handles target) after.cells := by
    rw [← objects]
    change 0 < OwnershipCounters.get targetKeys (Views.put before.owners (targetKeys.key target) (extra+1)) target
    simp only [OwnershipCounters.get,Views.get_put_here,Option.getD_some]; omega
  refine ⟨?_,coherent,objects,?_,valid.ownership.canonical⟩
  · intro query
    have counted := valid.ownership.counted query
    have rootDelta := debt query
    rw [← rootEq] at rootDelta
    have delta := scalarDelta query
    have rootCount : OwnershipCounters.get cfg.keys before.holders query = OwnershipCounters.occurrences query (roots after) + (if query = cell then 1 else 0) := by
      rw [valid.ownership.counted]; exact rootDelta
    change OwnershipCounters.get cfg.keys (Views.erase before.holders (cfg.keys.key cell)) query = OwnershipCounters.occurrences query (roots after)
    omega
  · intro query
    have payloads := CellArenaLaws.detached_payload_accounts_for_the_only_removed_owner cfg.keys before.holders before.cells cell _ (cfg.handles query) kernel
    simp only [CellArenaLaws.detachedOwner,WeakSlots.owns,MultiTargetFinishDetach.physical_target_handles_identify_their_logical_target] at payloads
    change (before.rows query).live = decide (0 < CellOwners.cellCount (cfg.handles query) after.cells ∨ (before.rows query).active.isSome = true)
    by_cases same : query = target
    · subst query
      have originalPositive : 0 < CellOwners.cellCount (cfg.handles target) before.cells := by rw [← valid.ownership.objects,owners]; omega
      rw [valid.ownership.live,decide_eq_true (Or.inl originalPositive),decide_eq_true (Or.inl positive)]
    · have reverse : target ≠ query := Ne.symm same
      simp only [ite_eq_right reverse,Nat.add_zero] at payloads
      have unchanged : CellOwners.cellCount (cfg.handles query) after.cells = CellOwners.cellCount (cfg.handles query) before.cells := payloads.symm
      rw [unchanged]; exact valid.ownership.live query

theorem actual_final_scalar_with_another_target_owner_is_the_exact_public_pop
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target)
    (extra : Nat) (before : State) (authority : Authority cfg request before)
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (count : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (owners : OwnershipCounters.get targetKeys before.owners target = extra+2)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target))) :
    MultiTargetPeerOperation.pop cfg request before = some (result cfg request remaining cell target extra before) := by
  have actualDrop : dropCell cfg (.peer request) cell (dequeued request remaining before) =
      some { dequeued request remaining before with
        cells := before.cells.set cell none
        holders := Views.erase before.holders (cfg.keys.key cell)
        owners := Views.put before.owners (targetKeys.key target) (extra+1) } := by
    simp only [dropCell,CellArenaLaws.kernel,HolderDetach.release,dequeued,setTask,OwnershipCounters.release,count,
      Bind.bind,Option.bind_some,↓reduceIte,loaded,Option.map_some,dispatch,ReferentDispatch.release,
      admitted_full_handles_resolve_to_their_own_target_rows,owners,Bool.false_eq_true]
  have operation := actual_needs_pop_decomposes_at_its_real_dequeued_scalar_release cfg request remaining cell before authority selected actualPosition
  rw [operation,actualDrop]
  simp only [Option.bind_some,dequeued,setTask,↓reduceIte,authority.idle,Option.isSome_none,Bool.false_eq_true,
    MultiTargetPeerOperation.readyToReply,result,publishedView,setTask]
  congr 2
  funext task
  by_cases same : task = request.peer <;> simp only [same,↓reduceIte]


theorem final_scalar_peer_pop_with_another_strong_owner_is_total_and_completely_valid
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (storedWork : (before.tasks request.peer).peerWork = some { request,stage := .needsPop })
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (single : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (rescued : 2 ≤ OwnershipCounters.get targetKeys before.owners target) :
    ∃ after, MultiTargetPeerOperation.pop cfg request before = some after ∧ MultiTargetInvariant.Valid cfg after ∧
      (after.tasks request.peer).callback = none ∧ (after.tasks request.peer).peerWork = some { request,stage := .afterPop } ∧
      CellOwners.lookup after.cells cell = none ∧ (after.rows target).live = true ∧
      OwnershipCounters.get targetKeys after.owners target + 1 = OwnershipCounters.get targetKeys before.owners target ∧
      after.tasks request.owner = before.tasks request.owner := by
  have authority := valid_needs_pop_work_derives_the_actual_waiting_owner_and_idle_peer_authority cfg request before valid storedWork
  let extra := OwnershipCounters.get targetKeys before.owners target - 2
  have count : OwnershipCounters.get targetKeys before.owners target = extra+2 := by dsimp only [extra]; omega
  let after := result cfg request remaining cell target extra before
  have actual := actual_final_scalar_with_another_target_owner_is_the_exact_public_pop cfg request remaining cell target extra before authority selected actualPosition single count loaded
  have frame := actual_final_scalar_with_another_target_owner_has_its_no_child_footprint cfg request remaining cell target extra before single loaded
  have owned := actual_final_scalar_with_another_target_owner_derives_complete_storage_ownership cfg request remaining cell target extra before valid authority actualPosition single count loaded
  have closed := derived_no_child_storage_closes_to_complete_current_validity cfg request remaining (some cell) before after valid authority frame owned actualPosition
  refine ⟨after,actual,closed,?_,?_,?_,?_,?_,?_⟩
  · simpa only [after,result,publishedView,setTask,↓reduceIte] using authority.idle
  · simp only [after,result,publishedView,setTask,↓reduceIte]
  · exact CellOwners.lookup_set_here _ cell none (CellOwners.occupied_location_is_within_table _ _ _ loaded)
  · rw [closed.ownership.live]
    have positive : 0 < CellOwners.cellCount (cfg.handles target) after.cells := by
      rw [← closed.ownership.objects]
      change 0 < OwnershipCounters.get targetKeys (Views.put before.owners (targetKeys.key target) (extra+1)) target
      simp only [OwnershipCounters.get,Views.get_put_here,Option.getD_some]; omega
    exact decide_eq_true (Or.inl positive)
  · rw [count]
    change OwnershipCounters.get targetKeys (Views.put before.owners (targetKeys.key target) (extra+1)) target + 1 = extra+2
    simp only [OwnershipCounters.get,Views.get_put_here,Option.getD_some]
  · simp only [after,result,publishedView,setTask,Ne.symm authority.different,↓reduceIte]

end PerlLocal.MultiTargetPeerPopOwnerKept
