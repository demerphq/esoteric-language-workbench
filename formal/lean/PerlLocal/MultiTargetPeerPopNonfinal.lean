import PerlLocal.MultiTargetPeerPopClosure

/-! Actual peer-pop publication for a scalar with other holders. No payload
owner is removed and no child can be entered. No-child validity is derived
from current roots and the real radix decrement, not assumed afterward. -/
namespace PerlLocal.MultiTargetPeerPopNonfinal
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetPeerPopClosure
set_option autoImplicit false

def result (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell extra : Nat) (before : State) : State :=
  { publishedView request remaining before with holders := Views.put before.holders (cfg.keys.key cell) (extra+1) }

theorem actual_nonfinal_peer_pop_has_its_derived_no_child_footprint
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell extra : Nat) (before : State) :
    MultiTargetPeerPopClosure.Frame request remaining before (result cfg request remaining cell extra before) := by
  exact ⟨⟨_,_,_,rfl⟩,fun _ _ loaded => loaded,rfl⟩

theorem actual_nonfinal_peer_pop_derives_complete_current_storage_ownership
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell extra : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (count : OwnershipCounters.get cfg.keys before.holders cell = extra+2) :
    MultiTargetInvariant.Ownership cfg (result cfg request remaining cell extra before) := by
  have scalarRelease : OwnershipCounters.release cfg.keys before.holders cell = some (Views.put before.holders (cfg.keys.key cell) (extra+1),false) := by
    simp only [OwnershipCounters.release,count]
  have kernel := HolderDetach.nonfinal_release_keeps_storage cfg.keys before.holders _ cell before.cells CellOwners.lookup
    (fun cells location => cells.set location none) scalarRelease
  have coherent := CellArenaLaws.successful_release_preserves_occupancy cfg.keys before.holders before.cells cell _ valid.ownership.occupied kernel
  have delta := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys before.holders _ cell false scalarRelease).2.1
  have footprint := actual_nonfinal_peer_pop_has_its_derived_no_child_footprint cfg request remaining cell extra before
  have rootEq := no_child_publication_keeps_the_actual_dequeued_roots request remaining before _ footprint
  have debt := actual_needs_pop_dequeue_has_exactly_one_root_occurrence_debt cfg request remaining cell before authority actualPosition
  refine ⟨?_,coherent,valid.ownership.objects,valid.ownership.live,valid.ownership.canonical⟩
  intro query
  have counted := valid.ownership.counted query
  have rootDelta := debt query
  rw [← rootEq] at rootDelta
  have cacheDelta := delta query
  change OwnershipCounters.get cfg.keys (Views.put before.holders (cfg.keys.key cell) (extra+1)) query = _
  omega

theorem actual_nonfinal_peer_pop_is_the_exact_forward_public_operation
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell extra : Nat) (before : State)
    (authority : Authority cfg request before) (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (count : OwnershipCounters.get cfg.keys before.holders cell = extra+2) :
    MultiTargetPeerOperation.pop cfg request before = some (result cfg request remaining cell extra before) := by
  have actualDrop : dropCell cfg (.peer request) cell (dequeued request remaining before) =
      some { dequeued request remaining before with holders := Views.put before.holders (cfg.keys.key cell) (extra+1) } := by
    simp only [dropCell,CellArenaLaws.kernel,HolderDetach.release,dequeued,setTask,OwnershipCounters.release,count,
      Bind.bind,Option.bind_some,Bool.false_eq_true,↓reduceIte]
  have operation := actual_needs_pop_decomposes_at_its_real_dequeued_scalar_release cfg request remaining cell before authority selected actualPosition
  rw [operation,actualDrop]
  have idle : ((dequeued request remaining before).tasks request.peer).callback = none := by
    simpa only [dequeued,setTask,↓reduceIte] using authority.idle
  simp only [Option.bind_some,idle,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    MultiTargetPeerOperation.readyToReply,result,publishedView,dequeued,setTask,authority.idle,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  congr 2
  funext task
  by_cases same : task = request.peer <;> simp only [same,↓reduceIte]

theorem a_peer_pop_with_a_surviving_scalar_alias_is_total_and_completely_valid
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (storedWork : (before.tasks request.peer).peerWork = some { request,stage := .needsPop })
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (shared : 2 ≤ OwnershipCounters.get cfg.keys before.holders cell) :
    ∃ after, MultiTargetPeerOperation.pop cfg request before = some after ∧ MultiTargetInvariant.Valid cfg after ∧
      (after.tasks request.peer).callback = none ∧ (after.tasks request.peer).peerWork = some { request,stage := .afterPop } ∧
      after.cells = before.cells ∧ after.owners = before.owners ∧ after.rows = before.rows ∧
      after.tasks request.owner = before.tasks request.owner := by
  have authority := valid_needs_pop_work_derives_the_actual_waiting_owner_and_idle_peer_authority cfg request before valid storedWork
  let extra := OwnershipCounters.get cfg.keys before.holders cell - 2
  have count : OwnershipCounters.get cfg.keys before.holders cell = extra+2 := by dsimp only [extra]; omega
  let after := result cfg request remaining cell extra before
  have actual := actual_nonfinal_peer_pop_is_the_exact_forward_public_operation cfg request remaining cell extra before authority selected actualPosition count
  have frame := actual_nonfinal_peer_pop_has_its_derived_no_child_footprint cfg request remaining cell extra before
  have owned := actual_nonfinal_peer_pop_derives_complete_current_storage_ownership cfg request remaining cell extra before valid authority actualPosition count
  have closed := derived_no_child_storage_closes_to_complete_current_validity cfg request remaining (some cell) before after valid authority frame owned actualPosition
  refine ⟨after,actual,closed,?_,?_,rfl,rfl,rfl,?_⟩
  · simpa only [after,result,publishedView,setTask,↓reduceIte] using authority.idle
  · simp only [after,result,publishedView,setTask,↓reduceIte]
  · simp only [after,result,publishedView,setTask,Ne.symm authority.different,↓reduceIte]

end PerlLocal.MultiTargetPeerPopNonfinal
