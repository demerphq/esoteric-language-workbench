import PerlLocal.MultiTargetPeerPopClosure

/-! Popping an actual hole advances matched peer work without a holder release.
It reuses the optional-holder debt law and the same publication closure. -/
namespace PerlLocal.MultiTargetPeerPopHole
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetPeerPopClosure
set_option autoImplicit false

theorem actual_hole_pop_has_the_derived_no_child_footprint
    (request : Request) (remaining : List (Option Nat)) (before : State) :
    MultiTargetPeerPopClosure.Frame request remaining before (publishedView request remaining before) := by
  exact ⟨⟨_,_,_,rfl⟩,fun _ _ loaded => loaded,rfl⟩

theorem actual_hole_pop_preserves_complete_storage_ownership_without_releasing_a_holder
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,none)) :
    MultiTargetInvariant.Ownership cfg (publishedView request remaining before) := by
  have frame := actual_hole_pop_has_the_derived_no_child_footprint request remaining before
  have roots := no_child_publication_keeps_the_actual_dequeued_roots request remaining before _ frame
  have debt := actual_needs_pop_dequeue_has_exactly_the_removed_optional_holder_debt cfg request remaining none before authority actualPosition
  refine ⟨?_,valid.ownership.occupied,valid.ownership.objects,valid.ownership.live,valid.ownership.canonical⟩
  intro query
  have delta := debt query
  simp only [Option.toList_none,OwnershipCounters.occurrences,Nat.add_zero] at delta
  rw [← roots] at delta
  change OwnershipCounters.get cfg.keys before.holders query = _
  rw [valid.ownership.counted,delta]

theorem actual_hole_pop_is_the_exact_forward_public_operation
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (before : State)
    (authority : Authority cfg request before) (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,none)) :
    MultiTargetPeerOperation.pop cfg request before = some (publishedView request remaining before) := by
  have preparation := current_needs_pop_source_has_the_actual_total_preparation cfg request remaining none before authority selected actualPosition
  simp only [MultiTargetPeerOperation.pop,preparation,Bind.bind,Option.bind_some,prepared,setTask,↓reduceIte,
    Option.toList_none,MultiTargetPeerOperation.readyToReply,publishedView]
  congr 2
  funext task
  by_cases same : task = request.peer <;> simp only [same,↓reduceIte]

theorem popping_an_actual_peer_hole_is_total_and_completely_valid
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (storedWork : (before.tasks request.peer).peerWork = some { request,stage := .needsPop })
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,none)) :
    MultiTargetPeerOperation.pop cfg request before = some (publishedView request remaining before) ∧
      MultiTargetInvariant.Valid cfg (publishedView request remaining before) := by
  have authority := valid_needs_pop_work_derives_the_actual_waiting_owner_and_idle_peer_authority cfg request before valid storedWork
  have frame := actual_hole_pop_has_the_derived_no_child_footprint request remaining before
  have owned := actual_hole_pop_preserves_complete_storage_ownership_without_releasing_a_holder cfg request remaining before valid authority actualPosition
  exact ⟨actual_hole_pop_is_the_exact_forward_public_operation cfg request remaining before authority selected actualPosition,
    derived_no_child_storage_closes_to_complete_current_validity cfg request remaining none before _ valid authority frame owned actualPosition⟩

end PerlLocal.MultiTargetPeerPopHole
