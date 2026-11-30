import PerlLocal.MultiTargetCurrentCallback

/-! Real needsPop source authority. Preparation moves the actual removed
position into its owning queue, but awaitingChild preparation is internal until
public pop has either installed a child or advanced to afterPop. -/
namespace PerlLocal.MultiTargetPeerPopSource
open MultiTargetFinalization MultiTargetGuestPeers MultiTargetGuestGuards
set_option autoImplicit false

structure Authority (cfg : Config) (request : Request) (before : State) : Prop where
  work : (before.tasks request.peer).peerWork = some { request,stage := .needsPop }
  matched : MultiTargetPeerOperation.matchingWaitingRequest cfg request before = true
  idle : (before.tasks request.peer).callback = none
  different : request.peer ≠ request.owner
  empty : (before.tasks request.peer).context.releases = []
  aliases : 0 < (before.tasks request.peer).context.aliases
  owner : ∃ cap, (before.tasks request.owner).callback = some cap ∧ cap.mode = .waiting request ∧
    (before.tasks request.owner).peerWork = none ∧ cap.returnTo = .guest

def prepared (request : Request) (remaining : List (Option Nat)) (removed : Option Nat) (before : State) : State :=
  setTask before request.peer { before.tasks request.peer with
    context := { (before.tasks request.peer).context with cells := remaining,releases := removed.toList }
    peerWork := some { request,stage := .awaitingChild } }

def dequeued (request : Request) (remaining : List (Option Nat)) (before : State) : State :=
  setTask before request.peer { before.tasks request.peer with
    context := { (before.tasks request.peer).context with cells := remaining,releases := [] }
    peerWork := some { request,stage := .awaitingChild } }

theorem valid_needs_pop_work_derives_the_actual_waiting_owner_and_idle_peer_authority
    (cfg : Config) (request : Request) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (storedWork : (before.tasks request.peer).peerWork = some { request,stage := .needsPop }) :
    Authority cfg request before := by
  have forward := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).1 request.peer (every_task_is_in_the_two_task_inventory request.peer)
  simp only [storedWork,Bool.and_eq_true] at forward
  have idle := Option.isNone_iff_eq_none.mp forward.2
  have matched := forward.1.2
  have domain := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at domain
  have context := List.all_eq_true.mp domain.1.2 request.peer (every_task_is_in_the_two_task_inventory request.peer)
  simp only [Bool.and_eq_true] at context
  have shape := of_decide_eq_true context.1.1.1.2
  cases stored : (before.tasks request.owner).callback with
  | none => simp only [MultiTargetPeerOperation.matchingWaitingRequest,stored] at matched; cases matched
  | some cap =>
    have waiting := MultiTargetReply.actual_request_matching_identifies_the_exact_stored_waiting_capsule cfg request cap before stored matched
    have contract := valid_source_supplies_each_actual_capsule_contract cfg before request.owner cap valid stored
    simp only [capsuleContract,Bool.and_eq_true] at contract
    have mode := contract.2
    simp only [waiting,Bool.and_eq_true] at mode
    have aligned := of_decide_eq_true mode.2
    have different : request.peer ≠ request.owner := aligned.2.2.2.2.1
    have original := MultiTargetReply.waiting_owner_with_idle_peer_has_no_nested_peer_work cfg request cap before valid stored waiting (Ne.symm different) idle
    exact ⟨storedWork,matched,idle,different,shape.2,shape.1,cap,stored,waiting,original⟩

theorem current_needs_pop_source_has_the_actual_total_preparation
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (removed : Option Nat) (before : State)
    (authority : Authority cfg request before) (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,removed)) :
    MultiTargetPeerOperation.prepare cfg request before = some (prepared request remaining removed before) := by
  have header : (MultiTargetPeerOperation.matchingWaitingRequest cfg request before &&
      decide (before.selected = request.peer ∧ request.peer ≠ request.owner)) = true := by
    exact (Bool.and_eq_true _ _).mpr ⟨authority.matched,decide_eq_true ⟨selected,authority.different⟩⟩
  have available : ((before.tasks request.peer).context.releases.isEmpty &&
      decide (0 < (before.tasks request.peer).context.aliases)) = true := by
    simp only [authority.empty,List.isEmpty_nil,decide_eq_true authority.aliases,Bool.and_self]
  simp only [MultiTargetPeerOperation.prepare,authority.idle,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    header,authority.work,Bind.bind,Option.bind_some,available,actualPosition,prepared,and_self,↓reduceIte]

theorem current_needs_pop_preparation_preserves_every_actual_holder_occurrence
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (removed : Option Nat) (before : State)
    (authority : Authority cfg request before) (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,removed)) :
    MultiTargetPeerOperationLaws.PreparedPop cfg request before (prepared request remaining removed before) := by
  exact MultiTargetPeerOperationLaws.successful_preparation_moves_the_actual_holder_and_matches_stored_work cfg request before _
    (current_needs_pop_source_has_the_actual_total_preparation cfg request remaining removed before authority selected actualPosition)


theorem actual_needs_pop_dequeue_has_exactly_one_root_occurrence_debt
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (before : State)
    (authority : Authority cfg request before)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell)) :
    ∀ query, OwnershipCounters.occurrences query (roots before) =
      OwnershipCounters.occurrences query (roots (dequeued request remaining before)) + (if query = cell then 1 else 0) := by
  have original := MultiTargetSingletonPop.final_position_removal_has_exactly_one_actual_holder_debt request.peer before remaining cell authority.empty actualPosition
  have taskRoots (task : Fin 2) : ((dequeued request remaining before).tasks task).roots =
      ((MultiTargetSingletonPop.debtInput request.peer remaining before).tasks task).roots := by
    by_cases same : task = request.peer <;>
      simp only [dequeued,MultiTargetSingletonPop.debtInput,setTask,same,↓reduceIte,MultiTargetFinalization.Task.roots]
  have sameRoots : roots (dequeued request remaining before) = roots (MultiTargetSingletonPop.debtInput request.peer remaining before) := by
    have rows : (dequeued request remaining before).rows = (MultiTargetSingletonPop.debtInput request.peer remaining before).rows := rfl
    simp only [roots,taskRoots,rows]
  intro query
  rw [sameRoots]; exact original query

theorem actual_needs_pop_position_supplies_a_positive_scalar_holder_count
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell)) :
    0 < OwnershipCounters.get cfg.keys before.holders cell := by
  have debt := actual_needs_pop_dequeue_has_exactly_one_root_occurrence_debt cfg request remaining cell before authority actualPosition cell
  simp only [↓reduceIte] at debt
  rw [valid.ownership.counted]; omega

theorem final_needs_pop_holder_cannot_also_be_any_remaining_root
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (single : OwnershipCounters.get cfg.keys before.holders cell = 1) :
    cell ∉ roots (dequeued request remaining before) := by
  have debt := actual_needs_pop_dequeue_has_exactly_one_root_occurrence_debt cfg request remaining cell before authority actualPosition cell
  have counted := valid.ownership.counted cell
  have zero : OwnershipCounters.occurrences cell (roots (dequeued request remaining before)) = 0 := by
    simp only [↓reduceIte] at debt; omega
  exact (OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero

theorem actual_needs_pop_decomposes_at_its_real_dequeued_scalar_release
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (before : State)
    (authority : Authority cfg request before) (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell)) :
    MultiTargetPeerOperation.pop cfg request before =
      (dropCell cfg (.peer request) cell (dequeued request remaining before)).bind (fun released =>
        if (released.tasks request.peer).callback.isSome then some released
        else some (MultiTargetPeerOperation.readyToReply request released)) := by
  have preparation := current_needs_pop_source_has_the_actual_total_preparation cfg request remaining (some cell) before authority selected actualPosition
  have staged : setTask (prepared request remaining (some cell) before) request.peer
      { (prepared request remaining (some cell) before).tasks request.peer with
        context := { ((prepared request remaining (some cell) before).tasks request.peer).context with releases := [] } } =
      dequeued request remaining before := by
    simp only [prepared,dequeued,setTask,↓reduceIte]
    congr 1
    funext task
    by_cases same : task = request.peer <;> simp only [same,↓reduceIte]
  simp only [MultiTargetPeerOperation.pop,preparation,Bind.bind,Option.bind_some]
  have queue : ((prepared request remaining (some cell) before).tasks request.peer).context.releases = [cell] := by
    simp only [prepared,setTask,↓reduceIte,Option.toList_some]
  rw [queue]
  rw [staged]


theorem actual_needs_pop_dequeue_has_exactly_the_removed_optional_holder_debt
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (removed : Option Nat) (before : State)
    (authority : Authority cfg request before)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,removed)) :
    ∀ query, OwnershipCounters.occurrences query (roots before) =
      OwnershipCounters.occurrences query (roots (dequeued request remaining before)) + OwnershipCounters.occurrences query removed.toList := by
  have sequence := StructuralArrayLifetimeLaws.removeLast_returns_the_actual_front_and_last _ _ _ actualPosition
  intro query
  have taskDelta (task : Fin 2) : OwnershipCounters.occurrences query (before.tasks task).roots =
      OwnershipCounters.occurrences query ((dequeued request remaining before).tasks task).roots +
        (if task = request.peer then OwnershipCounters.occurrences query removed.toList else 0) := by
    by_cases peer : task = request.peer
    · subst task
      simp only [dequeued,setTask,↓reduceIte,MultiTargetFinalization.Task.roots,
        StructuralArrayLifetime.Context.roots,sequence,authority.empty,List.filterMap_append,
        List.filterMap_cons,List.filterMap_nil,id,List.append_nil,CounterRelease.occurrences_append]
      cases removed <;> simp only [Option.toList_none,Option.toList_some,List.nil_append,CounterRelease.occurrences_append,
        OwnershipCounters.occurrences] <;> omega
    · simp only [dequeued,setTask,peer,↓reduceIte,Nat.add_zero]
  have first := taskDelta 0
  have second := taskDelta 1
  have rows : (dequeued request remaining before).rows = before.rows := rfl
  simp only [roots,rows,List.flatMap_cons,List.flatMap_nil,List.append_nil,CounterRelease.occurrences_append]
  have peerCases : request.peer = 0 ∨ request.peer = 1 := by omega
  rcases peerCases with zero | one
  · simp only [zero,show (1 : Fin 2) ≠ 0 by decide,↓reduceIte,Nat.add_zero] at first second
    omega
  · simp only [one,show (0 : Fin 2) ≠ 1 by decide,↓reduceIte,Nat.add_zero] at first second
    omega

end PerlLocal.MultiTargetPeerPopSource
