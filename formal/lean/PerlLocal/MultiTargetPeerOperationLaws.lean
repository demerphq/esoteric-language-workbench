import PerlLocal.MultiTargetPeerOperation
import PerlLocal.StructuralArrayLifetimeLaws

namespace PerlLocal.MultiTargetPeerOperationLaws
open MultiTargetFinalization MultiTargetPeerOperation

theorem moving_the_actual_last_position_into_the_queue_preserves_holder_multiplicity
    (context : StructuralArrayLifetime.Context) (remaining : List (Option Nat)) (removed : Option Nat)
    (empty : context.releases = [])
    (actual : StructuralArrayLifetime.removeLast context.cells = some (remaining,removed)) :
    ∀ cell, OwnershipCounters.occurrences cell
      ({ context with cells := remaining,releases := removed.toList } : StructuralArrayLifetime.Context).roots =
      OwnershipCounters.occurrences cell context.roots := by
  have sequence := StructuralArrayLifetimeLaws.removeLast_returns_the_actual_front_and_last _ _ _ actual
  intro cell
  cases removed <;> simp only [StructuralArrayLifetime.Context.roots,sequence,empty,List.filterMap_append,
    List.filterMap_cons,List.filterMap_nil,id,Option.toList_none,Option.toList_some,List.append_nil,
    CounterRelease.occurrences_append,OwnershipCounters.occurrences] <;> omega

theorem a_task_update_with_equal_root_multiplicity_preserves_the_global_inventory
    (before : State) (who : Fin 2) (task : MultiTargetFinalization.Task)
    (same : ∀ cell, OwnershipCounters.occurrences cell task.roots =
      OwnershipCounters.occurrences cell (before.tasks who).roots) :
    ∀ cell, OwnershipCounters.occurrences cell (MultiTargetFinalization.roots (setTask before who task)) =
      OwnershipCounters.occurrences cell (MultiTargetFinalization.roots before) := by
  have alternatives : who = 0 ∨ who = 1 := by
    rcases who with ⟨value,bounded⟩
    rcases value with _ | (_ | remaining)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have impossible : False := by omega
      exact False.elim impossible
  rcases alternatives with rfl | rfl
  all_goals
    intro cell
    simp only [MultiTargetFinalization.roots,setTask,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      CounterRelease.occurrences_append,show (0 : Fin 2) ≠ 1 by decide,show (1 : Fin 2) ≠ 0 by decide,↓reduceIte,same]


structure PreparedPop (cfg : Config) (request : Request) (before after : State) : Prop where
  actualWaiting : matchingWaitingRequest cfg request before = true
  selected : before.selected = request.peer
  differentTasks : request.peer ≠ request.owner
  actualPeerWork : ∃ work, (before.tasks request.peer).peerWork = some work ∧ work.request = request ∧ work.stage = .needsPop
  idleBefore : (before.tasks request.peer).callback = none
  idleAfter : (after.tasks request.peer).callback = none
  selectedAfter : after.selected = request.peer
  advancedWork : (after.tasks request.peer).peerWork = some { request,stage := .awaitingChild }
  ownerUnchanged : after.tasks request.owner = before.tasks request.owner
  removedPosition : ∃ remaining removed,
    StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,removed) ∧
      (after.tasks request.peer).context.cells = remaining ∧ (after.tasks request.peer).context.releases = removed.toList
  cells : after.cells = before.cells
  holders : after.holders = before.holders
  owners : after.owners = before.owners
  rows : after.rows = before.rows
  inventory : ∀ cell, OwnershipCounters.occurrences cell (MultiTargetFinalization.roots after) =
    OwnershipCounters.occurrences cell (MultiTargetFinalization.roots before)

theorem successful_preparation_moves_the_actual_holder_and_matches_stored_work
    (cfg : Config) (request : Request) (before after : State)
    (completed : prepare cfg request before = some after) : PreparedPop cfg request before after := by
  unfold prepare at completed
  split at completed
  · cases completed
  · rename_i idle
    have idleBefore : (before.tasks request.peer).callback = none := by
      cases saved : (before.tasks request.peer).callback with
      | none => rfl
      | some cap => exact False.elim (idle (by rw [saved]; rfl))
    split at completed
    · rename_i accepted
      have checks := (Bool.and_eq_true _ _).mp accepted
      have tasks := of_decide_eq_true checks.2
      simp only [Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨work,stored,completed⟩ := completed
      split at completed
      · rename_i actualWork
        split at completed
        · rename_i available
          have empty := List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp available).1
          simp only [Option.bind_eq_some_iff] at completed
          obtain ⟨⟨remaining,removed⟩,removedActual,completed⟩ := completed
          cases completed
          have moved := moving_the_actual_last_position_into_the_queue_preserves_holder_multiplicity
            (before.tasks request.peer).context remaining removed empty removedActual
          refine ⟨checks.1,tasks.1,tasks.2,⟨work,stored,actualWork.1,actualWork.2⟩,idleBefore,?_,tasks.1,?_,?_,?_,rfl,rfl,rfl,rfl,?_⟩
          · simpa only [setTask,↓reduceIte] using idleBefore
          · simp only [setTask,↓reduceIte,actualWork.1]
          · simp only [setTask,Ne.symm tasks.2,↓reduceIte]
          · exact ⟨remaining,removed,removedActual,by simp only [setTask,↓reduceIte],by simp only [setTask,↓reduceIte]⟩
          · apply a_task_update_with_equal_root_multiplicity_preserves_the_global_inventory
            intro cell
            simp only [MultiTargetFinalization.Task.roots,OwnershipCounters.occurrences,CounterRelease.occurrences_append,moved]
        · cases completed
      · cases completed
    · cases completed


theorem an_installed_child_returns_to_the_matched_original_peer_request
    (cfg : Config) (request : Request) (before after : State) (cap : Capsule)
    (completed : MultiTargetPeerOperation.pop cfg request before = some after)
    (installed : (after.tasks request.peer).callback = some cap) :
    matchingWaitingRequest cfg request before = true ∧ cap.returnTo = .peer request := by
  unfold MultiTargetPeerOperation.pop at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨prepared,preparation,completed⟩ := completed
  have source := successful_preparation_moves_the_actual_holder_and_matches_stored_work cfg request before prepared preparation
  refine ⟨source.actualWaiting,?_⟩
  cases queue : (prepared.tasks request.peer).context.releases with
  | nil =>
      simp only [queue] at completed
      cases completed
      simp only [readyToReply,setTask,↓reduceIte,source.idleAfter] at installed
      cases installed
  | cons cell rest =>
      cases rest with
      | cons next remaining => simp only [queue] at completed; cases completed
      | nil =>
          simp only [queue,Option.bind_eq_some_iff] at completed
          obtain ⟨released,dropped,completed⟩ := completed
          have returnSite := MultiTargetFinalizationLaws.drop_retains_the_existing_capsule_or_installs_the_supplied_return_site
            cfg (.peer request) cell _ released dropped
          have selected : (setTask prepared request.peer { prepared.tasks request.peer with
              context := { (prepared.tasks request.peer).context with releases := [] } }).selected = request.peer := source.selectedAfter
          rw [selected] at returnSite
          have idle : ((setTask prepared request.peer { prepared.tasks request.peer with
              context := { (prepared.tasks request.peer).context with releases := [] } }).tasks request.peer).callback = none := by
            simpa only [setTask,↓reduceIte] using source.idleAfter
          rw [idle] at returnSite
          split at completed
          · cases completed
            rcases returnSite with old | ⟨freshCap,stored,site⟩
            · rw [old] at installed; cases installed
            · have same : freshCap = cap := Option.some.inj (stored.symm.trans installed)
              subst freshCap
              exact site
          · rename_i absent
            cases completed
            have actual : (released.tasks request.peer).callback = some cap := by
              simpa only [readyToReply,setTask,↓reduceIte] using installed
            exact False.elim (absent (by rw [actual]; rfl))

end PerlLocal.MultiTargetPeerOperationLaws
