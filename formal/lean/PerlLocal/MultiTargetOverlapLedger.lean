import PerlLocal.MultiTargetOverlapExamples
import PerlLocal.MultiTargetInvariant

/-! Checked global ownership certificates for the actual overlap execution,
not a preservation theorem for arbitrary new-runtime command schedules. -/
namespace PerlLocal.MultiTargetOverlapLedger
open MultiTargetFinalization MultiTargetOverlapExamples
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

inductive Checkpoint where
  | initial | ownerLocal | ownerDropsB | peerSelected | peerLocal | peerDropsA | ownerSelected
  | aEntered | aStarted | aObserved | aParked | bEntered | bStarted | bObserved | bCleared | bFinished
  | replied | aResumed | aCleared | aFinished | ownerRestored | peerAgain | peerRestored

def atCheckpoint : Checkpoint → State
  | .initial => initial | .ownerLocal => ownerLocal | .ownerDropsB => ownerDropsB | .peerSelected => peerSelected
  | .peerLocal => peerLocal | .peerDropsA => peerDropsA | .ownerSelected => ownerSelected
  | .aEntered => aEntered | .aStarted => aStarted | .aObserved => aObserved | .aParked => aParked
  | .bEntered => bEntered | .bStarted => bStarted | .bObserved => bObserved | .bCleared => bCleared | .bFinished => bFinished
  | .replied => replied | .aResumed => aResumed | .aCleared => aCleared | .aFinished => aFinished
  | .ownerRestored => ownerRestored | .peerAgain => peerAgain | .peerRestored => peerRestored

/-- Each occupied scalar payload contributes once, independently of aliases.
This is a proof/bootstrap projection, not an operational ownership census. -/
def objectKeys (state : State) : List Target := state.cells.filterMap fun entry => match entry with
  | some (.strong handle) => MultiTargetFinalization.resolve config handle
  | _ => none

theorem every_actual_holder_table_equals_initialization_of_the_actual_global_roots (point : Checkpoint) :
    (atCheckpoint point).holders = OwnershipCounters.fromKeys config.keys (MultiTargetFinalization.roots (atCheckpoint point)) := by
  cases point <;> simp only [atCheckpoint,peerRestored,peerAgain,ownerRestored,aFinished,aCleared,aResumed,replied,
    bFinished,bCleared,bObserved,bStarted,bEntered,aParked,aObserved,aStarted,aEntered,ownerSelected,peerDropsA,
    peerLocal,peerSelected,ownerDropsB,ownerLocal] <;> rfl

theorem all_scalar_holder_multiplicities_are_exact_at_every_actual_checkpoint (point : Checkpoint) (cell : Nat) :
    OwnershipCounters.get config.keys (atCheckpoint point).holders cell =
      OwnershipCounters.occurrences cell (MultiTargetFinalization.roots (atCheckpoint point)) := by
  rw [every_actual_holder_table_equals_initialization_of_the_actual_global_roots]
  exact OwnershipCounters.initialized_table_is_exact config.keys _ cell

theorem every_actual_object_table_counts_only_occupied_strong_payloads (point : Checkpoint) :
    (atCheckpoint point).owners = OwnershipCounters.fromKeys targetKeys (objectKeys (atCheckpoint point)) := by
  cases point <;> simp only [atCheckpoint,peerRestored,peerAgain,ownerRestored,aFinished,aCleared,aResumed,replied,
    bFinished,bCleared,bObserved,bStarted,bEntered,aParked,aObserved,aStarted,aEntered,ownerSelected,peerDropsA,
    peerLocal,peerSelected,ownerDropsB,ownerLocal] <;> rfl

theorem each_target_owner_count_equals_its_actual_occupied_scalar_payload_count (point : Checkpoint) (target : Target) :
    OwnershipCounters.get targetKeys (atCheckpoint point).owners target = CellOwners.cellCount (config.handles target) (atCheckpoint point).cells := by
  cases point <;> cases target <;> simp only [atCheckpoint,peerRestored,peerAgain,ownerRestored,aFinished,aCleared,aResumed,replied,
    bFinished,bCleared,bObserved,bStarted,bEntered,aParked,aObserved,aStarted,aEntered,ownerSelected,peerDropsA,
    peerLocal,peerSelected,ownerDropsB,ownerLocal] <;> rfl

theorem every_actual_scalar_is_occupied_exactly_when_it_has_a_global_holder (point : Checkpoint) :
    CellArenaLaws.Coherent config.keys (atCheckpoint point).cells (atCheckpoint point).holders := by
  intro cell
  rw [all_scalar_holder_multiplicities_are_exact_at_every_actual_checkpoint]
  rcases cell with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | cell)))))))))))
  all_goals cases point <;> simp only [atCheckpoint,peerRestored,peerAgain,ownerRestored,aFinished,aCleared,aResumed,replied,
    bFinished,bCleared,bObserved,bStarted,bEntered,aParked,aObserved,aStarted,aEntered,ownerSelected,peerDropsA,
    peerLocal,peerSelected,ownerDropsB,ownerLocal] <;> rfl


theorem directory_liveness_and_canonical_holdings_follow_actual_owners_and_guards (point : Checkpoint) (target : Target) :
    ((atCheckpoint point).rows target).live = decide
      (0 < CellOwners.cellCount (config.handles target) (atCheckpoint point).cells ∨
        ((atCheckpoint point).rows target).active.isSome = true) ∧
      ((atCheckpoint point).rows target).canonical.isSome = ((atCheckpoint point).rows target).live := by
  cases point <;> cases target <;> simp only [atCheckpoint,peerRestored,peerAgain,ownerRestored,aFinished,aCleared,aResumed,replied,
    bFinished,bCleared,bObserved,bStarted,bEntered,aParked,aObserved,aStarted,aEntered,ownerSelected,peerDropsA,
    peerLocal,peerSelected,ownerDropsB,ownerLocal] <;> exact ⟨rfl,rfl⟩

theorem the_whole_actual_execution_has_exact_global_ownership (point : Checkpoint) :
    MultiTargetInvariant.Ownership config (atCheckpoint point) :=
  ⟨all_scalar_holder_multiplicities_are_exact_at_every_actual_checkpoint point,
    every_actual_scalar_is_occupied_exactly_when_it_has_a_global_holder point,
    each_target_owner_count_equals_its_actual_occupied_scalar_payload_count point,
    fun target => (directory_liveness_and_canonical_holdings_follow_actual_owners_and_guards point target).1,
    fun target => (directory_liveness_and_canonical_holdings_follow_actual_owners_and_guards point target).2⟩

theorem every_actual_control_and_payload_domain_check_passes (point : Checkpoint) :
    MultiTargetInvariant.guardsAndCapsules config (atCheckpoint point) = true ∧
      MultiTargetInvariant.domain config (atCheckpoint point) = true ∧
      MultiTargetInvariant.peerContinuations config (atCheckpoint point) = true ∧
      MultiTargetInvariant.publication (atCheckpoint point) = true ∧
      MultiTargetInvariant.scheduler (atCheckpoint point) = true := by
  cases point <;> simp only [atCheckpoint,peerRestored,peerAgain,ownerRestored,aFinished,aCleared,aResumed,replied,
    bFinished,bCleared,bObserved,bStarted,bEntered,aParked,aObserved,aStarted,aEntered,ownerSelected,peerDropsA,
    peerLocal,peerSelected,ownerDropsB,ownerLocal] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_ticket_history_is_unique_and_below_the_current_shared_frontier (point : Checkpoint) :
    decide ((atCheckpoint point).dispatched.Pairwise (fun first second => first ≠ second)) = true ∧
      ((atCheckpoint point).dispatched.all fun ticket => decide (ticket < (atCheckpoint point).nextTicket)) = true := by
  cases point <;> simp only [atCheckpoint,peerRestored,peerAgain,ownerRestored,aFinished,aCleared,aResumed,replied,
    bFinished,bCleared,bObserved,bStarted,bEntered,aParked,aObserved,aStarted,aEntered,ownerSelected,peerDropsA,
    peerLocal,peerSelected,ownerDropsB,ownerLocal] <;> exact ⟨rfl,rfl⟩

theorem every_actual_overlap_checkpoint_has_the_full_bounded_global_invariant (point : Checkpoint) :
    MultiTargetInvariant.Valid config (atCheckpoint point) := by
  have checked := every_actual_control_and_payload_domain_check_passes point
  have history := actual_ticket_history_is_unique_and_below_the_current_shared_frontier point
  exact ⟨the_whole_actual_execution_has_exact_global_ownership point,checked.1,checked.2.1,checked.2.2.1,checked.2.2.2.2,checked.2.2.2.1,
    of_decide_eq_true history.1,fun ticket member => of_decide_eq_true (List.all_eq_true.mp history.2 ticket member)⟩

end PerlLocal.MultiTargetOverlapLedger
