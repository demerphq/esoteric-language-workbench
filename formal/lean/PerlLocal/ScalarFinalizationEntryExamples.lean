import PerlLocal.ScalarFinalizationEntry
import PerlLocal.MixedLifetimeWrites
import PerlLocal.MixedLifetimeExamples

namespace PerlLocal.ScalarFinalizationEntryExamples
open MixedLifetime ScalarFinalizationEntry
open MixedLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def initial : State 1 := bootstrap config [some (.text "original"),some (.strong config.target),
  some (.text "a"),some (.text "b"),some (.text "child")]
  [2,3,4] (fun _ => { binding := 0,captured := [1] }) 0
def entered : State 1 := (enterHash config (.strong config.target) initial).getD initial
def beforePop : State 1 := (MixedLifetime.writeCaptured config 0 .undef entered).getD initial
def parentEntry : ScalarFinalizationEntry.Phase 1 := opened beforePop 0 []
def blessed (cell : Nat) : Bool := cell == 5

theorem initial_scalar_and_array_ownership_is_valid : Valid config initial := by
  have counts := MixedLifetimeLaws.canonical_inventory_certificate config initial (by rfl)
  refine ⟨counts,?_,rfl,rfl,rfl,?_,?_,?_,rfl,rfl,rfl⟩
  · intro cell
    rw [counts]
    rcases cell with _ | (_ | (_ | (_ | (_ | cell)))) <;> rfl
  · intro who
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; rfl
  · intro who
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; rfl
  · intro who frame member
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; cases member

theorem actual_source_clear_leaves_only_the_local_scalar_payload_owner : Valid config beforePop := by
  have entry := MixedLifetimePreservation.hash_entry_preserves_full_ownership config initial entered
    (.strong config.target) initial_scalar_and_array_ownership_is_valid (by rfl)
  exact MixedLifetimeWrites.captured_write_preserves_full_ownership config entered beforePop 0 .undef entry (by rfl)

theorem actual_local_pop_enters_parent_with_restored_binding_and_live_child :
    popHash config blessed beforePop = some parentEntry ∧
    readParent parentEntry.memory 0 = some (.text "original") ∧
    parentEntry.lease = some 5 ∧
    CellOwners.lookup parentEntry.memory.cells 5 = some (.strong config.target) ∧
    OwnershipCounters.get config.keys parentEntry.memory.holders 5 = 1 ∧
    MixedLifetime.owners config parentEntry.memory = 1 ∧
    parentEntry.memory.registry config.target = true ∧ parentEntry.memory.events = [] := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact actual_hash_pop_publishes_the_restored_binding_before_scalar_entry config blessed beforePop 0 []
    (by rfl) (by rfl) (by rfl) (.strong config.target) (by rfl)

theorem parent_target_lease_is_an_actual_counted_holder_without_copying_its_child :
    ScalarFinalizationEntry.Ownership config parentEntry :=
  moving_the_last_binding_holder_into_the_target_lease_preserves_ownership config beforePop 0 []
    actual_source_clear_leaves_only_the_local_scalar_payload_owner (by rfl)

end PerlLocal.ScalarFinalizationEntryExamples
