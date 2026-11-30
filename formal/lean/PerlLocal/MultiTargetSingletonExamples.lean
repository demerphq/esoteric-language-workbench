import PerlLocal.MultiTargetSingleton
import PerlLocal.MultiTargetOverlapExamples

/-! Low-level differential plus public last-owner pop with a live weak head. This input is
inside the plain-child domain and distinguishes text-label entry observation
from generic WeakSlots.observe. It is not a Perl async oracle. -/
namespace PerlLocal.MultiTargetSingletonExamples
open MultiTargetFinalization

@[irreducible] def weakHeadInput : State :=
  { MultiTargetOverlapExamples.ownerSelected with
    cells := ((MultiTargetOverlapExamples.ownerSelected.cells.set 3 (some .undef)).set 5 none).set 4
      (some (.weak (MultiTargetOverlapExamples.config.handles .first)))
    holders := Views.erase MultiTargetOverlapExamples.ownerSelected.holders (MultiTargetOverlapExamples.config.keys.key 5)
    owners := Views.erase MultiTargetOverlapExamples.ownerSelected.owners (targetKeys.key .second)
    rows := fun target => match target with
      | .first => MultiTargetOverlapExamples.ownerSelected.rows .first
      | .second => { live := false,canonical := none } }

@[irreducible] def weakHeadEntry : State :=
  (dropCell MultiTargetOverlapExamples.config .guest 2 weakHeadInput).getD weakHeadInput

@[irreducible] def weakHeadPopped : State :=
  (MultiTargetGuest.pop MultiTargetOverlapExamples.config 0 weakHeadInput).getD weakHeadInput

private theorem raw_detach_entry_is_actual :
    dropCell MultiTargetOverlapExamples.config .guest 2 weakHeadInput = some weakHeadEntry := by
  unfold weakHeadEntry weakHeadInput MultiTargetOverlapExamples.ownerSelected
    MultiTargetOverlapExamples.peerDropsA MultiTargetOverlapExamples.peerLocal
    MultiTargetOverlapExamples.peerSelected MultiTargetOverlapExamples.ownerDropsB
    MultiTargetOverlapExamples.ownerLocal
  rfl

theorem live_weak_head_uses_the_same_text_label_entry_event_in_both_representations :
    WeakSlots.observe (weakAlive MultiTargetOverlapExamples.config weakHeadInput)
      (.weak (MultiTargetOverlapExamples.config.handles .first)) =
      .object (MultiTargetOverlapExamples.config.handles .first) true ∧
    dropCell MultiTargetOverlapExamples.config .guest 2 weakHeadInput = some weakHeadEntry ∧
    weakHeadEntry.events.getLast? = some (.destroy (MultiTargetOverlapExamples.config.handles .first) .undef) ∧
    ((MixedLifetimeFinalization.dropCell (MultiTargetSingleton.config MultiTargetOverlapExamples.config) 2
      (MultiTargetSingleton.runtime MultiTargetOverlapExamples.config 0 weakHeadInput)).map
        (fun after => after.memory.events.getLast?)) =
      some (some (.destroy (MultiTargetOverlapExamples.config.handles .first) .undef)) ∧
    MultiTargetGuest.pop MultiTargetOverlapExamples.config 0 weakHeadInput = some weakHeadPopped ∧
    weakHeadPopped.events.getLast? = some (.destroy (MultiTargetOverlapExamples.config.handles .first) .undef) ∧
    OwnershipCounters.occurrences 2 (roots weakHeadPopped) = 0 ∧
    CellOwners.lookup weakHeadPopped.cells 2 = none := by
  refine ⟨?_,raw_detach_entry_is_actual,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [weakHeadPopped,weakHeadEntry,weakHeadInput,MultiTargetOverlapExamples.ownerSelected,
    MultiTargetOverlapExamples.peerDropsA,MultiTargetOverlapExamples.peerLocal,
    MultiTargetOverlapExamples.peerSelected,MultiTargetOverlapExamples.ownerDropsB,
    MultiTargetOverlapExamples.ownerLocal]
  all_goals rfl

end PerlLocal.MultiTargetSingletonExamples
