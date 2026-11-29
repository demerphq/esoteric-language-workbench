import PerlLocal.MixedLifetimeWrites
import PerlLocal.MixedLifetimeExamples

namespace PerlLocal.MixedLifetimeWeakExamples
open MixedLifetime
open MixedLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

/-- The live hash entry is weak; the lexical source cell has two holders but
contains only one strong reference. Canonical array metadata owns no ARRAY. -/
def initial : State 1 := bootstrap config [some (.weak config.target), some (.strong config.target),
  some (.text "a"), some (.text "b"), some (.text "old")]
  [2,3,4] (fun _ => { binding := 0, captured := [1,1] }) 0

def observed := observeParent initial
def entered := observed.bind (enterArray config (.fromStart 2) "temp")
def onlyFrame := entered.bind (writeCaptured config 0 .undef)
def finished := onlyFrame.bind (leave config)
def enteredState : State 1 := entered.getD initial
def frameState : State 1 := onlyFrame.getD initial
def finalState : State 1 := finished.getD initial

theorem weak_parent_initialization_is_valid : Valid config initial := by
  have counts := MixedLifetimeLaws.canonical_inventory_certificate config initial (by rfl)
  refine ⟨counts, ?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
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

theorem entry_through_live_weak_parent_has_valid_ownership : Valid config enteredState := by
  have counts := MixedLifetimeLaws.canonical_inventory_certificate config enteredState (by rfl)
  refine ⟨counts, ?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro cell
    rw [counts]
    rcases cell with _ | (_ | (_ | (_ | (_ | (_ | cell))))) <;> rfl
  · intro who
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; rfl
  · intro who
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; rfl
  · intro who frame member
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who
    change frame ∈ [.array config.target (.fromStart 2) 4] at member
    have same := List.mem_singleton.mp member
    subst frame; rfl

theorem clearing_shared_source_leaves_only_the_array_frame :
    owners config frameState = 1 ∧
    OwnershipCounters.get TargetLifetime.encoding frameState.objects () = 1 ∧
    CellOwners.lookup frameState.cells 1 = some .undef ∧
    OwnershipCounters.get config.keys frameState.holders 1 = 2 ∧
    readParentArray config frameState 0 2 = some "temp" ∧
    readWeak config frameState 0 2 = some "temp" ∧ frameState.events = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem frame_only_state_is_valid_by_generic_parent_write : Valid config frameState :=
  MixedLifetimeWrites.captured_write_preserves_full_ownership config enteredState frameState 0 .undef
    entry_through_live_weak_parent_has_valid_ownership (by rfl)

theorem weak_parent_and_observer_expire_after_restored_final_release :
    finished = some finalState ∧ finalState.events = [.destroy config.target (.text "old")] ∧
    observerAlive finalState = false ∧ readParentArray config finalState 0 2 = none ∧
    WeakSlots.observe finalState.registry ((readParent finalState 0).getD .undef) = .undef ∧
    finalState.cells = [some (.weak config.target),some .undef,none,none,none,none] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem expired_weak_parent_cannot_reenter_this_tracked_array :
    enterArray config (.fromStart 2) "bad" finalState = none := by rfl

def oldGeneration : WeakSlots.Handle := { index := config.target.index, generation := 0 }
def differentGeneration : State 1 := { initial with
  cells := initial.cells.set 0 (some (.weak oldGeneration))
  registry := fun handle => if handle = oldGeneration then true else initial.registry handle }

theorem live_other_generation_cannot_supply_the_tracked_array :
    differentGeneration.registry oldGeneration = true ∧
    enterArray config (.fromStart 2) "bad" differentGeneration = none ∧
    readParentArray config differentGeneration 0 2 = none := by
  exact ⟨rfl,rfl,rfl⟩

def observations150 : String :=
  MixedLifetimeExamples.events initial frameState ++ "in=" ++
  (readParentArray config frameState 0 2).getD "undef" ++ "/" ++
  (readWeak config frameState 0 2).getD "undef" ++ " " ++
  MixedLifetimeExamples.events frameState finalState ++ "after=" ++
  (match WeakSlots.observe finalState.registry ((readParent finalState 0).getD .undef) with
    | .undef => "gone" | _ => "live") ++ "/" ++
  (if observerAlive finalState then "live" else "gone") ++ "\n"

theorem weak_parent_frame_execution_matches_probe150 :
    observations150 = "in=temp/temp D(old) after=gone/gone\n" := by rfl

end PerlLocal.MixedLifetimeWeakExamples
