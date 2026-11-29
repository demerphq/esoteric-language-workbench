import PerlLocal.MixedLifetimeLaws
import PerlLocal.MixedLifetimeRelease
import PerlLocal.CounterReleaseExamples

namespace PerlLocal.MixedLifetimeExamples
open MixedLifetime
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def config : Config := {
  keys := CounterReleaseExamples.holderEncoding
  target := { index := 31, generation := 1 }
  observedIndex := 2 }

def initial : State 1 := bootstrap config [some (.strong config.target),
  some (.text "a"), some (.text "b"), some (.text "old")]
  [1,2,3] (fun _ => { binding := 0 }) 0

def captured := (observeParent initial).bind (captureParent config)
def outer := captured.bind (enterArray config (.fromStart 2) "outer")
def inner := outer.bind (enterHash config (.text "inner"))
def mutated := inner.bind (writeCaptured config 0 (.text "changed"))
def restoredHash := mutated.bind (leave config)
def restoredArray := restoredHash.bind (leave config)

def beforePops : State 1 := mutated.getD initial
def afterHash : State 1 := restoredHash.getD initial
def afterArray : State 1 := restoredArray.getD initial

theorem both_actual_pops_complete : mutated = some beforePops ∧
    leave config beforePops = some afterHash ∧ leave config afterHash = some afterArray := by
  exact ⟨rfl, rfl, rfl⟩

theorem saved_parent_cell_mutation_releases_only_its_actual_strong_value :
    readParent beforePops 0 = some (.text "inner") ∧
    readCapture beforePops 0 0 = some (.text "changed") ∧
    readWeak config beforePops 0 2 = some "outer" ∧
    owners config beforePops = 1 ∧
    OwnershipCounters.get TargetLifetime.encoding beforePops.objects () = 1 ∧
    beforePops.events = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem inner_pop_restores_changed_cell_and_leaves_array_frame_alive :
    (afterHash.tasks 0).binding = 0 ∧ readParent afterHash 0 = some (.text "changed") ∧
    (afterHash.tasks 0).pending = [.array config.target (.fromStart 2) 3] ∧
    readWeak config afterHash 0 2 = some "outer" ∧
    owners config afterHash = 1 ∧ afterHash.events = [] ∧
    CellOwners.lookup afterHash.cells 5 = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem outer_pop_uses_captured_array_and_restores_before_final_destruction :
    readParent afterArray 0 = some (.text "changed") ∧
    (afterArray.tasks 0).pending = [] ∧ (afterArray.tasks 0).view = none ∧
    afterArray.registry config.target = false ∧
    afterArray.events = [.destroy config.target (.text "old")] ∧
    afterArray.cells = [some (.text "changed"),none,none,none,none,none] ∧
    afterArray.canonical = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem initial_ownership_is_valid : Valid config initial := by
  have counts := MixedLifetimeLaws.canonical_inventory_certificate config initial (by rfl)
  refine ⟨counts, ?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro cell
    rw [counts]
    rcases cell with _ | (_ | (_ | (_ | cell))) <;> rfl
  · intro who
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; rfl
  · intro who
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; rfl
  · intro who frame member
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who
    cases member

theorem ownership_before_mixed_cleanup_is_valid : Valid config beforePops := by
  have counts := MixedLifetimeLaws.canonical_inventory_certificate config beforePops (by rfl)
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
    change frame ∈ [.hash 0, .array config.target (.fromStart 2) 3] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    cases member with
    | inl same => subst frame; trivial
    | inr same => subst frame; rfl

theorem ownership_after_first_actual_pop_is_valid : Valid config afterHash := by
  have counts := MixedLifetimeLaws.canonical_inventory_certificate config afterHash (by rfl)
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
    change frame ∈ [.array config.target (.fromStart 2) 3] at member
    have same := List.mem_singleton.mp member
    subst frame; rfl

theorem ownership_after_second_actual_pop_is_valid : Valid config afterArray := by
  have counts := MixedLifetimeLaws.canonical_inventory_certificate config afterArray (by rfl)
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
    cases member

def preparedFinalExit := prepareArrayExit config (.fromStart 2) 3 [] afterHash
def beforeDestroy : State 1 := ((preparedFinalExit.map fun triple => triple.1).getD initial)
def observedFinalRelease := releaseValue config (.strong config.target) beforeDestroy

theorem final_release_argument_retains_the_actual_restored_selection :
    preparedFinalExit = some (beforeDestroy, [1,2,3], true) ∧
    (beforeDestroy.tasks 0).view = some [1,2,3] ∧
    readArray beforeDestroy 0 2 = some "old" ∧
    OwnershipCounters.get TargetLifetime.encoding beforeDestroy.objects () = owners config beforeDestroy + 1 ∧
    owners config beforeDestroy = 0 ∧ beforeDestroy.events = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem final_observation_precedes_private_child_detachment :
    (observedFinalRelease.map fun state => ((state.tasks 0).view, state.canonical,
      CellOwners.lookup state.cells 3, state.events)) =
    some (some [1,2,3], none, some (.text "old"), [.destroy config.target (.text "old")]) := by rfl

theorem actual_saved_and_current_roots_are_counted_before_final_release :
    ∀ cell, OwnershipCounters.get config.keys beforeDestroy.holders cell = holders beforeDestroy cell :=
  MixedLifetimeLaws.canonical_inventory_certificate config beforeDestroy (by rfl)

def describe : Option WeakSlots.Value → String
  | some (.text text) => text
  | some .undef => "undef"
  | some _ => "reference"
  | none => "absent"

def render : WeakSlots.Event → String
  | .output text => text
  | .destroy _ (.text text) => "D(" ++ text ++ ") "
  | .destroy _ _ => "D(undef) "

def events (before after : State 1) : String :=
  String.join ((after.events.drop before.events.length).map render)

def observations149 : String :=
  events initial beforePops ++ "in=" ++ describe (readParent beforePops 0) ++ "/" ++
  describe (readCapture beforePops 0 0) ++ "/" ++ (readWeak config beforePops 0 2).getD "undef" ++ " " ++
  events beforePops afterHash ++ "middle=" ++ describe (readParent afterHash 0) ++ "/" ++
  (readWeak config afterHash 0 2).getD "undef" ++ " " ++ events afterHash afterArray ++
  "after=" ++ describe (readParent afterArray 0) ++ "/" ++
  (if observerAlive afterArray then "live" else "gone") ++ "\n"

theorem sequential_two_pop_execution_matches_probe149 :
    observations149 = "in=inner/changed/outer middle=changed/outer D(old) after=changed/gone\n" := by rfl


/-- This shape used to satisfy the numerical cache conditions but exposes an
ARRAY child to the parent-only strong writer. Exclude it explicitly. -/
def childCaptureCandidate : State 1 := bootstrap config
  [some (.strong config.target), some (.text "child")] [1]
  (fun _ => { binding := 0, captured := [1] }) 0

theorem parent_only_domain_rejects_writable_child_capture : ¬ Valid config childCaptureCandidate := by
  intro valid
  have forbidden := valid.separated
  change false = true at forbidden
  cases forbidden


theorem actual_final_release_prefix_has_coherent_cells :
    CellArenaLaws.Coherent config.keys beforeDestroy.cells beforeDestroy.holders := by
  intro cell
  rw [actual_saved_and_current_roots_are_counted_before_final_release]
  rcases cell with _ | (_ | (_ | (_ | (_ | (_ | cell))))) <;> rfl

theorem both_native_release_phases_restore_the_ownership_boundary :
    MixedLifetimeRelease.Boundary config afterArray := by
  let observed := observedFinalRelease.getD initial
  have executed : releaseValue config (.strong config.target) beforeDestroy = some observed := by rfl
  have first := MixedLifetimeRelease.pending_target_release_restores_ownership_boundary config
    beforeDestroy observed actual_final_release_prefix_has_coherent_cells
    actual_saved_and_current_roots_are_counted_before_final_release
    (by rfl) (by rfl) (by rfl) executed
  have detached : releasePlainMany config [1,2,3]
      (setTask observed { observed.tasks observed.selected with view := none }) = some afterArray := by rfl
  exact (MixedLifetimeRelease.selected_inventory_retirement_restores_boundary config
    observed afterArray [1,2,3] first.1 (by rfl) detached).1


end PerlLocal.MixedLifetimeExamples
