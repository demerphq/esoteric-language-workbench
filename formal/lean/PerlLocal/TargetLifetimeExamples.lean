import PerlLocal.TargetLifetime

/-! Executable lifecycle projection of probe 139. The last old parent edge is
an explicit component input; the old hash's own destruction is not modeled.
Replacement text is separately retained, rather than reached through MixedOwners.
No result here claims the full source path has been joined to teardown. -/
namespace PerlLocal.TargetLifetimeExamples
open TargetLifetime
open WeakSlots (Handle Event)

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def target : Handle := { index := 7, generation := 1 }

def initial : State := {
  target
  parent := true
  shape := some [0, 1, 2]
  cells := fun query => match query with
    | 0 => some "a"
    | 1 => some "b"
    | 2 => some "old"
    | _ => none
  next := 3
  counter := OwnershipCounters.fromKeys encoding [()]
  registry := fun query => decide (query = target)
  observer := .weak target }

def localized : Option State := enter (.fromStart 2) "temp" initial

def unparented : Option State := localized.bind (rebindParent 2)

def restored : Option State := unparented.bind (leave 2)

/-- Rendering is independent of the Perl output: derive text through the
current shape/cells and weak status through the stored observer and registry. -/
def renderEvent : Event → String
  | .output text => text
  | .destroy _ (.text text) => "D(" ++ text ++ ") "
  | .destroy _ _ => "D(undef) "

def replacement : List String := ["x", "y", "new"]

def observations : String := match unparented, restored with
  | some inside, some after =>
      "inside=" ++ (readWeakAt inside 2).getD "undef" ++ " " ++
      String.join (after.events.map renderEvent) ++
      "after=" ++ (match weakRead after with | .undef => "gone" | _ => "live") ++
      "/" ++ (ArrayLocal.getAt replacement 2).getD "undef" ++ "\n"
  | _, _ => "out-of-model\n"

theorem initial_target_counter_is_exact : Counted initial := by rfl

theorem local_frame_retains_target_after_last_parent_disappears :
    (unparented.map fun state =>
      (state.parent, OwnershipCounters.get encoding state.counter (),
        state.frames.length, readAt state 2, weakRead state, state.events)) =
    some (false, 1, 1, some "temp", .object target true, []) := by rfl

theorem final_frame_release_restores_then_destroys_and_expires_weak :
    (restored.map fun state =>
      (state.parent, OwnershipCounters.get encoding state.counter (), state.frames.length,
        state.shape, weakRead state, state.events)) =
    some (false, 0, 0, none, .undef, [.destroy target (.text "old")]) := by rfl

theorem final_frame_release_reclaims_original_and_temporary_cells :
    (restored.map fun state => [state.cells 0, state.cells 1, state.cells 2, state.cells 3]) =
    some [none, none, none, none] := by rfl

theorem surviving_parent_keeps_restored_array_live :
    ((localized.bind (leave 2)).map fun state =>
      (OwnershipCounters.get encoding state.counter (), state.shape,
        readAt state 2, state.cells 3, weakRead state, state.events)) =
    some (1, some [0, 1, 2], some "old", none, .object target true, []) := by rfl

def nested : Option State := do
  let outer ← enter (.fromStart 2) "temp" initial
  let inner ← enter (.fromStart 2) "inner" outer
  rebindParent 2 inner

theorem inner_exit_keeps_outer_frame_target_alive :
    ((nested.bind (leave 2)).map fun state =>
      (OwnershipCounters.get encoding state.counter (), state.frames.length,
        readAt state 2, weakRead state, state.events)) =
    some (1, 1, some "temp", .object target true, []) := by rfl

theorem outer_exit_performs_the_single_final_destruction :
    ((nested.bind (leave 2) |>.bind (leave 2)).map fun state =>
      (OwnershipCounters.get encoding state.counter (), weakRead state, state.events)) =
    some (0, .undef, [.destroy target (.text "old")]) := by rfl

theorem final_parent_release_without_any_frame_also_tears_down :
    ((rebindParent 2 initial).map fun state =>
      (state.shape, state.cells 0, state.cells 1, state.cells 2, weakRead state, state.events)) =
    some (none, none, none, none, .undef, [.destroy target (.text "old")]) := by rfl

theorem unsupported_selector_does_not_consume_a_target_hold :
    ((unparented.map fun state => { state with
      frames := [{ selector := .fromStart 9, previous := 2 }] }).bind (leave 2)).isNone = true ∧
    (unparented.map fun state => (state.frames.length, OwnershipCounters.get encoding state.counter ())) =
      some (1, 1) := by exact ⟨rfl, rfl⟩

theorem aliased_outgoing_cell_is_rejected_before_reclamation :
    ((unparented.map fun state => { state with shape := some [3, 1, 3] }).bind (leave 2)).isNone = true := by rfl

theorem occupied_fresh_cell_is_rejected_before_entry :
    (enter (.fromStart 2) "overwrite" { initial with next := 1 }).isNone = true := by rfl

theorem expired_observer_cannot_read_an_otherwise_present_array :
    readWeakAt { initial with registry := fun _ => false } 2 = none ∧
    readAt { initial with registry := fun _ => false } 2 = some "old" := by exact ⟨rfl, rfl⟩

theorem wrong_generation_observer_cannot_read_the_admitted_target :
    readWeakAt { initial with
      observer := .weak { target with generation := 2 }
      registry := fun _ => true } 2 = none := by rfl

theorem lifecycle_projection_matches_probe_139 :
    observations = "inside=temp D(old) after=gone/new\n" := by rfl

end PerlLocal.TargetLifetimeExamples
