import PerlLocal.ViewLifetime
import PerlLocal.CounterReleaseExamples

/-! Sequential Perl comparison plus proposed async constructions. A and B hold
independent strong values and initially share the same scalar-cell identities.
Structural rebind is a view operation, distinct from ordinary shared write. -/
namespace PerlLocal.ViewLifetimeExamples
open ViewLifetime
set_option maxRecDepth 32768

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def config : Config := {
  keys := CounterReleaseExamples.holderEncoding
  target := { index := 20, generation := 1 }
  observedIndex := 2 }

def a : Fin 2 := 0
def b : Fin 2 := 1

def cells : CellOwners.Cells := [some (.text "a"), some (.text "b"), some (.text "old")]

def initial {size : Nat} (selected : Fin size) : State size :=
  bootstrap config cells (fun _ => { shape := some [0,1,2], values := [.strong config.target] }) selected

theorem constant_task_sum (size value : Nat) :
    ((List.finRange size).map fun _ => value).sum = size * value := by
  induction size with
  | zero => simp only [List.finRange_zero, List.map_nil, List.sum_nil, Nat.zero_mul]
  | succ size ih =>
      rw [List.finRange_succ]
      simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def]
      rw [ih, Nat.succ_mul]
      omega

theorem initial_views_and_shared_arena_are_valid {size : Nat} (selected : Fin size) : Valid config (initial selected) := by
  -- The finite root count is size; derive arena coverage from the actual task
  -- inventory instead of reducing radix keys at an unbounded cell identifier.
  have counters := initialization_counts_admitted_views_once config cells
    (fun _ : Fin size => ({ shape := some [0,1,2], values := [.strong config.target] } : ViewLifetime.Task)) selected
  have nonempty : 0 < size := Nat.zero_lt_of_lt selected.isLt
  have counted : ∀ cell, TextArena.count config.keys (initial selected).arena cell = holderCount (initial selected) cell := counters.1
  have repetitions : ∀ cell, holderCount (initial selected) cell =
      size * OwnershipCounters.occurrences cell [0,1,2] := by
    intro cell
    change ((List.finRange size).map fun _ => OwnershipCounters.occurrences cell [0,1,2]).sum = _
    exact constant_task_sum size _
  have global : objectOwners (initial selected) = size := by
    change ((List.finRange size).map fun _ => 1).sum = size
    rw [constant_task_sum, Nat.mul_one]
  refine ⟨⟨⟨?_, ?_⟩, counters.1⟩, ⟨counters.2, ?_, ?_, ?_⟩⟩
  · intro cell
    rw [counted, repetitions]
    cases cell with
    | zero =>
        change (∃ value, some (WeakSlots.Value.text "a") = some value) ↔ 0 < size * 1
        simpa only [Nat.mul_one] using (show (∃ value, some (WeakSlots.Value.text "a") = some value) ↔ 0 < size from
          ⟨fun _ => nonempty, fun _ => ⟨.text "a", rfl⟩⟩)
    | succ cell => cases cell with
      | zero =>
          change (∃ value, some (WeakSlots.Value.text "b") = some value) ↔ 0 < size * 1
          rw [Nat.mul_one]
          exact ⟨fun _ => nonempty, fun _ => ⟨.text "b", rfl⟩⟩
      | succ cell => cases cell with
        | zero =>
            change (∃ value, some (WeakSlots.Value.text "old") = some value) ↔ 0 < size * 1
            rw [Nat.mul_one]
            exact ⟨fun _ => nonempty, fun _ => ⟨.text "old", rfl⟩⟩
        | succ cell =>
            change (∃ value : WeakSlots.Value, none = some value) ↔ 0 < size * 0
            rw [Nat.mul_zero]
            constructor
            · rintro ⟨_, impossible⟩; cases impossible
            · intro impossible; exact False.elim (Nat.not_lt_zero _ impossible)
  · intro cell value loaded
    change CellOwners.lookup cells cell = some value at loaded
    cases cell with
    | zero => cases loaded; exact ⟨"a", rfl⟩
    | succ cell => cases cell with
      | zero => cases loaded; exact ⟨"b", rfl⟩
      | succ cell => cases cell with
        | zero => cases loaded; exact ⟨"old", rfl⟩
        | succ cell => cases loaded
  · intro task; rfl
  · intro task value member
    exact List.mem_singleton.mp member
  · change (if config.target = config.target then decide (0 < objectOwners (initial selected)) else false) = _
    simp only [↓reduceIte]

def perform {size : Nat} (who : Fin size) (action : Action size) (state : State size) : Option (State size) :=
  ViewLifetime.step config action (select who state)

def localPrefix : Option (State 2) := do
  let state ← perform a (.enter (.fromStart 2) "Atemp") (initial a)
  let state ← perform b (.write (.fromStart 2) "peer") state
  perform b (.enter (.fromStart 2) "Btemp") state

def aRetired : Option (State 2) := do
  let state ← localPrefix
  let state ← perform a .dropValue state
  perform a .leave state

def localFinished : Option (State 2) := do
  let state ← aRetired
  let state ← perform b .leave state
  perform b .dropValue state

def localSchedule : List (Action 2) := [
  .enter (.fromStart 2) "Atemp", .select b, .write (.fromStart 2) "peer", .enter (.fromStart 2) "Btemp",
  .select a, .dropValue, .leave, .select b, .leave, .dropValue]

theorem actual_local_schedule_keeps_shared_ownership (after : State 2)
    (completed : ViewLifetime.run config localSchedule (initial a) = some after) : Valid config after :=
  finite_schedules_preserve_views_cells_and_liveness config localSchedule (initial a) after (initial_views_and_shared_arena_are_valid a) completed

theorem local_execution_uses_the_checked_schedule :
    ViewLifetime.run config localSchedule (initial a) = localFinished := by rfl

theorem ordinary_shared_write_updates_saved_cell_but_not_peer_local_temp :
    (localPrefix.map fun state => (readAt state a 2, readAt state b 2,
      CellOwners.lookup state.arena.cells 2, (state.tasks a).frames.map (·.previous),
      TextArena.count config.keys state.arena 2)) =
    some (some "Atemp", some "Btemp", some (.text "peer"), [2], 2) := by rfl

theorem first_view_retirement_preserves_peer_frame_and_shared_payload :
    (aRetired.map fun state => ((state.tasks a).shape, (state.tasks b).shape,
      readAt state b 2, CellOwners.lookup state.arena.cells 2,
      TextArena.count config.keys state.arena 2, weak state, state.events,
      readWeak config state a 2)) =
    some (none, some [0,1,4], some "Btemp", some (.text "peer"), 1,
      .object config.target true, [], none) := by rfl

theorem final_peer_leave_restores_before_global_death :
    (localFinished.map fun state => ((state.tasks a).shape, (state.tasks b).shape,
      weak state, state.events, state.arena.cells)) =
    some (none, none, .undef, [.destroy config.target (.text "peer")], [none,none,none,none,none]) := by rfl

theorem final_global_frame_restores_then_destroys_its_selected_view :
    ((aRetired.bind (perform b .dropValue) |>.bind (perform b .leave)).map fun state =>
      (state.events, weak state, (state.tasks a).shape, (state.tasks b).shape,
        state.arena.cells, OwnershipCounters.get TargetLifetime.encoding state.targetCounter ())) =
    some ([.destroy config.target (.text "peer")], .undef, none, none,
      [none,none,none,none,none], 0) := by rfl

def divergent : Option (State 2) := do
  let state ← perform a (.rebind (.fromStart 2) "A") (initial a)
  perform b (.rebind (.fromStart 2) "B") state

def finishOrder (first last : Fin 2) : Option (State 2) := do
  let state ← divergent
  let state ← perform first .dropValue state
  perform last .dropValue state

theorem releasing_b_last_observes_b_actual_private_value :
    ((finishOrder a b).map fun state => (state.events, weak state, state.arena.cells)) =
    some ([.destroy config.target (.text "B")], .undef, [none,none,none,none,none]) := by rfl

theorem releasing_a_last_observes_a_actual_private_value :
    ((finishOrder b a).map fun state => (state.events, weak state, state.arena.cells)) =
    some ([.destroy config.target (.text "A")], .undef, [none,none,none,none,none]) := by rfl

theorem repeated_incoming_copies_do_not_reattach_view_children :
    ((perform a (.copyValue 0) (initial a)).map fun state =>
      ((state.tasks a).values.length, OwnershipCounters.get TargetLifetime.encoding state.targetCounter (),
        TextArena.count config.keys state.arena 2, state.arena)) =
    some (2, 3, 2, (initial a).arena) := by rfl

def duplicatePositions : State 2 := bootstrap config cells
  (fun _ => { shape := some [0,1,2,2], values := [.strong config.target] }) a

theorem duplicate_positions_are_a_valid_admitted_inventory : Valid config duplicatePositions := by
  have caches := initialization_counts_admitted_views_once config cells
    (fun _ : Fin 2 => ({ shape := some [0,1,2,2], values := [.strong config.target] } : ViewLifetime.Task)) a
  have counted : ∀ cell, TextArena.count config.keys duplicatePositions.arena cell = holderCount duplicatePositions cell := caches.1
  refine ⟨⟨⟨?_, (initial_views_and_shared_arena_are_valid a).arena.2⟩, counted⟩,
    ⟨caches.2, fun _ => rfl, ?_, by rfl⟩⟩
  · intro cell
    rw [counted]
    cases cell with
    | zero =>
        change (∃ value, some (WeakSlots.Value.text "a") = some value) ↔ 0 < 2
        exact ⟨fun _ => by decide, fun _ => ⟨.text "a", rfl⟩⟩
    | succ cell => cases cell with
      | zero =>
          change (∃ value, some (WeakSlots.Value.text "b") = some value) ↔ 0 < 2
          exact ⟨fun _ => by decide, fun _ => ⟨.text "b", rfl⟩⟩
      | succ cell => cases cell with
        | zero =>
            change (∃ value, some (WeakSlots.Value.text "old") = some value) ↔ 0 < 4
            exact ⟨fun _ => by decide, fun _ => ⟨.text "old", rfl⟩⟩
        | succ cell =>
            change (∃ value : WeakSlots.Value, none = some value) ↔ 0 < 0
            constructor
            · rintro ⟨_, impossible⟩; cases impossible
            · intro impossible; exact False.elim (Nat.not_lt_zero _ impossible)
  · intro task value member
    exact List.mem_singleton.mp member

theorem retiring_duplicate_positions_consumes_each_holder_once :
    ((perform a .dropValue duplicatePositions |>.bind (perform b .dropValue)).map fun state =>
      (TextArena.count config.keys state.arena 2, state.arena.cells, state.events)) =
    some (0, [none,none,none], [.destroy config.target (.text "old")]) := by rfl

def elementDuring : Option (State 1) := do
  let state ← perform 0 (.capture (.fromStart 2)) (initial (0 : Fin 1))
  perform 0 (.enter (.fromStart 2) "temp") state

def elementRestored : Option (State 1) := elementDuring.bind (perform 0 .leave)
def elementArrayGone : Option (State 1) := elementRestored.bind (perform 0 .dropValue)
def elementGone : Option (State 1) := elementArrayGone.bind (perform 0 .dropCapture)

def render : WeakSlots.Event → String
  | .output text => text
  | .destroy _ (.text text) => "D(" ++ text ++ ") "
  | .destroy _ _ => "D(undef) "

def events {size : Nat} (before after : State size) : String :=
  String.join ((after.events.drop before.events.length).map render)

def observations146 : String := match elementDuring, elementRestored, elementArrayGone, elementGone with
  | some during, some restored, some arrayGone, some final =>
      events (initial (0 : Fin 1)) during ++ "inside=" ++ (readAt during 0 2).getD "undef" ++
      "/" ++ (readCaptured during 0 0).getD "undef" ++ " " ++ events during restored ++
      "restored=" ++ (readAt restored 0 2).getD "undef" ++ " " ++ events restored arrayGone ++
      "after=" ++ (match weak arrayGone with | .undef => "gone" | _ => "live") ++
      "/" ++ (readCaptured arrayGone 0 0).getD "undef" ++ " " ++ events arrayGone final ++ "done\n"
  | _, _, _, _ => "out-of-model\n"

theorem captured_child_outlives_array_without_retaining_its_weak_identity :
    (elementArrayGone.map fun state => ((state.tasks 0).shape, weak state, readCaptured state 0 0,
      TextArena.count config.keys state.arena 2, state.arena.cells, state.events)) =
    some (none, .undef, some "old", 1, [none,none,some (.text "old"),none], [.destroy config.target (.text "old")]) := by rfl

theorem final_child_alias_release_adds_no_array_destruction :
    (elementGone.map fun state => (state.arena.cells, state.events)) =
    some ([none,none,none,none], [.destroy config.target (.text "old")]) := by rfl

def peerAliasSurvivor : Option (State 2) := do
  let state ← perform a (.capture (.fromStart 2)) (initial a)
  let state ← perform a .dropValue state
  perform b .dropValue state

theorem retired_peer_alias_survives_final_releasing_view_detachment :
    (peerAliasSurvivor.map fun state => ((state.tasks a).shape, (state.tasks b).shape,
      readCaptured state a 0, weak state, state.arena.cells, state.events)) =
    some (none, none, some "old", .undef, [none,none,some (.text "old")], [.destroy config.target (.text "old")]) := by rfl

theorem retired_view_cannot_be_recreated_by_weak_or_raw_operations :
    (aRetired.map fun state => ((perform a (.copyValue 0) state).isNone,
      (perform a (.enter (.fromStart 2) "bad") state).isNone,
      (perform a .dropValue state).isNone, readWeak config state a 2)) = some (true, true, true, none) := by rfl

theorem sequential_element_alias_matches_probe_146 :
    observations146 = "inside=temp/old restored=old D(old) after=gone/old done\n" := by rfl

end PerlLocal.ViewLifetimeExamples
