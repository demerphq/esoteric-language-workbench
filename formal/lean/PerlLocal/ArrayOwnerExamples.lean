import PerlLocal.ArrayOwners
import PerlLocal.ElementOwnerExamples

namespace PerlLocal.ArrayOwnerExamples
local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal
open ArrayOwners
open WeakSlots (Observed Event)
set_option maxRecDepth 16384

def layout := ElementOwnerExamples.layout
def c := CellPoolExamples.object
def t := ElementOwnerExamples.temporary
def s : WeakSlots.Handle := { index := 2, generation := 1 }
def task : Fin 1 := 0

def config (large : Bool) : Config where
  object := 20
  key := [false]
  base := if large then [1, 2, 3] else [1, 2]

def pool (large : Bool) : CellPool.Pool 1 where
  cells := [some (.text "context"), some (.text "a"), some (.text "b")] ++
    if large then [some (.strong c), some (.weak c)] else []
  tasks := fun _ => { slot := 0, saved := (config large).base, captured := if large then [4] else [] }
  registry := fun handle => if handle = c ∨ handle = t ∨ handle = s then true else false
  selected := task

def initial (large : Bool) : State 1 where
  owned := CounterRelease.bootstrap layout (pool large)
  scopes := fun _ => { cells := (config large).base }

def perform {size : Nat} (cfg : Config) (who : Fin size) (action : Action) (state : State size) : Option (State size) :=
  ArrayOwners.step layout cfg who action (ArrayOwners.select who state)

def selectedCell {size : Nat} (cfg : Config) (who : Fin size) (selector : ArrayLocal.Selector) (state : State size) : Option Nat := do
  let cells := shape cfg (state.scopes who)
  let index ← ArrayLocal.resolveIndex selector cells.length
  ArrayLocal.getAt cells index

def writeAt {size : Nat} (cfg : Config) (who : Fin size) (selector : ArrayLocal.Selector) (value : WeakSlots.Value) (state : State size) : Option (State size) := do
  let cell ← selectedCell cfg who selector state
  perform cfg who (.scalar (.write cell value)) state

def captureFrom {size : Nat} (cfg : Config) (source target : Fin size) (selector : ArrayLocal.Selector) (state : State size) : Option (State size) := do
  let cell ← selectedCell cfg source selector state
  perform cfg target (.scalar (.capture cell)) state

def readAlias {size : Nat} (who : Fin size) (index : Nat) (state : State size) : Option Observed := do
  let cell ← (state.owned.pool.tasks who).captured[index]?
  let value ← CellOwners.lookup state.owned.pool.cells cell
  return WeakSlots.observe state.owned.pool.registry value

def name (handle : WeakSlots.Handle) : String := if handle = c then "c" else if handle = t then "t" else "s"

def visible : Observed → String
  | .undef => "undef"
  | .text text => text
  | .object handle _ => name handle

def shapeText {size : Nat} (cfg : Config) (who : Fin size) (state : State size) : Option String := do
  let values ← (shape cfg (state.scopes who)).mapM fun cell => do
    let value ← CellOwners.lookup state.owned.pool.cells cell
    return visible (WeakSlots.observe state.owned.pool.registry value)
  return String.intercalate "," values

def render : Event → String
  | .output text => text
  | .destroy handle _ => "D(" ++ name handle ++ ") "

def trace {size : Nat} (state : State size) : String := String.join (state.owned.pool.events.map render)

def grownBeforeExit : Option (State 1) := do
  let state ← perform (config true) task (.enter (.fromEnd 2) (.strong t)) (initial true)
  let state ← perform (config true) task (.push (.text "d")) state
  perform (config true) task (.output "inside ") state

def grownAfterExit : Option (State 1) := grownBeforeExit.bind (perform (config true) task .leave)

def negativeCase : Option (State 1) := do
  let state ← grownAfterExit
  let text ← shapeText (config true) task state
  let state ← perform (config true) task (.output ("outside=" ++ text ++ " ")) state
  let state ← writeAt (config true) task (.fromStart 1) (.text "done") state
  perform (config true) task (.output "after\n") state

def shiftedCase : Option (State 1) := do
  let state ← perform (config false) task (.enter (.fromStart 0) (.strong s)) (initial false)
  let state ← perform (config false) task .shift state
  let state ← perform (config false) task (.output "shifted ") state
  let state ← perform (config false) task .leave state
  let text ← shapeText (config false) task state
  perform (config false) task (.output ("restored=" ++ text ++ "\n")) state

def positiveCase : Option (State 1) := do
  let state ← perform (config true) task (.enter (.fromStart 1) (.strong t)) (initial true)
  let state ← perform (config true) task .shift state
  let state ← perform (config true) task (.output "positive-inside ") state
  let state ← perform (config true) task .leave state
  let text ← shapeText (config true) task state
  let state ← perform (config true) task (.output ("positive-outside=" ++ text ++ " ")) state
  let state ← writeAt (config true) task (.fromStart 0) (.text "done") state
  perform (config true) task (.output "positive-after\n") state

def observations : String := (negativeCase.map trace).getD "unsupported" ++ (shiftedCase.map trace).getD "unsupported" ++
  (positiveCase.map trace).getD "unsupported"

theorem sequential_array_destruction_matches_the_independent_probe :
    observations = "inside D(c) outside=a,t,b,d D(t) after\nD(s) shifted restored=a\npositive-inside D(c) positive-outside=t,b D(t) positive-after\n" := by decide

theorem positive_index_one_restores_current_position_after_shift :
    positiveCase.bind (shapeText (config true) task) = some "done,b" ∧
    positiveCase.bind (readAlias task 0) = some .undef := by decide

theorem negative_restore_releases_c_while_t_remains_in_shape :
    grownAfterExit.bind (shapeText (config true) task) = some "a,t,b,d" ∧
    grownAfterExit.map (fun state => OwnershipCounters.get layout.objects state.owned.objects c) = some 0 ∧
    grownAfterExit.map (fun state => OwnershipCounters.get layout.objects state.owned.objects t) = some 1 ∧
    grownBeforeExit.bind (readAlias task 0) = some (.object c true) ∧
    grownAfterExit.bind (readAlias task 0) = some .undef := by decide

/-- Reuse the preceding genuinely coherent two-task pool: array base [2,3]
replaces the earlier two logical entry heads, with identical root occurrences. -/
def peerConfig : Config := { object := 20, key := [false], base := [2, 3] }
def peerInitial : State 2 where
  owned := ElementOwnerExamples.initial.owned
  scopes := fun _ => { cells := [2, 3] }

def peerRetained : Option (State 2) := do
  let a := CellPoolExamples.a
  let b := CellPoolExamples.b
  let state ← perform peerConfig a (.enter (.fromEnd 1) (.strong t)) peerInitial
  let observer ← (state.owned.pool.tasks b).captured[0]?
  let state ← perform peerConfig b (.scalar (.write observer (.weak t))) state
  let state ← captureFrom peerConfig a b (.fromEnd 1) state
  let state ← perform peerConfig a (.push (.text "d")) state
  let state ← perform peerConfig a .leave state
  let state ← perform peerConfig a .shift state
  perform peerConfig a .shift state

theorem peer_alias_keeps_temporary_after_it_leaves_the_array_shape :
    peerRetained.bind (shapeText peerConfig CellPoolExamples.a) = some "other" ∧
    peerRetained.bind (shapeText peerConfig CellPoolExamples.b) = some "c,other" ∧
    peerRetained.bind (readAlias CellPoolExamples.b 0) = some (.object t false) ∧
    peerRetained.bind (readAlias CellPoolExamples.b 1) = some (.object t true) ∧
    peerRetained.map (fun state => state.owned.pool.events) = some [] := by decide

theorem final_peer_release_expires_the_actual_weak_observer :
    (peerRetained.bind (perform peerConfig CellPoolExamples.b (.scalar .dropCapture))).map
      (fun state => state.owned.pool.events) = some [.destroy t (.text "base-b")] ∧
    (peerRetained.bind (perform peerConfig CellPoolExamples.b (.scalar .dropCapture))).bind
      (readAlias CellPoolExamples.b 0) = some .undef := by decide

theorem out_of_range_exit_is_unsupported_before_release :
    let prepared := perform (config false) task (.enter (.fromStart 1) (.strong s)) (initial false)
    let shortened := prepared.bind (perform (config false) task .shift)
    shortened.isSome = true ∧ shortened.bind (perform (config false) task .leave) = none := by decide

theorem peer_initial_is_valid : Valid layout peerConfig peerInitial := by
  refine ⟨ElementOwnerExamples.initial_is_valid.1, ?_, ElementOwnerExamples.initial_cells_are_coherent⟩
  intro who
  have saved := ElementOwnerExamples.initial_view_and_ledger_are_aligned who |>.1
  exact ⟨saved, rfl⟩

theorem sequential_initial_is_aligned (large : Bool) : Aligned (config large) (initial large) := by
  intro who; cases large <;> exact ⟨rfl, rfl⟩

theorem sequential_initial_cells_are_coherent (large : Bool) : CellPool.Coherent (pool large) := by
  apply (CellPool.snapshot_coherence_iff_global_coherence (pool large) task).mp
  intro location
  cases large with
  | false =>
      cases location with
      | zero => exact ⟨fun _ => by decide, fun _ => ⟨.text "context", rfl⟩⟩
      | succ location => cases location with
        | zero => exact ⟨fun _ => by decide, fun _ => ⟨.text "a", rfl⟩⟩
        | succ location => cases location with
          | zero => exact ⟨fun _ => by decide, fun _ => ⟨.text "b", rfl⟩⟩
          | succ location =>
              constructor
              · rintro ⟨value, found⟩; cases found
              · intro held
                change Nat.succ (Nat.succ (Nat.succ location)) ∈ List.range 3 at held
                have inside := List.mem_range.mp held
                have lower := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le location)))
                exact False.elim ((Nat.not_lt_of_ge lower) inside)
  | true =>
      cases location with
      | zero => exact ⟨fun _ => by decide, fun _ => ⟨.text "context", rfl⟩⟩
      | succ location => cases location with
        | zero => exact ⟨fun _ => by decide, fun _ => ⟨.text "a", rfl⟩⟩
        | succ location => cases location with
          | zero => exact ⟨fun _ => by decide, fun _ => ⟨.text "b", rfl⟩⟩
          | succ location => cases location with
            | zero => exact ⟨fun _ => by decide, fun _ => ⟨.strong c, rfl⟩⟩
            | succ location => cases location with
              | zero => exact ⟨fun _ => by decide, fun _ => ⟨.weak c, rfl⟩⟩
              | succ location =>
                  constructor
                  · rintro ⟨value, found⟩; cases found
                  · intro held
                    change Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ location)))) ∈ List.range 5 at held
                    have inside := List.mem_range.mp held
                    have lower := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le location)))))
                    exact False.elim ((Nat.not_lt_of_ge lower) inside)

theorem sequential_initial_is_valid (large : Bool) : Valid layout (config large) (initial large) :=
  ⟨CounterRelease.bootstrap_counts_all_owners_once layout (pool large), sequential_initial_is_aligned large,
    sequential_initial_cells_are_coherent large⟩

theorem finite_peer_array_schedules_preserve_all_invariants (actions : List (Fin 2 × Action)) (result : State 2)
    (executed : ArrayOwners.run layout peerConfig actions peerInitial = some result) : Valid layout peerConfig result :=
  finite_array_schedules_preserve_exact_ownership_and_shapes layout peerConfig actions peerInitial result peer_initial_is_valid executed

end PerlLocal.ArrayOwnerExamples
