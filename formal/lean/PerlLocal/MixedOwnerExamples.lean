import PerlLocal.MixedOwners
import PerlLocal.CounterReleaseExamples

namespace PerlLocal.MixedOwnerExamples
local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal
open MixedOwners
open WeakSlots (Observed Event)
set_option maxRecDepth 32768

def code : Container → Nat
  | .array .root => 0
  | .array .original => 1
  | .array .replacement => 2
  | .hash .original => 3
  | .hash .replacement => 4

theorem code_is_injective : Function.Injective code := by
  intro left right equal
  cases left <;> cases right <;> rename_i first last <;>
    cases first <;> cases last <;> cases equal <;> rfl

def config : Config where
  arrays := {
    key := fun id => match id with | .root => [false,false] | .original => [false,true] | .replacement => [true]
    injective := by intro left right same; cases left <;> cases right <;> cases same <;> rfl }
  hashes := {
    key := fun id => match id with | .original => [false] | .replacement => [true]
    injective := by intro left right same; cases left <;> cases right <;> cases same <;> rfl }
  arrayBase := fun id => match id with | .root => [1,2] | .original => [3,4,5] | .replacement => [6,7,8]
  hashBase := fun id => match id with | .original => 9 | .replacement => 10
  handle := fun object => { index := 10 + code object, generation := 1 }
  distinct := by
    intro left right same
    have indices := congrArg WeakSlots.Handle.index same
    apply code_is_injective
    change 10 + code left = 10 + code right at indices
    omega

def layout := CounterReleaseExamples.layout
def task : Fin 1 := 0
def c : WeakSlots.Handle := { index := 0, generation := 1 }
def t : WeakSlots.Handle := { index := 1, generation := 1 }
def n : WeakSlots.Handle := { index := 2, generation := 1 }

def values : List WeakSlots.Value := [
  .text "context", .text "root", .strong (config.handle (.hash .original)),
  .text "a", .text "b", .strong c, .text "x", .text "y", .text "z",
  .strong (config.handle (.array .original)), .strong (config.handle (.array .replacement)), .undef]

def pool : CellPool.Pool 1 where
  cells := values.map some
  tasks := fun _ => { slot := 0, captured := [11], external := pins config }
  registry := fun handle => if handle.generation = 1 ∧ handle.index ≤ 14 then true else false
  selected := task

def initial : State 1 := MixedOwners.bootstrap layout config pool (fun _ => {})

def root : WeakSlots.Value := .strong (config.handle (.array .root))
def oldHash : WeakSlots.Value := .strong (config.handle (.hash .original))
def mixedParents : List Hop := [.array (.fromStart 1), .hash]

def perform (action : Action) (state : State 1) : Option (State 1) :=
  MixedOwners.step layout config task action (MixedOwners.select task state)

def leafCell (start : WeakSlots.Value) (parents : List Hop) (selector : ArrayLocal.Selector) (state : State 1) : Option Nat := do
  let object ← MixedOwners.resolve config state task start parents
  selectedCell config (state.scopes task) object (.array selector)

def captureLeaf (start : WeakSlots.Value) (parents : List Hop) (selector : ArrayLocal.Selector) (state : State 1) : Option (State 1) := do
  let cell ← leafCell start parents selector state
  perform (.scalar (.capture cell)) state

def writeLeaf (start : WeakSlots.Value) (parents : List Hop) (selector : ArrayLocal.Selector)
    (value : WeakSlots.Value) (state : State 1) : Option (State 1) := do
  let cell ← leafCell start parents selector state
  perform (.scalar (.write cell value)) state

def readAlias (index : Nat) (state : State 1) : Option Observed := do
  let cell ← (state.core.pool.tasks task).captured[index]?
  let value ← CellOwners.lookup state.core.pool.cells cell
  return WeakSlots.observe state.core.pool.registry value

def saveWeakTemporary (state : State 1) : Option (State 1) := do
  let cell ← (state.core.pool.tasks task).captured[0]?
  let .strong handle ← CellOwners.lookup state.core.pool.cells cell | none
  let observer ← (state.core.pool.tasks task).captured[1]?
  perform (.scalar (.write observer (.weak handle))) state

def label (handle : WeakSlots.Handle) : String := if handle = c then "c" else if handle = t then "t" else if handle = n then "n" else "unexpected-container"

def visible : Observed → String
  | .undef => "undef"
  | .text text => text
  | .object handle _ => label handle

def arrayText (start : WeakSlots.Value) (parents : List Hop) (state : State 1) : Option String := do
  let .array id ← MixedOwners.resolve config state task start parents | none
  let text ← (MixedOwners.array config (state.scopes task) id).mapM fun cell => do
    let value ← CellOwners.lookup state.core.pool.cells cell
    return visible (WeakSlots.observe state.core.pool.registry value)
  return String.intercalate "," text

def original : WeakSlots.Value := .strong (config.handle (.array .original))
def replacement : WeakSlots.Value := .strong (config.handle (.array .replacement))

def beforeExit : Option (State 1) := do
  let state ← perform (.pathArray root mixedParents (.fromStart 2) (.strong t)) initial
  let state ← captureLeaf root mixedParents (.fromStart 2) state
  let state ← saveWeakTemporary state
  let state ← writeLeaf root [] (.fromStart 1) (.strong (config.handle (.hash .replacement))) state
  let oldText ← arrayText original [] state
  let newText ← arrayText root mixedParents state
  perform (.output ("inside old=" ++ oldText ++ " new=" ++ newText ++ " ")) state

def afterExit : Option (State 1) := beforeExit.bind (perform .leave)

def afterEscapedRelease : Option (State 1) := do
  let state ← afterExit
  let oldText ← arrayText original [] state
  let newText ← arrayText root mixedParents state
  let state ← perform (.output ("restored old=" ++ oldText ++ " new=" ++ newText ++ " ")) state
  let state ← perform (.scalar .dropCapture) state
  let weak ← readAlias 0 state
  perform (.output ("weak=" ++ (match weak with | .undef => "gone" | _ => "live") ++ "\n")) state

def nested : Option (State 1) := do
  let state ← afterEscapedRelease
  let state ← writeLeaf original [] (.fromStart 2) (.text "done") state
  let state ← perform (.pathHash oldHash [] replacement) state
  let state ← perform (.pathArray oldHash [.hash] (.fromStart 2) (.strong n)) state
  let text ← arrayText replacement [] state
  let state ← perform (.output ("nested=" ++ text ++ " ")) state
  let state ← perform .leave state
  let text ← arrayText replacement [] state
  let state ← perform (.output ("inner-restored=" ++ text ++ " ")) state
  let state ← perform .leave state
  let text ← arrayText oldHash [.hash] state
  perform (.output ("hash-restored=" ++ text ++ "\n")) state

def render : Event → String
  | .output text => text
  | .destroy handle _ => "D(" ++ label handle ++ ") "

def observations : String := (nested.map fun state => String.join (state.core.pool.events.map render)).getD "unsupported"

theorem explicit_mixed_execution_matches_independent_perl :
    observations = "inside old=a,b,t new=x,y,z restored old=a,b,c new=x,y,z D(t) weak=gone\nD(c) nested=x,y,n D(n) inner-restored=x,y,z hash-restored=a,b,done\n" := by decide

theorem ancestor_rebinding_changes_future_resolution_but_not_the_captured_frame :
    beforeExit.map (fun state => MixedOwners.resolve config state task root mixedParents) = some (some (.array .replacement)) ∧
    beforeExit.map (fun state => (state.scopes task).pending.map Frame.target) = some [.array .original] ∧
    afterExit.bind (arrayText original []) = some "a,b,c" ∧
    afterExit.bind (arrayText replacement []) = some "x,y,z" := by decide

theorem escaped_temporary_and_actual_weak_observer_survive_exit :
    afterExit.bind (readAlias 0) = some (.object t false) ∧
    afterExit.bind (readAlias 1) = some (.object t true) ∧
    afterEscapedRelease.bind (readAlias 0) = some .undef := by decide

theorem runtime_has_no_flat_aggregate_ledger :
    nested.map (fun state => (state.core.pool.tasks task).saved) = some [] ∧
    nested.map (fun state => (state.scopes task).pending) = some [] := by decide

theorem stale_generation_wrong_kind_and_unadmitted_handle_are_rejected :
    MixedOwners.resolve config initial task (.strong { index := 10, generation := 0 }) [] = none ∧
    MixedOwners.resolve config initial task oldHash [.array (.fromStart 1)] = none ∧
    MixedOwners.resolve config initial task (.strong c) [] = none := by decide

theorem occupied_dense_storage_iff_in_range (items : List WeakSlots.Value) (index : Nat) :
    (∃ value, CellOwners.lookup (items.map some) index = some value) ↔ index < items.length := by
  induction items generalizing index with
  | nil =>
      constructor
      · rintro ⟨value, found⟩; cases found
      · intro inside; exact False.elim ((Nat.not_lt_zero index) inside)
  | cons head rest ih =>
      cases index with
      | zero => exact ⟨fun _ => Nat.zero_lt_succ _, fun _ => ⟨head, rfl⟩⟩
      | succ index =>
          change (∃ value, CellOwners.lookup (rest.map some) index = some value) ↔ Nat.succ index < Nat.succ rest.length
          rw [Nat.succ_lt_succ_iff]
          exact ih index

theorem initial_projected_pool_is_coherent : CellPool.Coherent (erase config initial).pool := by
  apply (CellPool.snapshot_coherence_iff_global_coherence (erase config initial).pool task).mp
  intro index
  change (∃ value, CellOwners.lookup (values.map some) index = some value) ↔ index ∈ List.range 12
  rw [occupied_dense_storage_iff_in_range, List.mem_range]
  rfl

theorem initial_is_valid : Valid layout config initial := by
  refine ⟨MixedOwners.bootstrap_uses_projected_aggregate_roots layout config pool _, initial_projected_pool_is_coherent, ?_, ?_⟩
  · constructor
    · intro who; exact ⟨rfl, rfl⟩
    · intro object; cases object with
      | array id => cases id <;> decide
      | hash id => cases id <;> decide
  · intro who frame member
    cases member

theorem finite_programs_from_the_actual_initial_state_are_valid (actions : List (Fin 1 × Action)) (result : State 1)
    (executed : MixedOwners.run layout config actions initial = some result) : Valid layout config result :=
  finite_mixed_schedules_preserve_projected_ownership_and_retention layout config actions initial result initial_is_valid executed

def a : Fin 2 := 0
def b : Fin 2 := 1

def peerPool : CellPool.Pool 2 where
  cells := (values ++ [WeakSlots.Value.text "base-b"]).map some
  tasks := fun who => { slot := if who = a then 0 else 12, captured := [11], external := pins config }
  registry := pool.registry
  selected := a

def peerInitial : State 2 := MixedOwners.bootstrap layout config peerPool (fun _ => {})

def performAt (who : Fin 2) (action : Action) (state : State 2) : Option (State 2) :=
  MixedOwners.step layout config who action (MixedOwners.select who state)

def peerLeaf (who : Fin 2) (start : WeakSlots.Value) (parents : List Hop) (selector : ArrayLocal.Selector)
    (state : State 2) : Option Nat := do
  let object ← MixedOwners.resolve config state who start parents
  selectedCell config (state.scopes who) object (.array selector)

def peerBeforeExit : Option (State 2) := do
  let state ← performAt a (.pathArray root mixedParents (.fromStart 2) (.strong t)) peerInitial
  let cell ← peerLeaf a root mixedParents (.fromStart 2) state
  let .strong handle ← CellOwners.lookup state.core.pool.cells cell | none
  let observer ← (state.core.pool.tasks b).captured[0]?
  let state ← performAt b (.scalar (.write observer (.weak handle))) state
  let state ← performAt b (.scalar (.capture cell)) state
  let state ← performAt b (.pathArray root mixedParents (.fromStart 2) (.strong n)) state
  let ancestor ← peerLeaf a root [] (.fromStart 1) state
  let state ← performAt a (.scalar (.write ancestor (.strong (config.handle (.hash .replacement))))) state
  performAt a .leave state

def peerAfterExit : Option (State 2) := peerBeforeExit.bind (performAt b .leave)
def peerFinal : Option (State 2) := peerAfterExit.bind (performAt b (.scalar .dropCapture))

def peerReadOriginal (who : Fin 2) (state : State 2) : Option Observed := do
  let cell ← peerLeaf who original [] (.fromStart 2) state
  let value ← CellOwners.lookup state.core.pool.cells cell
  return WeakSlots.observe state.core.pool.registry value

def peerReadAlias (who : Fin 2) (index : Nat) (state : State 2) : Option Observed := do
  let cell ← (state.core.pool.tasks who).captured[index]?
  let value ← CellOwners.lookup state.core.pool.cells cell
  return WeakSlots.observe state.core.pool.registry value

theorem out_of_order_mixed_tasks_keep_distinct_views_and_captured_targets :
    peerBeforeExit.bind (peerReadOriginal a) = some (.object c false) ∧
    peerBeforeExit.bind (peerReadOriginal b) = some (.object n false) ∧
    peerBeforeExit.map (fun state => MixedOwners.resolve config state b root mixedParents) = some (some (.array .replacement)) ∧
    peerBeforeExit.map (fun state => (state.scopes b).pending.map Frame.target) = some [.array .original] ∧
    peerBeforeExit.map (fun state => state.core.pool.events) = some [] := by decide

theorem peer_alias_retains_temporary_after_both_scopes_restore :
    peerAfterExit.bind (peerReadAlias b 0) = some (.object t false) ∧
    peerAfterExit.bind (peerReadAlias b 1) = some (.object t true) ∧
    peerAfterExit.map (fun state => state.core.pool.events) = some [.destroy n (.text "base-b")] ∧
    peerFinal.bind (peerReadAlias b 0) = some .undef ∧
    peerFinal.map (fun state => state.core.pool.events) = some [.destroy n (.text "base-b"), .destroy t (.text "base-b")] := by decide

theorem peer_initial_is_valid : Valid layout config peerInitial := by
  refine ⟨MixedOwners.bootstrap_uses_projected_aggregate_roots layout config peerPool _, ?_, ?_, ?_⟩
  · intro index
    constructor
    · intro occupied
      have inside := (occupied_dense_storage_iff_in_range (values ++ [WeakSlots.Value.text "base-b"]) index).mp occupied
      change index < 13 at inside
      by_cases last : index = 12
      · subst index; exact ⟨b, List.mem_cons.mpr (Or.inl rfl)⟩
      · have earlier : index < 12 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ inside) last
        refine ⟨a, ?_⟩
        change index ∈ List.range 12
        exact List.mem_range.mpr earlier
    · rintro ⟨who, held⟩
      apply (occupied_dense_storage_iff_in_range (values ++ [WeakSlots.Value.text "base-b"]) index).mpr
      change index < 13
      by_cases same : who = a
      · subst who
        change index ∈ List.range 12 at held
        exact Nat.lt_trans (List.mem_range.mp held) (by decide)
      · change index ∈ (if who = a then 0 else 12) :: (List.range 12).tail at held
        rw [ite_eq_right same] at held
        rcases List.mem_cons.mp held with last | tail
        · subst index; decide
        · exact Nat.lt_trans (List.mem_range.mp (List.mem_of_mem_tail tail)) (by decide)
  · constructor
    · intro who; exact ⟨rfl, rfl⟩
    · intro object; cases object with
      | array id => cases id <;> decide
      | hash id => cases id <;> decide
  · intro who frame member; cases member

theorem finite_peer_programs_preserve_all_mixed_invariants (actions : List (Fin 2 × Action)) (result : State 2)
    (executed : MixedOwners.run layout config actions peerInitial = some result) : Valid layout config result :=
  finite_mixed_schedules_preserve_projected_ownership_and_retention layout config actions peerInitial result peer_initial_is_valid executed

end PerlLocal.MixedOwnerExamples
