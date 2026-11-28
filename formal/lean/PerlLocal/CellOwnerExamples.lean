import PerlLocal.CellOwners

namespace PerlLocal.CellOwnerExamples
open WeakSlots (Handle Value Observed Event)
open CellOwners
set_option maxRecDepth 16384

def object : Handle := { index := 0, generation := 1 }

def base : State where
  cells := [some (.text "base")]
  slot := 0
  registry := fun handle => if handle = object then true else false

def weakBase : State := { base with cells := [some (.weak object)], external := [.strong object] }

theorem initial_is_coherent (state : State) (contents : Value)
    (cells : state.cells = [some contents]) (slot : state.slot = 0)
    (saved : state.saved = []) (captured : state.captured = []) (ambient : state.ambient = []) : Coherent state := by
  intro location
  cases location <;> simp [lookup, holders, cells, slot, saved, captured, ambient]

theorem base_is_coherent : Coherent base := initial_is_coherent base (.text "base") rfl rfl rfl rfl rfl

theorem weak_base_is_coherent : Coherent weakBase := initial_is_coherent weakBase (.weak object) rfl rfl rfl rfl rfl

def visible : Observed → String
  | .undef => "undef"
  | .text value => value
  | .object _ _ => "object"

def render : Event → String
  | .output value => value
  | .destroy _ value => s!"destroy/visible={visible value} "

def weakFlag : Observed → Nat
  | .object _ true => 1
  | _ => 0

/-- Resolve aliases through actual capture registers. No literal cell ID is
used to write or report the hidden saved scalar. -/
def editedPrefix : Option State := do
  let state ← captureCurrent weakBase
  let state := enterLocal (.text "temp") state
  let state ← writeCaptured 0 (.text "edited-saved") state
  dropExternal state

def savedAlias : Option State := do
  let state ← editedPrefix
  let savedValue ← readCaptured 0 state
  let state := emit s!"inside={visible (observeCell state state.slot)} saved={visible savedValue} " state
  let state ← leaveLocal state
  let value := observeCell state state.slot
  return emit s!"restored={visible value} weak={weakFlag value}\n" state

def savedAliasObservations : String := ((savedAlias).map fun state => String.join (state.events.map render)).getD "unsupported"

theorem hidden_alias_edit_is_restored_and_destruction_sees_temporary :
    savedAliasObservations = "destroy/visible=temp inside=temp saved=edited-saved restored=edited-saved weak=0\n" := by decide

def retained : Option State := do
  let state := enterLocal (.strong object) base
  let state ← captureCurrent state
  let state ← duplicateCapture 0 state
  let state ← copyCellValue state.slot state
  leaveLocal state

theorem two_scalar_aliases_and_one_value_copy_have_two_object_owners :
    retained.map (fun state => state.captured) = some [1, 1] ∧
    retained.map (fun state => strongCount state object) = some 2 ∧
    retained.bind (readCaptured 0) = some (.object object false) ∧
    retained.bind (readCaptured 1) = some (.object object false) := by decide

def dropCase : Option State := do
  let state ← retained
  let state := emit s!"mode=drop restored={visible (observeCell state state.slot)} " state
  let state ← dropCapture state
  let state := emit "drop-a " state
  let state ← dropExternal state
  let state := emit "drop-copy " state
  let state ← dropCapture state
  return emit "drop-b after\n" state

def writeCase : Option State := do
  let state ← retained
  let state := emit s!"mode=write restored={visible (observeCell state state.slot)} " state
  let state ← dropExternal state
  let state := emit "drop-copy " state
  let state ← writeCaptured 0 (.text "edited") state
  let first ← readCaptured 0 state
  let second ← readCaptured 1 state
  let state := emit s!"edited={visible first}:{visible second} " state
  let state ← dropCapture state
  let state := emit "drop-a " state
  let state ← dropCapture state
  return emit "drop-b after\n" state

def observations : String := String.join ([dropCase, writeCase].map fun result =>
  (result.map fun state => String.join (state.events.map render)).getD "unsupported")

theorem last_scalar_holder_and_aliased_overwrite_destroy_in_restored_context :
    observations = "mode=drop restored=base drop-a drop-copy destroy/visible=base drop-b after\nmode=write restored=base drop-copy destroy/visible=base edited=edited:edited drop-a drop-b after\n" := by decide

theorem both_cleanup_paths_leave_no_temporary_cell_or_object_owner :
    [dropCase, writeCase].all (fun result => (result.map fun state =>
      (lookup state.cells 1 == none) && (strongCount state object == 0) && state.captured.isEmpty).getD false) = true := by decide

/-- Generic Option composition used to prove topology safety of actual fixture
executions, including their dynamically read output values. -/
def AllCoherent (result : Option State) : Prop := ∀ state, result = some state → Coherent state

theorem binding_preserves_coherence (source : Option State) (next : State → Option State)
    (safeSource : AllCoherent source) (safeNext : ∀ state, Coherent state → AllCoherent (next state)) :
    AllCoherent (source.bind next) := by
  intro result executed
  cases selected : source with
  | none => simp only [selected, Option.bind_none] at executed; cases executed
  | some state =>
      simp only [selected, Option.bind_some] at executed
      exact safeNext state (safeSource state selected) result executed

theorem retained_setup_is_coherent : AllCoherent retained := by
  unfold retained
  apply binding_preserves_coherence
  · intro result captured
    exact capture_preserves_cell_ownership _ result _ (local_entry_preserves_cell_ownership _ _ base_is_coherent) captured
  · intro state coherent
    apply binding_preserves_coherence
    · intro result copied
      exact duplicating_capture_preserves_cell_ownership state result 0 coherent copied
    · intro state coherent
      apply binding_preserves_coherence
      · intro result copied
        exact copying_value_preserves_cell_ownership state result state.slot coherent copied
      · intro state coherent result restored
        exact local_exit_preserves_cell_ownership state result coherent restored

theorem edited_prefix_is_coherent : AllCoherent editedPrefix := by
  unfold editedPrefix
  apply binding_preserves_coherence
  · intro result captured
    exact capture_preserves_cell_ownership weakBase result weakBase.slot weak_base_is_coherent captured
  · intro state coherent
    apply binding_preserves_coherence
    · intro result written
      exact writing_captured_alias_preserves_cell_ownership _ result 0 _ (local_entry_preserves_cell_ownership state _ coherent) written
    · intro state coherent result dropped
      exact dropping_external_value_preserves_cell_ownership state result coherent dropped

theorem observed_value_bind_preserves_coherence (source : Option α) (next : α → Option State)
    (safeNext : ∀ value, AllCoherent (next value)) : AllCoherent (source.bind next) := by
  intro result executed
  cases selected : source with
  | none => simp only [selected, Option.bind_none] at executed; cases executed
  | some value =>
      simp only [selected, Option.bind_some] at executed
      exact safeNext value result executed

theorem actual_saved_alias_result_is_coherent : AllCoherent savedAlias := by
  unfold savedAlias
  apply binding_preserves_coherence _ _ edited_prefix_is_coherent
  intro state coherent
  apply observed_value_bind_preserves_coherence
  intro savedValue
  apply binding_preserves_coherence
  · intro result restored
    apply local_exit_preserves_cell_ownership _ result ?_ restored
    exact coherent
  · intro state coherent result finished
    cases finished; exact coherent

theorem actual_drop_result_is_coherent : AllCoherent dropCase := by
  unfold dropCase
  apply binding_preserves_coherence _ _ retained_setup_is_coherent
  intro state coherent
  apply binding_preserves_coherence
  · intro result dropped
    apply dropping_capture_preserves_cell_ownership _ result ?_ dropped
    exact coherent
  · intro state coherent
    apply binding_preserves_coherence
    · intro result dropped
      apply dropping_external_value_preserves_cell_ownership _ result ?_ dropped
      exact coherent
    · intro state coherent
      apply binding_preserves_coherence
      · intro result dropped
        apply dropping_capture_preserves_cell_ownership _ result ?_ dropped
        exact coherent
      · intro state coherent result finished
        cases finished; exact coherent

theorem actual_write_result_is_coherent : AllCoherent writeCase := by
  unfold writeCase
  apply binding_preserves_coherence _ _ retained_setup_is_coherent
  intro state coherent
  apply binding_preserves_coherence
  · intro result dropped
    apply dropping_external_value_preserves_cell_ownership _ result ?_ dropped
    exact coherent
  · intro state coherent
    apply binding_preserves_coherence
    · intro result written
      apply writing_captured_alias_preserves_cell_ownership _ result 0 _ ?_ written
      exact coherent
    · intro state coherent
      apply observed_value_bind_preserves_coherence
      intro first
      apply observed_value_bind_preserves_coherence
      intro second
      apply binding_preserves_coherence
      · intro result dropped
        apply dropping_capture_preserves_cell_ownership _ result ?_ dropped
        exact coherent
      · intro state coherent
        apply binding_preserves_coherence
        · intro result dropped
          apply dropping_capture_preserves_cell_ownership _ result ?_ dropped
          exact coherent
        · intro state coherent result finished
          cases finished; exact coherent

end PerlLocal.CellOwnerExamples
