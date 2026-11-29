import PerlLocal.ViewAdmission

/-! Operational framing for an owner context other than the selected one.
Context indices describe ownership locations, not necessarily user tasks. -/
namespace PerlLocal.ViewFraming
open ViewLifetime

theorem cell_release_keeps_tasks {size : Nat} (cfg : Config) (state after : State size)
    (cell : Nat) (completed : releaseCell cfg cell state = some after) : after.tasks = state.tasks :=
  (cell_release_keeps_core_metadata cfg state after cell completed).1

theorem retirement_keeps_peer {size : Nat} (cfg : Config) (state after : State size)
    (peer : Fin size) (different : peer ≠ state.selected)
    (completed : retireView cfg state = some after) : after.tasks peer = state.tasks peer := by
  unfold retireView at completed
  split at completed
  · cases completed
  · simp only [Option.map_eq_some_iff] at completed
    rcases completed with ⟨arena, _, same⟩
    cases same
    simp only [setTask, ite_eq_right different]

theorem target_release_keeps_peer {size : Nat} (cfg : Config) (state after : State size)
    (peer : Fin size) (different : peer ≠ state.selected)
    (completed : releaseTarget cfg state = some after) : after.tasks peer = state.tasks peer := by
  unfold releaseTarget at completed
  simp only [Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨counter, last⟩, _, completed⟩
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at completed
  · split at completed
    · exact retirement_keeps_peer cfg { state with targetCounter := counter } after peer different completed
    · cases completed; rfl
  · split at completed
    · exact retirement_keeps_peer cfg (markDeath cfg { state with targetCounter := counter }) after peer different completed
    · cases completed

theorem successful_action_keeps_unselected_context {size : Nat} (cfg : Config)
    (action : ViewLifetime.Action size) (state after : State size) (peer : Fin size)
    (different : peer ≠ state.selected) (completed : ViewLifetime.step cfg action state = some after) :
    after.tasks peer = state.tasks peer := by
  cases action <;> simp only [ViewLifetime.step] at completed
  case select task => cases completed; rfl
  case copyValue slot =>
      unfold copyValue at completed
      simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, completed⟩
      split at completed
      · split at completed
        · cases completed
        · cases completed; simp only [setTask, ite_eq_right different]
      · cases completed
  case dropValue =>
      unfold dropValue at completed
      split at completed
      · split at completed
        · rename_i value rest shape valuesEq shapeEq accepted
          exact (target_release_keeps_peer cfg (setTask state state.selected { state.tasks state.selected with values := rest }) after peer different completed).trans
            (by simp only [setTask, ite_eq_right different])
        · cases completed
      · cases completed
  case enter selector text | rebind selector text =>
      unfold freshBinding at completed
      simp only [Bind.bind, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨shape, _, index, _, previous, _, completed⟩
      first
      | cases completed; simp only [prepareFresh, setTask, ite_eq_right different]
      | exact congrFun (cell_release_keeps_tasks cfg _ after previous completed) peer |>.trans
          (by simp only [prepareFresh, setTask, ite_eq_right different])
  case leave =>
      unfold leave at completed
      cases frames : (state.tasks state.selected).frames with
      | cons saved rest =>
        simp only [frames, Bind.bind, Option.bind_eq_some_iff] at completed
        rcases completed with ⟨shape, _, index, _, cell, _, next, released, completed⟩
        have selectedSame := (cell_release_keeps_core_metadata cfg _ next cell released).2.2.2.2
        have other : peer ≠ next.selected := by rw [selectedSame]; exact different
        exact (target_release_keeps_peer cfg next after peer other completed).trans
          ((congrFun (cell_release_keeps_tasks cfg _ next cell released) peer).trans
            (by simp only [prepareRestore, setTask, ite_eq_right different]))
      | nil => simp only [frames] at completed; cases completed
  case capture selector =>
      unfold capture at completed
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at completed
      rcases completed with ⟨cell, _, arena, _, same⟩
      cases same
      simp only [setTask, ite_eq_right different]
  case dropCapture =>
      unfold dropCapture at completed
      split at completed
      · cases completed
      · exact (congrFun (cell_release_keeps_tasks cfg _ after _ completed) peer).trans
          (by simp only [setTask, ite_eq_right different])
  case write selector text =>
      unfold ViewLifetime.write at completed
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at completed
      rcases completed with ⟨cell, _, arena, _, same⟩
      cases same; rfl

def identityRoots (task : ViewLifetime.Task) := (task.values, task.frames, task.captured)

theorem target_release_keeps_nonshape_state {size : Nat} (cfg : Config) (state after : State size)
    (completed : releaseTarget cfg state = some after) :
    identityRoots (after.tasks state.selected) = identityRoots (state.tasks state.selected) := by
  have retiring : ∀ before : State size, retireView cfg before = some after →
      identityRoots (after.tasks before.selected) = identityRoots (before.tasks before.selected) := by
    intro before executed
    unfold retireView at executed
    split at executed
    · cases executed
    · simp only [Option.map_eq_some_iff] at executed
      rcases executed with ⟨arena, _, same⟩
      cases same
      simp only [setTask, ↓reduceIte]
      rfl
  unfold releaseTarget at completed
  simp only [Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨counter, last⟩, _, completed⟩
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at completed
  · split at completed
    · exact retiring { state with targetCounter := counter } completed
    · cases completed; rfl
  · split at completed
    · exact retiring (markDeath cfg { state with targetCounter := counter }) completed
    · cases completed


end PerlLocal.ViewFraming
