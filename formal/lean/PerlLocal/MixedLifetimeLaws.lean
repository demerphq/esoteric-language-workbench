import PerlLocal.MixedLifetime

namespace PerlLocal.MixedLifetimeLaws
open MixedLifetime

/-- Array-local proofs can consume this projection; the runtime has only the
single tagged pending list. Hash frames do not introduce ARRAY target holds. -/
def arrayFrames : List MixedLifetime.Frame → List (ArrayLocal.Saved Nat)
  | [] => []
  | .hash _ :: rest => arrayFrames rest
  | .array _ selector previous :: rest => { selector, previous } :: arrayFrames rest

theorem projected_array_frames_count_actual_target_holds (frames : List MixedLifetime.Frame) :
    (arrayFrames frames).length = (frames.map MixedLifetime.Frame.arrayHold).sum := by
  induction frames with
  | nil => rfl
  | cons frame rest ih => cases frame <;>
      simp only [arrayFrames, List.map_cons, List.sum_cons, MixedLifetime.Frame.arrayHold,
        List.length_cons, Nat.zero_add, ih] <;> omega

theorem hash_pop_preserves_the_array_projection (previous : Nat) (rest : List MixedLifetime.Frame) :
    arrayFrames (.hash previous :: rest) = arrayFrames rest := rfl

theorem hash_frame_holds_cell_without_copying_referent (previous : Nat) :
    MixedLifetime.Frame.cell (.hash previous) = previous ∧ MixedLifetime.Frame.arrayHold (.hash previous) = 0 := ⟨rfl, rfl⟩

theorem scalar_detachment_keeps_control {size : Nat} (cfg : Config) (cell : Nat)
    (state after : State size) (old : Option WeakSlots.Value)
    (completed : detach cfg cell state = some (after, old)) :
    after.tasks = state.tasks ∧ after.objects = state.objects ∧ after.registry = state.registry ∧
    after.canonical = state.canonical ∧ after.selected = state.selected ∧ after.events = state.events := by
  unfold detach at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨result, _, same⟩
  cases same
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem plain_release_keeps_control {size : Nat} (cfg : Config) (cell : Nat)
    (state after : State size) (completed : releasePlainCell cfg cell state = some after) :
    after.tasks = state.tasks ∧ after.objects = state.objects ∧ after.registry = state.registry ∧
    after.canonical = state.canonical ∧ after.selected = state.selected ∧ after.events = state.events := by
  unfold releasePlainCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨next, old⟩, executed, completed⟩
  have kept := scalar_detachment_keeps_control cfg cell state next old executed
  split at completed <;> first | (cases completed; exact kept) | cases completed

theorem plain_batch_keeps_control {size : Nat} (cfg : Config) (cells : List Nat)
    (state after : State size) (completed : releasePlainMany cfg cells state = some after) :
    after.tasks = state.tasks ∧ after.objects = state.objects ∧ after.registry = state.registry ∧
    after.canonical = state.canonical ∧ after.selected = state.selected ∧ after.events = state.events := by
  induction cells generalizing state with
  | nil => cases completed; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons cell rest ih =>
      simp only [releasePlainMany, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, released, completed⟩
      have first := plain_release_keeps_control cfg cell state next released
      have later := ih next completed
      exact ⟨later.1.trans first.1, later.2.1.trans first.2.1, later.2.2.1.trans first.2.2.1,
        later.2.2.2.1.trans first.2.2.2.1, later.2.2.2.2.1.trans first.2.2.2.2.1,
        later.2.2.2.2.2.trans first.2.2.2.2.2⟩

theorem final_release_observes_actual_selected_restoration {size : Nat} (cfg : Config)
    (state after : State size) (text : String)
    (one : OwnershipCounters.get TargetLifetime.encoding state.objects () = 1)
    (observed : readArray state state.selected cfg.observedIndex = some text)
    (completed : releaseValue cfg (.strong cfg.target) state = some after) :
    after.events = state.events ++ [.destroy cfg.target (.text text)] ∧
    after.registry cfg.target = false ∧ after.selected = state.selected := by
  unfold releaseValue at completed
  simp only [↓reduceIte, OwnershipCounters.release, one, Bind.bind, Option.bind_some,
    observed, Option.map_some, Option.getD_some] at completed
  cases canonical : state.canonical with
  | none => simp only [canonical, Option.bind_none] at completed; cases completed
  | some cells =>
      simp only [canonical, Option.bind_some] at completed
      have kept := plain_batch_keeps_control cfg cells _ after completed
      refine ⟨kept.2.2.2.2.2, ?_, kept.2.2.2.2.1⟩
      rw [kept.2.2.1]
      simp only [WeakSlots.retire, ↓reduceIte]

theorem selection_changes_only_selector {size : Nat} (state : State size) (who : Fin size) :
    (select who state).cells = state.cells ∧ (select who state).holders = state.holders ∧
    (select who state).objects = state.objects ∧ (select who state).registry = state.registry ∧
    (select who state).tasks = state.tasks ∧ (select who state).canonical = state.canonical ∧
    (select who state).events = state.events ∧ (select who state).selected = who := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A proof-only table certificate checks all Nat locations, not just a sampled
prefix. Runtime operations do not rebuild this inventory. -/
theorem canonical_inventory_certificate {size : Nat} (cfg : Config) (state : State size)
    (certificate : state.holders = OwnershipCounters.fromKeys cfg.keys (roots state)) :
    ∀ cell, OwnershipCounters.get cfg.keys state.holders cell = holders state cell := by
  intro cell
  rw [certificate, OwnershipCounters.initialized_table_is_exact]
  rfl


theorem writable_parent_capability_excludes_plain_child {size : Nat} (cfg : Config)
    (state : State size) (valid : Valid cfg state) (parent child : Nat)
    (parentRole : parent ∈ parentCells state) (childRole : child ∈ childCells state) : parent ≠ child := by
  have allChildren := List.all_eq_true.mp valid.separated parent parentRole
  exact of_decide_eq_true (List.all_eq_true.mp allChildren child childRole)


end PerlLocal.MixedLifetimeLaws
