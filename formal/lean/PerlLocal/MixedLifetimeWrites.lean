import PerlLocal.MixedLifetimeScopes

/-! Actual captured parent-cell assignment: acquire, publish, release. The
role premise excludes strong writes to this bounded plain-child domain. -/
namespace PerlLocal.MixedLifetimeWrites
open MixedLifetime MixedLifetimePreservation MixedLifetimeRelease MixedLifetimeScopes

theorem loaded_register_is_an_actual_member (entries : List α) (slot : Nat) (value : α)
    (loaded : ArrayLocal.getAt entries slot = some value) : value ∈ entries := by
  induction entries generalizing slot with
  | nil => cases loaded
  | cons head rest ih =>
      cases slot with
      | zero => cases loaded; exact List.mem_cons_self
      | succ slot => exact List.mem_cons_of_mem _ (ih slot loaded)

theorem captured_register_supplies_a_parent_capability {size : Nat} (state : State size)
    (slot cell : Nat) (loaded : ArrayLocal.getAt (state.tasks state.selected).captured slot = some cell) :
    cell ∈ parentCells state := by
  have member := loaded_register_is_an_actual_member _ slot cell loaded
  unfold parentCells
  exact List.mem_flatMap.mpr ⟨state.selected, List.mem_finRange _,
    List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr member))⟩

def published {size : Nat} (state : State size) (cell : Nat) (value : WeakSlots.Value) : State size :=
  { state with cells := state.cells.set cell (some value), objects := acquiredObjects value state.objects }

theorem replacing_parent_preserves_child_payloads {size : Nat} (cfg : Config)
    (state : State size) (cell slot : Nat) (value : WeakSlots.Value) (valid : Valid cfg state)
    (captured : ArrayLocal.getAt (state.tasks state.selected).captured slot = some cell) :
    ∀ child, child ∈ childCells state → CellOwners.lookup (published state cell value).cells child =
      CellOwners.lookup state.cells child := by
  intro child member
  have parent := captured_register_supplies_a_parent_capability state slot cell captured
  have different := MixedLifetimeLaws.writable_parent_capability_excludes_plain_child cfg state valid cell child parent member
  exact CellOwners.lookup_set_elsewhere _ cell child (some value) different

theorem publication_has_exact_old_value_owner_debt {size : Nat} (cfg : Config)
    (state : State size) (cell : Nat) (old value : WeakSlots.Value)
    (loaded : CellOwners.lookup state.cells cell = some old) :
    owners cfg state + WeakSlots.owns cfg.target value = owners cfg (published state cell value) + WeakSlots.owns cfg.target old := by
  have balance := CellOwners.replacing_cell_changes_only_its_value_ownership state.cells cell old (some value) cfg.target loaded
  unfold owners
  simp only [published, CellOwners.entryOwns] at balance ⊢
  omega

theorem publication_preserves_domain {size : Nat} (cfg : Config)
    (state acquired : State size) (slot cell : Nat) (old value : WeakSlots.Value)
    (valid : Valid cfg state)
    (captured : ArrayLocal.getAt (state.tasks state.selected).captured slot = some cell)
    (loaded : CellOwners.lookup state.cells cell = some old)
    (admitted : acquireValue cfg value state = some acquired) : Domain cfg (published state cell value) := by
  have accepted := acquisition_requires_a_live_matching_target cfg state acquired value admitted
  have incoming : (match some value with | some (.strong target) => decide (target = cfg.target) | _ => true) = true := by
    cases value with
    | undef | text _ | weak _ => rfl
    | strong target => exact decide_eq_true accepted.1
  refine ⟨CellArenaLaws.occupied_replacement_preserves_scalar_admission state.cells cell old value _ loaded rfl valid.admitted incoming,
    ?_, valid.separated⟩
  change (childCells state).all (fun child => noStrongPayload (CellOwners.lookup (published state cell value).cells child)) = true
  apply List.all_eq_true.mpr
  intro child member
  rw [replacing_parent_preserves_child_payloads cfg state cell slot value valid captured child member]
  exact List.all_eq_true.mp valid.children child member

theorem captured_write_preserves_full_ownership {size : Nat} (cfg : Config)
    (state after : State size) (slot : Nat) (value : WeakSlots.Value) (valid : Valid cfg state)
    (completed : writeCaptured cfg slot value state = some after) : Valid cfg after := by
  unfold writeCaptured at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨cell, captured, old, loaded, acquired, admitted, completed⟩
  have acquiredState := acquisition_changes_only_the_target_counter cfg state acquired value admitted
  rw [acquiredState] at completed
  change releaseValue cfg old (published state cell value) = some after at completed
  let staged := published state cell value
  have memory : CellArenaLaws.Coherent cfg.keys staged.cells staged.holders :=
    CellArenaLaws.occupied_replacement_keeps_scalar_occupancy cfg.keys state.cells state.holders cell old value valid.occupied loaded
  have counted : ∀ query, OwnershipCounters.get cfg.keys staged.holders query = holders staged query := valid.counted
  have ownerBalance := publication_has_exact_old_value_owner_debt cfg state cell old value loaded
  have acquiredCount := acquired_counter_matches_incoming_strong_occurrence cfg state acquired value admitted
  rw [acquiredState] at acquiredCount
  have objectDebt : OwnershipCounters.get TargetLifetime.encoding staged.objects () = owners cfg staged + WeakSlots.owns cfg.target old := by
    change OwnershipCounters.get TargetLifetime.encoding (acquiredObjects value state.objects) () = _
    rw [acquiredCount, valid.objects]
    exact ownerBalance
  have allowed := acquisition_requires_a_live_matching_target cfg state acquired value admitted
  have live : staged.registry cfg.target = decide (0 < owners cfg staged + WeakSlots.owns cfg.target old) := by
    change state.registry cfg.target = decide (0 < owners cfg staged + WeakSlots.owns cfg.target old)
    rw [← ownerBalance]
    cases value with
    | undef | text _ | weak _ =>
        change state.registry cfg.target = decide (0 < owners cfg state)
        exact valid.live
    | strong target =>
        have alive : state.registry cfg.target = true := by rw [← allowed.1]; exact allowed.2
        have positive : 0 < owners cfg state := of_decide_eq_true (valid.live.symm.trans alive)
        exact alive.trans (decide_eq_true (by omega)).symm
  have core := staged_value_release_restores_boundary cfg staged after old memory counted objectDebt live valid.canonical completed
  have beforeDomain := publication_preserves_domain cfg state acquired slot cell old value valid captured loaded admitted
  have subheap := value_release_is_a_subheap cfg staged after old completed
  have parents : ∀ cell, cell ∈ parentCells after → cell ∈ parentCells staged := by
    intro cell member
    unfold parentCells at member ⊢
    rw [core.2.1] at member
    exact member
  have children : ∀ cell, cell ∈ childCells after → cell ∈ childCells staged := by
    intro child member
    exact retired_canonical_inventory_has_no_new_child_capability staged after core.2.1
      (value_release_only_retires_canonical_inventory cfg staged after old completed) child member
  have domain := cleanup_preserves_domain cfg staged after beforeDomain core.1 subheap parents children
  have unchanged : after.tasks = state.tasks := core.2.1
  refine ⟨core.1.counted, core.1.occupied, core.1.objects, core.1.live, core.1.canonical,
    ?_, ?_, ?_, domain.1, domain.2.1, domain.2.2⟩
  · intro who
    rw [unchanged]
    exact valid.depths who
  · intro who
    rw [unchanged]
    exact valid.views who
  · intro who frame member
    rw [unchanged] at member
    exact valid.frameTargets who frame member


end PerlLocal.MixedLifetimeWrites
