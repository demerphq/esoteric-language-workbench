import PerlLocal.MultiTargetPlainRetirement
import PerlLocal.MultiTargetSingletonInitialBody

/-! Canonical cleanup facts drawn from the original heap, not a valid endpoint.
Every canonical occurrence is counted, including aliases held elsewhere. -/
namespace PerlLocal.MultiTargetCanonicalSource
open MultiTargetFinalization MultiTargetSingletonEntryOwnership MultiTargetSingletonInitialBody
set_option autoImplicit false

theorem original_canonical_roots_supply_every_child_occurrence
    (cfg : Config) (before : State) (children : List Nat)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (canonical : (before.rows .first).canonical = some children) :
    ∀ query, OwnershipCounters.occurrences query children ≤ OwnershipCounters.get cfg.keys before.holders query := by
  intro query
  rw [owned.counted]
  simp only [roots,List.flatMap_cons,List.flatMap_nil,canonical,Option.getD_some,List.append_nil,
    CounterRelease.occurrences_append]
  omega

/-- Plain canonical cells existed before allocation and cannot be the outgoing
strong scalar. Neither may alias the later append index. -/
theorem original_plain_children_are_inside_and_disjoint_from_both_released_scalars
    (cfg : Config) (before : State) (children : List Nat) (outgoing : Nat)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true) :
    ∀ child, child ∈ children → child < before.cells.length ∧ child ≠ outgoing ∧ child ≠ before.cells.length := by
  intro child member
  have admitted := plain child member
  have inside : child < before.cells.length := by
    cases actual : CellOwners.lookup before.cells child with
    | none => rw [actual] at admitted; cases admitted
    | some value => exact CellOwners.occupied_location_is_within_table _ _ _ actual
  refine ⟨inside,?_,by omega⟩
  intro same
  subst child
  rw [loaded] at admitted
  cases admitted

theorem erasing_another_scalar_preserves_its_cached_count
    (keys : OwnershipCounters.Encoding Nat) (holders : OwnershipCounters.Table) (location query : Nat)
    (different : location ≠ query) :
    OwnershipCounters.get keys (Views.erase holders (keys.key location)) query = OwnershipCounters.get keys holders query := by
  have encoded : keys.key location ≠ keys.key query := fun same => different (keys.injective same)
  simp only [OwnershipCounters.get,Views.erasing_keeps_other_lookup _ _ _ encoded]

theorem replacing_another_scalar_count_preserves_its_cached_count
    (keys : OwnershipCounters.Encoding Nat) (holders : OwnershipCounters.Table) (location query count : Nat)
    (different : location ≠ query) :
    OwnershipCounters.get keys (Views.put holders (keys.key location) count) query = OwnershipCounters.get keys holders query := by
  have encoded : keys.key location ≠ keys.key query := fun same => different (keys.injective same)
  simp only [OwnershipCounters.get,Views.get_put_elsewhere _ _ _ _ encoded]

/-- Entry, observation and clear alter no canonical child's cached holdings.
Its peer/other-target occurrences remain available for the later plan. -/
theorem original_canonical_child_counts_survive_the_default_body
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true) :
    ∀ child, child ∈ children →
      OwnershipCounters.get cfg.keys (cleared cfg (releasePrefix cfg who remaining outgoing before) entered).holders child =
        OwnershipCounters.get cfg.keys before.holders child := by
  intro child member
  have disjoint := original_plain_children_are_inside_and_disjoint_from_both_released_scalars cfg before children outgoing loaded plain child member
  have frontier : (releasePrefix cfg who remaining outgoing before).cells.length = before.cells.length := List.length_set
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules
    cfg .first .guest _ entered actual
  change OwnershipCounters.get cfg.keys (Views.put entered.holders (cfg.keys.key (releasePrefix cfg who remaining outgoing before).cells.length) 1) child = _
  rw [frontier,replacing_another_scalar_count_preserves_its_cached_count _ _ _ _ _ (Ne.symm disjoint.2.2),footprint.holders]
  rw [frontier,ite_eq_right disjoint.2.2,Nat.add_zero]
  change OwnershipCounters.get cfg.keys (Views.erase before.holders (cfg.keys.key outgoing)) child = _
  exact erasing_another_scalar_preserves_its_cached_count _ _ _ _ (Ne.symm disjoint.2.1)

end PerlLocal.MultiTargetCanonicalSource
