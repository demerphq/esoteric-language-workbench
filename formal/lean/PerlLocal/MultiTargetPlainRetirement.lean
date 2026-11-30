import PerlLocal.MultiTargetSingletonFinish

/-! Total plain canonical cleanup from actual scalar coherence and occurrence
multiplicity. Reuse the reference helper's generic scalar proofs through exact
operation correspondence; no whole-native-runtime admission is required. -/
namespace PerlLocal.MultiTargetPlainRetirement
open MultiTargetFinalization MultiTargetSingleton
set_option autoImplicit false

structure Drain (cfg : Config) (children : List Nat) (before after : State) : Prop where
  actual : MultiTargetCallback.releasePlainMany cfg children before = some after
  coherent : CellArenaLaws.Coherent cfg.keys after.cells after.holders
  holderDelta : ∀ query, OwnershipCounters.get cfg.keys after.holders query + OwnershipCounters.occurrences query children =
    OwnershipCounters.get cfg.keys before.holders query
  payloadOwners : ∀ handle, CellOwners.cellCount handle after.cells = CellOwners.cellCount handle before.cells
  retainedPayload : ∀ query, 0 < OwnershipCounters.get cfg.keys after.holders query →
    CellOwners.lookup after.cells query = CellOwners.lookup before.cells query
  nonstorage : ∃ cells holders, after = { before with cells,holders }

/-- Every occurrence, including duplicates, is supported by an actual cached
holder. Peer/other-target holdings can remain; their payloads survive cleanup. -/
theorem enough_actual_plain_holders_make_the_whole_drain_total
    (cfg : Config) (children : List Nat) (before : State)
    (coherent : CellArenaLaws.Coherent cfg.keys before.cells before.holders)
    (enough : ∀ query, OwnershipCounters.occurrences query children ≤ OwnershipCounters.get cfg.keys before.holders query)
    (plain : ∀ cell, cell ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells cell) = true) :
    ∃ after, Drain cfg children before after := by
  let residual := fun query => OwnershipCounters.get cfg.keys before.holders query - OwnershipCounters.occurrences query children
  have counts : ∀ query, OwnershipCounters.get cfg.keys before.holders query = residual query + OwnershipCounters.occurrences query children := by
    intro query
    have available := enough query
    dsimp only [residual]
    omega
  obtain ⟨referenceAfter,referenceStep⟩ := MixedLifetimeRelease.plain_batch_is_total_for_its_actual_inventory
    (config cfg) children residual (memory cfg before) coherent counts plain
  have projected := plain_child_release_commutes_including_failures cfg children before
  rw [referenceStep] at projected
  obtain ⟨after,actual,same⟩ := Option.map_eq_some_iff.mp projected
  have sameCells := congrArg (fun state : MixedLifetime.State 2 => state.cells) same
  have sameHolders := congrArg (fun state : MixedLifetime.State 2 => state.holders) same
  change after.cells = referenceAfter.cells at sameCells
  change after.holders = referenceAfter.holders at sameHolders
  have safe := MixedLifetimePreservation.plain_batch_preserves_occupancy_counts_and_owners
    (config cfg) children (memory cfg before) referenceAfter coherent referenceStep
  simp only [config,memory] at safe
  rw [← sameCells,← sameHolders] at safe
  refine ⟨after,actual,safe.1,safe.2.1,safe.2.2,?_,
    MultiTargetSingletonFinish.plain_release_preserves_all_nonstorage_state cfg children before after actual⟩
  intro query positive
  have retained := MixedLifetimeRelease.plain_batch_keeps_every_remaining_payload
    (config cfg) children (memory cfg before) referenceAfter query coherent referenceStep
    (by simpa only [config,← sameHolders] using positive)
  simpa only [memory,← sameCells] using retained

/-- A caller can name its actual independent inventory as a proof projection;
no operational census is added to releasePlainMany. -/
theorem actual_independent_holders_remain_after_the_canonical_drain
    (cfg : Config) (children : List Nat) (independent : Nat → Nat) (before after : State)
    (source : ∀ query, OwnershipCounters.get cfg.keys before.holders query =
      independent query + OwnershipCounters.occurrences query children)
    (drained : Drain cfg children before after) :
    ∀ query, OwnershipCounters.get cfg.keys after.holders query = independent query := by
  intro query
  have delta := drained.holderDelta query
  rw [source] at delta
  omega

end PerlLocal.MultiTargetPlainRetirement
