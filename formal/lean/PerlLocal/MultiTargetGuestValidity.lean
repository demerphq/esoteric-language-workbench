import PerlLocal.MultiTargetGuestDomain

/-! Source-composed whole validity for the uninterrupted public default guest
execution. Body suspension boundaries require no future cleanup witness. -/
namespace PerlLocal.MultiTargetGuestValidity
open MultiTargetFinalization MultiTargetSingletonPop MultiTargetSingletonEntryOwnership
open MultiTargetSingletonInitialBody MultiTargetSingletonRetirement
open MultiTargetGuestControl MultiTargetGuestGuards MultiTargetGuestPeers MultiTargetGuestDomain
set_option autoImplicit false

theorem every_actual_guest_phase_preserves_whole_validity_from_original_source
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (lastOwner : CellOwners.cellCount (cfg.handles .first) before.cells = 1)
    (inactive : (before.rows .first).active = none)
    (canonical : (before.rows .first).canonical = some children)
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    MultiTargetInvariant.Valid cfg (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) := by
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have selected := of_decide_eq_true accepted.1.1.1.1.1
  have owned : MultiTargetInvariant.Ownership cfg (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) := by
    by_cases returned : phase = .returned
    · subst phase
      exact MultiTargetSingletonOwnershipClosure.original_ownership_is_restored_for_both_targets_after_actual_retirement cfg who before remaining outgoing entered children drained valid.ownership available removed loaded lastHolder lastOwner canonical actual (cleanup rfl)
    · have prefixOwned := MultiTargetGuestOwnership.original_source_has_whole_ownership_at_each_actual_body_prefix cfg who before remaining outgoing entered phase returned valid.ownership available removed loaded lastHolder lastOwner actual
      cases phase with
      | returned => exact False.elim (returned rfl)
      | entered | registered | observed | cleared => exact prefixOwned
  exact ⟨owned,
    every_actual_guest_phase_preserves_guards_and_capsules cfg who before remaining outgoing entered children drained phase valid available inactive loaded lastHolder plain actual cleanup,
    every_actual_guest_phase_preserves_the_complete_domain cfg who before remaining outgoing entered children drained phase valid owned available removed loaded lastHolder canonical actual cleanup,
    every_actual_guest_phase_preserves_peer_continuations cfg who before remaining outgoing entered children drained phase valid available actual cleanup,
    actual_guest_phases_preserve_scheduler_from_valid_control cfg who before remaining outgoing entered children drained phase valid selected actual cleanup,
    actual_guest_phases_preserve_episode_publication_from_valid_control cfg who before remaining outgoing entered children drained phase valid selected inactive actual cleanup,
    actual_guest_phases_preserve_ticket_history_from_valid_control cfg who before remaining outgoing entered children drained phase valid selected actual cleanup⟩

structure Execution (cfg : Config) (who : Fin 2) (before : State)
    (remaining : List (Option Nat)) (outgoing : Nat) (children : List Nat) (entered drained : State) : Prop where
  entry : FreshPublicEntry cfg who before remaining outgoing entered
  registration : MultiTargetCallback.start cfg who entered = some (registered (releasePrefix cfg who remaining outgoing before) entered)
  observation : MultiTargetCallback.tick cfg who (registered (releasePrefix cfg who remaining outgoing before) entered) =
    some (observed (releasePrefix cfg who remaining outgoing before) entered)
  clearing : MultiTargetCallback.tick cfg who (observed (releasePrefix cfg who remaining outgoing before) entered) =
    some (cleared cfg (releasePrefix cfg who remaining outgoing before) entered)
  cleanup : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained
  finish : MultiTargetCallback.tick cfg who (cleared cfg (releasePrefix cfg who remaining outgoing before) entered) =
    some (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained)
  boundaries : ∀ phase, MultiTargetInvariant.Valid cfg (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase)

/-- Original Valid plus the actual supported final removal derives successful
execution AND whole validity of every boundary. No endpoint certificate or
successful future helper is an admission premise. -/
theorem valid_public_default_guest_execution_preserves_all_boundaries
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (children : List Nat)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (lastOwner : CellOwners.cellCount (cfg.handles .first) before.cells = 1)
    (inactive : (before.rows .first).active = none)
    (canonical : (before.rows .first).canonical = some children) :
    ∃ entered drained, Execution cfg who before remaining outgoing children entered drained := by
  have domain := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at domain
  have firstPlain := List.all_eq_true.mp domain.1.1.1.2 .first List.mem_cons_self
  rw [canonical] at firstPlain
  have plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true :=
    List.all_eq_true.mp firstPlain
  obtain ⟨entered,drained,entry,registration,observation,clearing,cleanup,finish,_counts⟩ :=
    original_public_source_runs_through_actual_finish_and_guest_return cfg who before remaining outgoing children valid.ownership available removed loaded lastHolder lastOwner inactive canonical plain
  have decomposition := public_final_holder_and_owner_pop_is_actual_entry cfg who before remaining outgoing available removed loaded
    ((valid.ownership.counted outgoing).trans lastHolder) ((valid.ownership.objects .first).trans lastOwner) inactive
  have actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered := decomposition.symm.trans entry.actual
  refine ⟨entered,drained,entry,registration,observation,clearing,cleanup,finish,?_⟩
  intro phase
  exact every_actual_guest_phase_preserves_whole_validity_from_original_source cfg who before remaining outgoing entered children drained phase valid available removed loaded lastHolder lastOwner inactive canonical plain actual (fun _returned => cleanup)

end PerlLocal.MultiTargetGuestValidity
