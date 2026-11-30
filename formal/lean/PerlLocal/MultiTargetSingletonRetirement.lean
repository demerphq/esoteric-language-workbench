import PerlLocal.MultiTargetCanonicalSource

/-! Actual final invocation release and retirement composition for the default
uninterrupted callback. The shared heap remains current; helpers describe real
instruction prefixes, never a saved runtime heap in a capsule. -/
namespace PerlLocal.MultiTargetSingletonRetirement
open MultiTargetFinalization MultiTargetSingletonPop MultiTargetSingletonEntryOwnership MultiTargetSingletonInitialBody MultiTargetCanonicalSource
set_option autoImplicit false

/-- Actual scalar/object detachment prefix used inside finish. The episode
stays active until canonical cleanup and the saved guest return complete. -/
def invocationPrefix (cfg : Config) (source entered : State) : State :=
  let current := cleared cfg source entered
  { MultiTargetCallback.setCapsule current source.selected
      { clearedCap source with control := { (clearedCap source).control with invocation := none } } with
    cells := current.cells.set source.cells.length none
    holders := Views.erase current.holders (cfg.keys.key source.cells.length)
    owners := Views.erase current.owners (targetKeys.key .first) }

theorem actual_default_finish_releases_the_final_invocation_scalar
    (cfg : Config) (source entered : State)
    (coherent : CellArenaLaws.Coherent cfg.keys source.cells source.holders)
    (actual : beginEpisode cfg .first .guest source = some entered)
    (zero : OwnershipCounters.get targetKeys source.owners .first = 0) :
    dropCell cfg .guest source.cells.length
      (MultiTargetCallback.setCapsule (cleared cfg source entered) source.selected
        { clearedCap source with control := { (clearedCap source).control with invocation := none } }) =
      some (invocationPrefix cfg source entered) := by
  have body := uninterrupted_default_body_keeps_argument_identity_and_roots cfg source entered coherent actual
  have scalarOne := (actual_default_clear_derives_its_single_remaining_holder cfg source entered coherent actual).2
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules
    cfg .first .guest source entered actual
  have objectOne : OwnershipCounters.get targetKeys (cleared cfg source entered).owners .first = 1 := by
    change OwnershipCounters.get targetKeys entered.owners .first = 1
    rw [footprint.owners,zero]
    rfl
  have scalarRelease : OwnershipCounters.release cfg.keys (cleared cfg source entered).holders source.cells.length =
      some (Views.erase (cleared cfg source entered).holders (cfg.keys.key source.cells.length),true) := by
    simp only [OwnershipCounters.release,scalarOne]
  have objectRelease : OwnershipCounters.release targetKeys (cleared cfg source entered).owners .first =
      some (Views.erase (cleared cfg source entered).owners (targetKeys.key .first),true) := by
    simp only [OwnershipCounters.release,objectOne]
  simp only [dropCell,MultiTargetCallback.setCapsule,setTask,CellArenaLaws.kernel,HolderDetach.release,
    scalarRelease,body.2.2.1,Bind.bind,Option.bind_some,Option.map_some,↓reduceIte,dispatch,
    ReferentDispatch.release,admitted_full_handles_resolve_to_their_own_target_rows,objectRelease,
    body.2.2.2.2.1,Option.isSome_some,↓reduceIte,Option.bind_some,invocationPrefix]

theorem actual_invocation_release_preserves_scalar_coherence_and_erases_its_count
    (cfg : Config) (source entered : State)
    (coherent : CellArenaLaws.Coherent cfg.keys source.cells source.holders)
    (actual : beginEpisode cfg .first .guest source = some entered) :
    CellArenaLaws.Coherent cfg.keys (invocationPrefix cfg source entered).cells (invocationPrefix cfg source entered).holders ∧
    OwnershipCounters.get cfg.keys (invocationPrefix cfg source entered).holders source.cells.length = 0 ∧
    CellOwners.lookup (invocationPrefix cfg source entered).cells source.cells.length = none := by
  have body := uninterrupted_default_body_keeps_argument_identity_and_roots cfg source entered coherent actual
  have scalarOne := (actual_default_clear_derives_its_single_remaining_holder cfg source entered coherent actual).2
  have valid := actual_default_clear_keeps_complete_scalar_coherence cfg source entered coherent actual
  have scalarRelease : OwnershipCounters.release cfg.keys (cleared cfg source entered).holders source.cells.length =
      some (Views.erase (cleared cfg source entered).holders (cfg.keys.key source.cells.length),true) := by
    simp only [OwnershipCounters.release,scalarOne]
  have detached := HolderDetach.final_release_returns_actual_contents_after_tombstoning cfg.keys
    (cleared cfg source entered).holders (Views.erase (cleared cfg source entered).holders (cfg.keys.key source.cells.length))
    source.cells.length (cleared cfg source entered).cells CellOwners.lookup
    (fun cells location => cells.set location none) (.strong (cfg.handles .first)) scalarRelease body.2.2.1
  refine ⟨CellArenaLaws.successful_release_preserves_occupancy cfg.keys _ _ _ _ valid detached,?_,?_⟩
  · change OwnershipCounters.get cfg.keys (Views.erase (cleared cfg source entered).holders (cfg.keys.key source.cells.length)) source.cells.length = 0
    simp only [OwnershipCounters.get,Views.erased_key_falls_through,Option.getD_none]
  · change CellOwners.lookup ((cleared cfg source entered).cells.set source.cells.length none) source.cells.length = none
    exact CellOwners.lookup_set_here _ _ _ (CellOwners.occupied_location_is_within_table _ _ _ body.2.2.1)

/-- Both temporary invocation acquisitions and releases cancel. For EVERY
scalar, only the original popped occurrence has been consumed at this prefix. -/
theorem invocation_prefix_has_the_original_source_holder_delta
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State)
    (coherent : CellArenaLaws.Coherent cfg.keys before.cells before.holders)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (scalarOne : OwnershipCounters.get cfg.keys before.holders outgoing = 1)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered) :
    ∀ query, OwnershipCounters.get cfg.keys (invocationPrefix cfg (releasePrefix cfg who remaining outgoing before) entered).holders query +
      (if query = outgoing then 1 else 0) = OwnershipCounters.get cfg.keys before.holders query := by
  let source := releasePrefix cfg who remaining outgoing before
  have sourcePhase := real_last_holder_release_prefix_keeps_a_coherent_arena cfg who before remaining outgoing coherent loaded scalarOne
  have freshTwo := (actual_entry_derives_two_holders_for_its_fresh_invocation cfg .first .guest source entered sourcePhase.1 actual).1
  have clearOne := (actual_default_clear_derives_its_single_remaining_holder cfg source entered sourcePhase.1 actual).2
  have popped : OwnershipCounters.release cfg.keys before.holders outgoing =
      some (Views.erase before.holders (cfg.keys.key outgoing),true) := by
    simp only [OwnershipCounters.release,scalarOne]
  have argument : OwnershipCounters.release cfg.keys entered.holders source.cells.length =
      some (Views.put entered.holders (cfg.keys.key source.cells.length) 1,false) := by
    simp only [OwnershipCounters.release,freshTwo]
  have invocation : OwnershipCounters.release cfg.keys (cleared cfg source entered).holders source.cells.length =
      some (Views.erase (cleared cfg source entered).holders (cfg.keys.key source.cells.length),true) := by
    simp only [OwnershipCounters.release,clearOne]
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules
    cfg .first .guest source entered actual
  intro query
  have poppedDelta := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys before.holders _ outgoing true popped).2.1 query
  have argumentDelta := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys entered.holders _ source.cells.length false argument).2.1 query
  have invocationDelta := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys (cleared cfg source entered).holders _ source.cells.length true invocation).2.1 query
  have entryDelta := footprint.holders query
  change OwnershipCounters.get cfg.keys source.holders query + (if query = outgoing then 1 else 0) = OwnershipCounters.get cfg.keys before.holders query at poppedDelta
  change OwnershipCounters.get cfg.keys (cleared cfg source entered).holders query + (if query = source.cells.length then 1 else 0) = OwnershipCounters.get cfg.keys entered.holders query at argumentDelta
  change OwnershipCounters.get cfg.keys (invocationPrefix cfg source entered).holders query + (if query = source.cells.length then 1 else 0) = OwnershipCounters.get cfg.keys (cleared cfg source entered).holders query at invocationDelta
  change OwnershipCounters.get cfg.keys (invocationPrefix cfg source entered).holders query + (if query = outgoing then 1 else 0) = _
  by_cases fresh : query = source.cells.length
  · simp only [if_pos fresh] at entryDelta argumentDelta invocationDelta
    omega
  · simp only [if_neg fresh] at entryDelta argumentDelta invocationDelta
    omega

/-- Canonical stored payloads are unchanged by the two scalar detachments.
Weak references remain stored weak handles; observation is a later registry read. -/
theorem original_plain_canonical_payloads_survive_both_scalar_detachments
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true) :
    ∀ child, child ∈ children →
      CellOwners.lookup (invocationPrefix cfg (releasePrefix cfg who remaining outgoing before) entered).cells child =
        CellOwners.lookup before.cells child := by
  intro child member
  have disjoint := original_plain_children_are_inside_and_disjoint_from_both_released_scalars cfg before children outgoing loaded plain child member
  have frontier : (releasePrefix cfg who remaining outgoing before).cells.length = before.cells.length := List.length_set
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules
    cfg .first .guest _ entered actual
  change CellOwners.lookup (entered.cells.set (releasePrefix cfg who remaining outgoing before).cells.length none) child = _
  rw [frontier,CellOwners.lookup_set_elsewhere _ _ _ _ (Ne.symm disjoint.2.2),footprint.arena,
    CellOwners.lookup_append_new_cell,frontier,ite_eq_right disjoint.2.2]
  change CellOwners.lookup (before.cells.set outgoing none) child = _
  exact CellOwners.lookup_set_elsewhere _ _ _ _ (Ne.symm disjoint.2.1)

/-- The real canonical list is moved out of its row before its occurrences are
released. Its pending list is an actual cleanup parameter, not a ghost owner. -/
def canonicalInput (cfg : Config) (source entered : State) : State :=
  let current := invocationPrefix cfg source entered
  setRow current .first { current.rows .first with canonical := none }

/-- Original ownership and plain canonical contents make the actual pending
plan drain total. No post-body inventory or endpoint validity is assumed. -/
theorem original_ownership_supplies_total_canonical_drain_after_invocation
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (canonical : (before.rows .first).canonical = some children)
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered) :
    ∃ after, MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) after ∧
      (∀ query, OwnershipCounters.get cfg.keys after.holders query + OwnershipCounters.occurrences query children +
        (if query = outgoing then 1 else 0) = OwnershipCounters.get cfg.keys before.holders query) := by
  have scalarOne := (owned.counted outgoing).trans lastHolder
  have sourcePhase := real_last_holder_release_prefix_keeps_a_coherent_arena cfg who before remaining outgoing owned.occupied loaded scalarOne
  have released := actual_invocation_release_preserves_scalar_coherence_and_erases_its_count cfg _ entered sourcePhase.1 actual
  have delta := invocation_prefix_has_the_original_source_holder_delta cfg who before remaining outgoing entered owned.occupied loaded scalarOne actual
  have sourceSupport := original_canonical_roots_supply_every_child_occurrence cfg before children owned canonical
  have enough : ∀ query, OwnershipCounters.occurrences query children ≤
      OwnershipCounters.get cfg.keys (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered).holders query := by
    intro query
    change OwnershipCounters.occurrences query children ≤ OwnershipCounters.get cfg.keys (invocationPrefix cfg (releasePrefix cfg who remaining outgoing before) entered).holders query
    by_cases positive : 0 < OwnershipCounters.occurrences query children
    · have member := OwnershipCounters.positive_occurrences_witness_membership query children positive
      have disjoint := original_plain_children_are_inside_and_disjoint_from_both_released_scalars cfg before children outgoing loaded plain query member
      have actualDelta := delta query
      simp only [if_neg disjoint.2.1,Nat.add_zero] at actualDelta
      rw [actualDelta]
      exact sourceSupport query
    · have zero : OwnershipCounters.occurrences query children = 0 := by omega
      rw [zero]
      omega
  have currentPlain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload
      (CellOwners.lookup (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered).cells child) = true := by
    intro child member
    change MixedLifetime.noStrongPayload (CellOwners.lookup (invocationPrefix cfg (releasePrefix cfg who remaining outgoing before) entered).cells child) = true
    rw [original_plain_canonical_payloads_survive_both_scalar_detachments cfg who before remaining outgoing entered children actual loaded plain child member]
    exact plain child member
  obtain ⟨after,drained⟩ := MultiTargetPlainRetirement.enough_actual_plain_holders_make_the_whole_drain_total cfg children
    (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) released.1 enough currentPlain
  refine ⟨after,drained,?_⟩
  intro query
  have batch := drained.holderDelta query
  have initial := delta query
  change OwnershipCounters.get cfg.keys after.holders query + OwnershipCounters.occurrences query children =
    OwnershipCounters.get cfg.keys (invocationPrefix cfg (releasePrefix cfg who remaining outgoing before) entered).holders query at batch
  omega

theorem actual_entry_keeps_every_canonical_and_liveness_field
    (cfg : Config) (source entered : State)
    (actual : beginEpisode cfg .first .guest source = some entered) :
    ∀ target, (entered.rows target).canonical = (source.rows target).canonical ∧
      (entered.rows target).live = (source.rows target).live := by
  unfold beginEpisode at actual
  split at actual
  · cases actual
  · simp only [Bind.bind,Option.bind_eq_some_iff] at actual
    obtain ⟨allocated,allocation,actual⟩ := actual
    have same := MultiTargetFinalizationLaws.a_successful_strong_allocation_has_one_current_arena_and_keyed_owner_delta cfg .first source allocated allocation
    subst allocated
    cases actual
    intro target
    cases target <;> simp only [setTask,setRow,reduceCtorEq,↓reduceIte,and_self]

def retireAndReturn (source : State) (drained : State) : State :=
  let retired := setRow drained .first { drained.rows .first with live := false,active := none }
  let returned := setTask retired source.selected { retired.tasks source.selected with callback := none }
  { returned with returned := drained.returned ++ [(.first,source.nextTicket,source.selected)] }

/-- Actual finish consumes its invocation, moves the actual canonical list
into cleanup, and dispatches its saved guest return. -/
theorem actual_finish_uses_the_actual_invocation_and_canonical_plan
    (cfg : Config) (source entered : State) (children : List Nat)
    (coherent : CellArenaLaws.Coherent cfg.keys source.cells source.holders)
    (actual : beginEpisode cfg .first .guest source = some entered)
    (zero : OwnershipCounters.get targetKeys source.owners .first = 0)
    (canonical : (source.rows .first).canonical = some children) :
    MultiTargetCallback.finish cfg source.selected (cleared cfg source entered) =
      (MultiTargetCallback.releasePlainMany cfg children (canonicalInput cfg source entered)).bind (fun drained =>
        MultiTargetCallback.completeReturn cfg source.selected (clearedCap source)
          (setTask (setRow drained .first { drained.rows .first with live := false,active := none }) source.selected
            { drained.tasks source.selected with callback := none })) := by
  have body := uninterrupted_default_body_keeps_argument_identity_and_roots cfg source entered coherent actual
  have entryFacts := actual_entry_supplies_the_readonly_argument_and_association cfg source entered actual
  have associated : MultiTargetCallback.associated cfg (cleared cfg source entered) source.selected (clearedCap source) = true := by
    change MultiTargetCallback.associated cfg entered source.selected (entryCapsule .first .guest source) = true
    exact entryFacts.2.1
  have selected : (cleared cfg source entered).selected = source.selected := entryFacts.2.2
  have invocation := actual_default_finish_releases_the_final_invocation_scalar cfg source entered coherent actual zero
  have noOwners : OwnershipCounters.get targetKeys (invocationPrefix cfg source entered).owners .first = 0 := by
    simp only [invocationPrefix,OwnershipCounters.get,Views.erased_key_falls_through,Option.getD_none]
  have canonicalNow : ((invocationPrefix cfg source entered).rows .first).canonical = some children :=
    ((actual_entry_keeps_every_canonical_and_liveness_field cfg source entered actual) .first).1.trans canonical
  simp only [MultiTargetCallback.finish,body.2.2.2.2.2.1,associated,selected,Bind.bind,Option.bind_some]
  simp only [clearedCap,observedCap,registeredCap,entryCapsule,and_self,decide_true,
    Bool.not_false,Bool.true_and,↓reduceIte,Option.bind_some]
  simp only [clearedCap,observedCap,registeredCap,entryCapsule] at invocation
  rw [invocation]
  simp only [Option.bind_some,noOwners,↓reduceIte,canonicalNow,Bind.bind,Option.bind_some,
    Option.bind_assoc,canonicalInput,clearedCap,observedCap,registeredCap,entryCapsule]
  rfl

theorem actual_guest_return_consumes_control_and_records_the_real_ticket
    (cfg : Config) (source drained : State)
    (peer : (drained.tasks source.selected).peerWork = none) :
    MultiTargetCallback.completeReturn cfg source.selected (clearedCap source)
      (setTask (setRow drained .first { drained.rows .first with live := false,active := none }) source.selected
        { drained.tasks source.selected with callback := none }) = some (retireAndReturn source drained) := by
  simp only [MultiTargetCallback.completeReturn,clearedCap,observedCap,registeredCap,entryCapsule,
    setTask,setRow,↓reduceIte,Option.isSome_none,Bool.false_or,Bool.false_eq_true,peer,Option.isNone_none,retireAndReturn]

theorem actual_cleared_tick_executes_its_finish_once
    (cfg : Config) (source entered : State)
    (coherent : CellArenaLaws.Coherent cfg.keys source.cells source.holders)
    (actual : beginEpisode cfg .first .guest source = some entered) :
    MultiTargetCallback.tick cfg source.selected (cleared cfg source entered) =
      MultiTargetCallback.finish cfg source.selected (cleared cfg source entered) := by
  have body := uninterrupted_default_body_keeps_argument_identity_and_roots cfg source entered coherent actual
  have entryFacts := actual_entry_supplies_the_readonly_argument_and_association cfg source entered actual
  have associated : MultiTargetCallback.associated cfg (cleared cfg source entered) source.selected (clearedCap source) = true := by
    change MultiTargetCallback.associated cfg entered source.selected (entryCapsule .first .guest source) = true
    exact entryFacts.2.1
  have selected : (cleared cfg source entered).selected = source.selected := entryFacts.2.2
  simp only [MultiTargetCallback.tick,body.2.2.2.2.2.1,associated,selected,Bind.bind,Option.bind_some,
    decide_true,Bool.true_and]
  simp only [clearedCap,observedCap,registeredCap,entryCapsule,Bool.not_false,↓reduceIte,Bool.true_and]

/-- The complete finish is now an actual supported transition, not just a
successful helper result. The saved guest continuation is consumed exactly once. -/
theorem original_public_source_runs_through_actual_finish_and_guest_return
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (children : List Nat)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (lastOwner : CellOwners.cellCount (cfg.handles .first) before.cells = 1)
    (inactive : (before.rows .first).active = none)
    (canonical : (before.rows .first).canonical = some children)
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true) :
    ∃ entered drained,
      FreshPublicEntry cfg who before remaining outgoing entered ∧
      MultiTargetCallback.start cfg who entered = some (registered (releasePrefix cfg who remaining outgoing before) entered) ∧
      MultiTargetCallback.tick cfg who (registered (releasePrefix cfg who remaining outgoing before) entered) =
        some (observed (releasePrefix cfg who remaining outgoing before) entered) ∧
      MultiTargetCallback.tick cfg who (observed (releasePrefix cfg who remaining outgoing before) entered) =
        some (cleared cfg (releasePrefix cfg who remaining outgoing before) entered) ∧
      MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained ∧
      MultiTargetCallback.tick cfg who (cleared cfg (releasePrefix cfg who remaining outgoing before) entered) =
        some (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained) ∧
      (∀ query, OwnershipCounters.get cfg.keys (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).holders query +
        OwnershipCounters.occurrences query children + (if query = outgoing then 1 else 0) =
          OwnershipCounters.get cfg.keys before.holders query) := by
  obtain ⟨entered,published⟩ := owned_public_last_release_derives_the_fresh_entry cfg who before remaining outgoing owned available removed loaded lastHolder lastOwner inactive
  have scalarOne := (owned.counted outgoing).trans lastHolder
  have objectOne := (owned.objects .first).trans lastOwner
  have decomposition := public_final_holder_and_owner_pop_is_actual_entry cfg who before remaining outgoing available removed loaded scalarOne objectOne inactive
  have actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered := decomposition.symm.trans published.actual
  have sourcePhase := real_last_holder_release_prefix_keeps_a_coherent_arena cfg who before remaining outgoing owned.occupied loaded scalarOne
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨⟨⟨selected,idle⟩,peer⟩,_queue⟩,_aliases⟩,_outer⟩ := accepted
  have selected := of_decide_eq_true selected
  have peer := Option.isNone_iff_eq_none.mp peer
  have sourceSelected : (releasePrefix cfg who remaining outgoing before).selected = who := selected
  have ownerZero : OwnershipCounters.get targetKeys (releasePrefix cfg who remaining outgoing before).owners .first = 0 := by
    simp only [releasePrefix,OwnershipCounters.get,Views.erased_key_falls_through,Option.getD_none]
  have canonicalSource : ((releasePrefix cfg who remaining outgoing before).rows .first).canonical = some children := canonical
  obtain ⟨drained,cleanup,counts⟩ := original_ownership_supplies_total_canonical_drain_after_invocation cfg who before remaining outgoing entered children owned loaded lastHolder canonical plain actual
  have actualFinish := actual_finish_uses_the_actual_invocation_and_canonical_plan cfg _ entered children sourcePhase.1 actual ownerZero canonicalSource
  rw [cleanup.actual,Option.bind_some] at actualFinish
  have peerCurrent : ((canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered).tasks who).peerWork = none := by
    have preserved := published.footprint.selectedPeerWork
    simp only [releasePrefix,debtInput,setTask,selected,↓reduceIte,peer] at preserved
    simpa only [canonicalInput,invocationPrefix,cleared,clearStage,observed,registered,
      MultiTargetCallback.setCapsule,setTask,setRow,sourceSelected,↓reduceIte] using preserved
  have peerAfter : (drained.tasks (releasePrefix cfg who remaining outgoing before).selected).peerWork = none := by
    obtain ⟨cells,holders,same⟩ := cleanup.nonstorage
    simpa only [same,sourceSelected] using peerCurrent
  rw [actual_guest_return_consumes_control_and_records_the_real_ticket cfg _ drained peerAfter] at actualFinish
  have tick := actual_cleared_tick_executes_its_finish_once cfg _ entered sourcePhase.1 actual
  rw [actualFinish,sourceSelected] at tick
  have registeredStep := actual_entry_registers_the_default_callback cfg _ entered actual
  have observedStep := actual_registered_callback_observes_its_fresh_argument cfg _ entered actual
  have clearedStep := (actual_default_clear_derives_its_single_remaining_holder cfg _ entered sourcePhase.1 actual).1
  rw [sourceSelected] at registeredStep observedStep clearedStep
  refine ⟨entered,drained,published,registeredStep,observedStep,clearedStep,cleanup,tick,?_⟩
  intro query
  exact counts query

/-- Terminal fields come from the actual drained state and guest return.
The argument observer remains allocated metadata but its scalar has expired. -/
theorem actual_retirement_has_no_callback_and_an_expired_argument_observer
    (cfg : Config) (source entered : State) (children : List Nat) (drained : State)
    (cleanup : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg source entered) drained) :
    CellArenaLaws.Coherent cfg.keys (retireAndReturn source drained).cells (retireAndReturn source drained).holders ∧
    ((retireAndReturn source drained).rows .first).live = false ∧
    ((retireAndReturn source drained).rows .first).canonical = none ∧
    ((retireAndReturn source drained).rows .first).active = none ∧
    ((retireAndReturn source drained).tasks source.selected).callback = none ∧
    ((retireAndReturn source drained).tasks source.selected).argumentObserver = some source.cells.length ∧
    OwnershipCounters.get cfg.keys (retireAndReturn source drained).holders source.cells.length = 0 ∧
    CellOwners.lookup (retireAndReturn source drained).cells source.cells.length = none ∧
    observedArgumentAlive (retireAndReturn source drained) source.selected = false ∧
    OwnershipCounters.get targetKeys (retireAndReturn source drained).owners .first = 0 ∧
    (retireAndReturn source drained).events = entered.events := by
  have zero : OwnershipCounters.get cfg.keys (canonicalInput cfg source entered).holders source.cells.length = 0 := by
    simp only [canonicalInput,invocationPrefix,setRow,OwnershipCounters.get,Views.erased_key_falls_through,Option.getD_none]
  have count := cleanup.holderDelta source.cells.length
  rw [zero] at count
  have expired : OwnershipCounters.get cfg.keys drained.holders source.cells.length = 0 := by omega
  have occupied := cleanup.coherent source.cells.length
  rw [expired] at occupied
  have absent : CellOwners.lookup drained.cells source.cells.length = none := by
    cases loaded : CellOwners.lookup drained.cells source.cells.length with
    | none => rfl
    | some value => rw [loaded] at occupied; cases occupied
  have frame := cleanup.nonstorage
  obtain ⟨cells,holders,same⟩ := frame
  refine ⟨cleanup.coherent,?_,?_,?_,?_,?_,expired,absent,?_,?_,?_⟩
  · simp only [retireAndReturn,setRow,setTask,↓reduceIte]
  · simp only [retireAndReturn,same,canonicalInput,setRow,setTask,↓reduceIte]
  · simp only [retireAndReturn,setRow,setTask,↓reduceIte]
  · simp only [retireAndReturn,setTask,↓reduceIte]
  · simp only [retireAndReturn,same,canonicalInput,invocationPrefix,cleared,clearStage,observed,registered,
      MultiTargetCallback.setCapsule,setRow,setTask,↓reduceIte]
  · have observer : ((retireAndReturn source drained).tasks source.selected).argumentObserver = some source.cells.length := by
      simp only [retireAndReturn,same,canonicalInput,invocationPrefix,cleared,clearStage,observed,registered,
        MultiTargetCallback.setCapsule,setRow,setTask,↓reduceIte]
    simp only [observedArgumentAlive,observer]
    change (CellOwners.lookup drained.cells source.cells.length).isSome = false
    rw [absent]
    rfl
  · simp only [retireAndReturn,same,canonicalInput,invocationPrefix,setRow,setTask,OwnershipCounters.get,
      Views.erased_key_falls_through,Option.getD_none]
  · change drained.events = entered.events
    rw [same]
    rfl

/-- No real strong first-target payload remains after final invocation removal;
plain canonical cleanup cannot silently reintroduce or retire another owner. -/
theorem actual_last_payload_owner_is_gone_after_retirement
    (cfg : Config) (source entered : State) (children : List Nat) (drained : State)
    (actual : beginEpisode cfg .first .guest source = some entered)
    (one : CellOwners.cellCount (cfg.handles .first) entered.cells = 1)
    (cleanup : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg source entered) drained) :
    CellOwners.cellCount (cfg.handles .first) (retireAndReturn source drained).cells = 0 := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest source entered actual
  have loaded : CellOwners.lookup entered.cells source.cells.length = some (.strong (cfg.handles .first)) := by
    rw [footprint.arena,CellOwners.lookup_append_new_cell]
    simp only [↓reduceIte]
  have balance := CellOwners.replacing_cell_changes_only_its_value_ownership entered.cells source.cells.length
    (.strong (cfg.handles .first)) none (cfg.handles .first) loaded
  simp only [one,CellOwners.entryOwns,WeakSlots.owns,↓reduceIte] at balance
  have noOwners : CellOwners.cellCount (cfg.handles .first) (canonicalInput cfg source entered).cells = 0 := by
    change CellOwners.cellCount (cfg.handles .first) (entered.cells.set source.cells.length none) = 0
    omega
  change CellOwners.cellCount (cfg.handles .first) drained.cells = 0
  rw [cleanup.payloadOwners,noOwners]

theorem every_other_original_scalar_keeps_its_payload_through_both_detachments
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (query : Nat)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (notOutgoing : query ≠ outgoing) (notFresh : query ≠ before.cells.length) :
    CellOwners.lookup (invocationPrefix cfg (releasePrefix cfg who remaining outgoing before) entered).cells query =
      CellOwners.lookup before.cells query := by
  have frontier : (releasePrefix cfg who remaining outgoing before).cells.length = before.cells.length := List.length_set
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest _ entered actual
  change CellOwners.lookup (entered.cells.set (releasePrefix cfg who remaining outgoing before).cells.length none) query = _
  rw [frontier,CellOwners.lookup_set_elsewhere _ _ _ _ (Ne.symm notFresh),footprint.arena,
    CellOwners.lookup_append_new_cell,frontier,ite_eq_right notFresh]
  exact CellOwners.lookup_set_elsewhere _ _ _ _ (Ne.symm notOutgoing)

/-- Independent retained cells keep their STORED payload, including weak
handles. This conclusion comes from original ownership and real releases. -/
theorem every_retained_original_scalar_keeps_its_stored_payload_after_retirement
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    ∀ query, 0 < OwnershipCounters.get cfg.keys (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).holders query →
      CellOwners.lookup (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).cells query =
        CellOwners.lookup before.cells query := by
  have scalarOne := (owned.counted outgoing).trans lastHolder
  have initialDelta := invocation_prefix_has_the_original_source_holder_delta cfg who before remaining outgoing entered owned.occupied loaded scalarOne actual
  have freshZero := coherent_arena_has_zero_holders_at_its_append_frontier cfg.keys before.cells before.holders owned.occupied
  intro query positive
  change 0 < OwnershipCounters.get cfg.keys drained.holders query at positive
  have delta := cleanup.holderDelta query
  have initial := initialDelta query
  change OwnershipCounters.get cfg.keys drained.holders query + OwnershipCounters.occurrences query children =
    OwnershipCounters.get cfg.keys (invocationPrefix cfg (releasePrefix cfg who remaining outgoing before) entered).holders query at delta
  have notOutgoing : query ≠ outgoing := by
    intro same
    subst query
    rw [scalarOne] at initial
    simp only [↓reduceIte] at initial
    omega
  have notFresh : query ≠ before.cells.length := by
    intro same
    subst query
    rw [freshZero] at initial
    omega
  have retained := cleanup.retainedPayload query positive
  change CellOwners.lookup drained.cells query = CellOwners.lookup (invocationPrefix cfg (releasePrefix cfg who remaining outgoing before) entered).cells query at retained
  exact retained.trans (every_other_original_scalar_keeps_its_payload_through_both_detachments cfg who before remaining outgoing entered query actual notOutgoing notFresh)

/-- A retained weak scalar stays occupied with the same stored handle, while
its visible value becomes undef when this target's row retires. -/
theorem retained_weak_handle_and_expired_visible_value_are_distinct
    (cfg : Config) (source drained : State) (query : Nat)
    (stored : CellOwners.lookup drained.cells query = some (.weak (cfg.handles .first))) :
    CellOwners.lookup (retireAndReturn source drained).cells query = some (.weak (cfg.handles .first)) ∧
    WeakSlots.observe (weakAlive cfg (retireAndReturn source drained)) (.weak (cfg.handles .first)) = .undef := by
  refine ⟨stored,?_⟩
  simp only [WeakSlots.observe,weakAlive,admitted_full_handles_resolve_to_their_own_target_rows,
    retireAndReturn,setTask,setRow,↓reduceIte,Bool.false_eq_true]

end PerlLocal.MultiTargetSingletonRetirement
