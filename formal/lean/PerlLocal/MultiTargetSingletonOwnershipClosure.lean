import PerlLocal.MultiTargetSingletonRetirement

/-! Recover the actual both-target ownership predicate after source-derived
retirement. Control/history preservation needs additional valid-control input. -/
namespace PerlLocal.MultiTargetSingletonOwnershipClosure
open MultiTargetFinalization MultiTargetSingletonPop MultiTargetSingletonEntryOwnership
open MultiTargetSingletonInitialBody MultiTargetSingletonRetirement
set_option autoImplicit false

theorem final_payload_counts_have_only_the_original_strong_release
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    ∀ handle, CellOwners.cellCount handle (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).cells +
      WeakSlots.owns handle (.strong (cfg.handles .first)) = CellOwners.cellCount handle before.cells := by
  let source := releasePrefix cfg who remaining outgoing before
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest source entered actual
  have invocation : CellOwners.lookup entered.cells source.cells.length = some (.strong (cfg.handles .first)) := by
    rw [footprint.arena,CellOwners.lookup_append_new_cell]
    simp only [↓reduceIte]
  intro handle
  have popped := CellOwners.replacing_cell_changes_only_its_value_ownership before.cells outgoing
    (.strong (cfg.handles .first)) none handle loaded
  have released := CellOwners.replacing_cell_changes_only_its_value_ownership entered.cells source.cells.length
    (.strong (cfg.handles .first)) none handle invocation
  have allocated : CellOwners.cellCount handle entered.cells =
      CellOwners.cellCount handle source.cells + WeakSlots.owns handle (.strong (cfg.handles .first)) := by
    rw [footprint.arena,CellOwners.table_count_append]
    simp only [CellOwners.cellCount,Nat.add_zero]
  have retained := cleanup.payloadOwners handle
  change CellOwners.cellCount handle drained.cells = CellOwners.cellCount handle (entered.cells.set source.cells.length none) at retained
  simp only [CellOwners.entryOwns,Nat.add_zero] at popped released
  change CellOwners.cellCount handle before.cells = CellOwners.cellCount handle source.cells + WeakSlots.owns handle (.strong (cfg.handles .first)) at popped
  change CellOwners.cellCount handle drained.cells + _ = _
  omega

theorem final_other_target_counter_keeps_its_original_count
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    OwnershipCounters.get targetKeys (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).owners .second =
      OwnershipCounters.get targetKeys before.owners .second := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest _ entered actual
  obtain ⟨cells,holders,same⟩ := cleanup.nonstorage
  have last : OwnershipCounters.get targetKeys (Views.erase entered.owners (targetKeys.key .first)) .second =
      OwnershipCounters.get targetKeys entered.owners .second := by
    simp only [OwnershipCounters.get,Views.erasing_keeps_other_lookup _ _ _ (show targetKeys.key .first ≠ targetKeys.key .second by decide)]
  have first : OwnershipCounters.get targetKeys (releasePrefix cfg who remaining outgoing before).owners .second =
      OwnershipCounters.get targetKeys before.owners .second := by
    simp only [releasePrefix,OwnershipCounters.get,Views.erasing_keeps_other_lookup _ _ _ (show targetKeys.key .first ≠ targetKeys.key .second by decide)]
  change OwnershipCounters.get targetKeys drained.owners .second = _
  rw [same]
  change OwnershipCounters.get targetKeys (Views.erase entered.owners (targetKeys.key .first)) .second = _
  rw [last,footprint.owners,first]
  simp only [reduceCtorEq,↓reduceIte,Nat.add_zero]

theorem removing_one_canonical_inventory_with_the_same_task_holdings
    (before after : State) (children : List Nat)
    (source : (before.rows .first).canonical = some children)
    (removed : (after.rows .first).canonical = none)
    (other : (after.rows .second).canonical = (before.rows .second).canonical)
    (tasks : ∀ task query, OwnershipCounters.occurrences query (after.tasks task).roots =
      OwnershipCounters.occurrences query (before.tasks task).roots) :
    ∀ query, OwnershipCounters.occurrences query (roots before) =
      OwnershipCounters.occurrences query (roots after) + OwnershipCounters.occurrences query children := by
  intro query
  simp only [roots,List.flatMap_cons,List.flatMap_nil,source,removed,other,Option.getD_some,
    Option.getD_none,List.nil_append,List.append_nil,CounterRelease.occurrences_append,tasks]
  omega

theorem actual_guest_return_keeps_other_canonical_and_all_remaining_task_holdings
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State)
    (available : MultiTargetGuest.available cfg who before = true)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).rows .second = before.rows .second ∧
    (∀ task query, OwnershipCounters.occurrences query ((retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).tasks task).roots =
      OwnershipCounters.occurrences query ((debtInput who remaining before).tasks task).roots) := by
  let source := releasePrefix cfg who remaining outgoing before
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have selected := of_decide_eq_true accepted.1.1.1.1.1
  have idle := Option.isNone_iff_eq_none.mp accepted.1.1.1.1.2
  have sourceSelected : (releasePrefix cfg who remaining outgoing before).selected = who := selected
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest source entered actual
  obtain ⟨cells,holders,same⟩ := cleanup.nonstorage
  refine ⟨?_,?_⟩
  · have other := footprint.otherRows .second (by decide)
    change entered.rows .second = before.rows .second at other
    simp only [retireAndReturn,same,canonicalInput,invocationPrefix,cleared,clearStage,observed,registered,
      MultiTargetCallback.setCapsule,setRow,setTask,reduceCtorEq,↓reduceIte]
    rw [other]
  · intro task query
    by_cases focused : task = who
    · subst task
      have binding := footprint.selectedBinding
      have context := footprint.selectedContext
      simp only [source,releasePrefix,debtInput,setTask,selected,↓reduceIte] at binding context
      simp only [MultiTargetFinalization.Task.roots,retireAndReturn,same,canonicalInput,invocationPrefix,
        cleared,clearStage,observed,registered,MultiTargetCallback.setCapsule,setRow,setTask,
        sourceSelected,↓reduceIte,binding,context,Option.toList_none,List.flatMap_nil,List.append_nil,
        debtInput,idle]
    · have other : entered.tasks task = before.tasks task := by
        have different : task ≠ source.selected := by simpa only [source,sourceSelected] using focused
        simpa only [source,releasePrefix,debtInput,setTask,focused,↓reduceIte] using footprint.otherTasks task different
      simp only [MultiTargetFinalization.Task.roots,retireAndReturn,same,canonicalInput,invocationPrefix,
        cleared,clearStage,observed,registered,MultiTargetCallback.setCapsule,setRow,setTask,
        sourceSelected,focused,↓reduceIte,other,debtInput]

theorem actual_final_roots_have_the_original_source_release_delta
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (canonical : (before.rows .first).canonical = some children)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    ∀ query, OwnershipCounters.occurrences query (roots before) =
      OwnershipCounters.occurrences query (roots (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained)) +
        OwnershipCounters.occurrences query children + (if query = outgoing then 1 else 0) := by
  have fields := actual_guest_return_keeps_other_canonical_and_all_remaining_task_holdings cfg who before remaining outgoing entered children drained available actual cleanup
  have terminal := actual_retirement_has_no_callback_and_an_expired_argument_observer cfg _ entered children drained cleanup
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have empty := List.isEmpty_iff.mp accepted.1.1.2
  have popped := final_position_removal_has_exactly_one_actual_holder_debt who before remaining outgoing empty removed
  have canonicalDelta := removing_one_canonical_inventory_with_the_same_task_holdings
    (debtInput who remaining before) (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained) children
    canonical terminal.2.2.1 (congrArg ObjectRow.canonical fields.1) fields.2
  intro query
  have start := popped query
  have last := canonicalDelta query
  omega

/-- The actual root layout closes the source count equation. Both tracked
objects recover full ownership; no endpoint ownership predicate is a premise. -/
theorem original_ownership_is_restored_for_both_targets_after_actual_retirement
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (lastOwner : CellOwners.cellCount (cfg.handles .first) before.cells = 1)
    (canonical : (before.rows .first).canonical = some children)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    MultiTargetInvariant.Ownership cfg (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained) := by
  have rootsDelta := actual_final_roots_have_the_original_source_release_delta cfg who before remaining outgoing entered children drained available removed canonical actual cleanup
  have scalarOne := (owned.counted outgoing).trans lastHolder
  have invocationDelta := invocation_prefix_has_the_original_source_holder_delta cfg who before remaining outgoing entered owned.occupied loaded scalarOne actual
  obtain ⟨coherent,dead,absentCanonical,noGuard,_noCallback,_observer,_noHolder,_noArgument,_expired,zeroCounter,_events⟩ :=
    actual_retirement_has_no_callback_and_an_expired_argument_observer cfg _ entered children drained cleanup
  have payloadDelta := final_payload_counts_have_only_the_original_strong_release cfg who before remaining outgoing entered children drained loaded actual cleanup
  have first : CellOwners.cellCount (cfg.handles .first) (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).cells = 0 := by
    have delta := payloadDelta (cfg.handles .first)
    simp only [WeakSlots.owns,↓reduceIte,lastOwner] at delta
    omega
  have different : cfg.handles .first ≠ cfg.handles .second := by
    intro same
    exact cfg.distinctIndex (congrArg WeakSlots.Handle.index same)
  have second : CellOwners.cellCount (cfg.handles .second) (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).cells =
      CellOwners.cellCount (cfg.handles .second) before.cells := by
    simpa only [WeakSlots.owns,if_neg different,Nat.add_zero] using payloadDelta (cfg.handles .second)
  have otherCounter := final_other_target_counter_keeps_its_original_count cfg who before remaining outgoing entered children drained actual cleanup
  have otherRow := (actual_guest_return_keeps_other_canonical_and_all_remaining_task_holdings cfg who before remaining outgoing entered children drained available actual cleanup).1
  refine ⟨?_,coherent,?_,?_,?_⟩
  · intro query
    have prefixDelta := invocationDelta query
    have batchDelta := cleanup.holderDelta query
    have layout := rootsDelta query
    have source := owned.counted query
    change OwnershipCounters.get cfg.keys drained.holders query + OwnershipCounters.occurrences query children =
      OwnershipCounters.get cfg.keys (invocationPrefix cfg (releasePrefix cfg who remaining outgoing before) entered).holders query at batchDelta
    change OwnershipCounters.get cfg.keys drained.holders query = _
    omega
  · intro target
    cases target with
    | first => rw [zeroCounter,first]
    | second => rw [otherCounter,second]; exact owned.objects .second
  · intro target
    cases target with
    | first => rw [dead,first,noGuard]; rfl
    | second => rw [otherRow,second]; exact owned.live .second
  · intro target
    cases target with
    | first => rw [absentCanonical,dead]; rfl
    | second => rw [otherRow]; exact owned.canonical .second

/-- Publish a real supported complete default execution from the original
source and recover its actual final ownership, including the unrelated target. -/
theorem owned_public_default_execution_returns_with_both_target_ownership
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
      MultiTargetCallback.tick cfg who (registered (releasePrefix cfg who remaining outgoing before) entered) = some (observed (releasePrefix cfg who remaining outgoing before) entered) ∧
      MultiTargetCallback.tick cfg who (observed (releasePrefix cfg who remaining outgoing before) entered) = some (cleared cfg (releasePrefix cfg who remaining outgoing before) entered) ∧
      MultiTargetCallback.tick cfg who (cleared cfg (releasePrefix cfg who remaining outgoing before) entered) = some (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained) ∧
      MultiTargetInvariant.Ownership cfg (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained) := by
  obtain ⟨entered,drained,entry,registration,observation,clearing,cleanup,finish,_counts⟩ :=
    original_public_source_runs_through_actual_finish_and_guest_return cfg who before remaining outgoing children
      owned available removed loaded lastHolder lastOwner inactive canonical plain
  have scalarOne := (owned.counted outgoing).trans lastHolder
  have objectOne := (owned.objects .first).trans lastOwner
  have decomposition := public_final_holder_and_owner_pop_is_actual_entry cfg who before remaining outgoing available removed loaded scalarOne objectOne inactive
  have actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered := decomposition.symm.trans entry.actual
  exact ⟨entered,drained,entry,registration,observation,clearing,finish,
    original_ownership_is_restored_for_both_targets_after_actual_retirement cfg who before remaining outgoing entered children drained
      owned available removed loaded lastHolder lastOwner canonical actual cleanup⟩

end PerlLocal.MultiTargetSingletonOwnershipClosure
