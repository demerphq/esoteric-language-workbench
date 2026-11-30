import PerlLocal.MultiTargetGuestControl

/-! Whole ownership at the public default-body prefixes. No future cleanup
success is required to authorize suspension at these boundaries. -/
namespace PerlLocal.MultiTargetGuestOwnership
open MultiTargetFinalization MultiTargetSingletonPop MultiTargetSingletonEntryOwnership
open MultiTargetSingletonInitialBody MultiTargetSingletonRetirement
set_option autoImplicit false

theorem actual_entry_adds_exactly_two_invocation_roots
    (cfg : Config) (source entered : State) (query : Nat)
    (idle : (source.tasks source.selected).callback = none)
    (actual : beginEpisode cfg .first .guest source = some entered) :
    OwnershipCounters.occurrences query (roots entered) =
      OwnershipCounters.occurrences query (roots source) + (if query = source.cells.length then 2 else 0) := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest source entered actual
  have fields := actual_entry_keeps_every_canonical_and_liveness_field cfg source entered actual
  have canonical (target : Target) := (fields target).1
  have capsule := (actual_entry_stores_its_exact_ticket_and_capsule cfg .first .guest source entered actual).2
  have taskDelta (task : Fin 2) : OwnershipCounters.occurrences query (entered.tasks task).roots =
      OwnershipCounters.occurrences query (source.tasks task).roots +
        (if task = source.selected then if query = source.cells.length then 2 else 0 else 0) := by
    by_cases own : task = source.selected
    · subst task
      simp only [Task.roots,footprint.selectedBinding,footprint.selectedContext,capsule,idle,
        entryCapsule,TaskFinalizerCapsule.Control.roots,Option.toList_some,Option.toList_none,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,
        CounterRelease.occurrences_append,OwnershipCounters.occurrences,↓reduceIte]
      by_cases fresh : query = source.cells.length
      · simp only [ite_eq_left fresh]; omega
      · simp only [ite_eq_right fresh]; omega
    · rw [footprint.otherTasks task own,ite_eq_right own,Nat.add_zero]
  have chosen : source.selected = 0 ∨ source.selected = 1 := by omega
  simp only [roots,List.flatMap_cons,List.flatMap_nil,List.append_nil,canonical,
    CounterRelease.occurrences_append,taskDelta]
  rcases chosen with zero | one
  · simp only [zero,↓reduceIte,show (1 : Fin 2) ≠ 0 by decide]
    omega
  · simp only [one,show (0 : Fin 2) ≠ 1 by decide,↓reduceIte]
    omega

theorem actual_entry_replaces_the_outgoing_strong_payload_without_changing_owner_totals
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered) :
    ∀ handle, CellOwners.cellCount handle entered.cells = CellOwners.cellCount handle before.cells := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest _ entered actual
  intro handle
  have popped := CellOwners.replacing_cell_changes_only_its_value_ownership before.cells outgoing
    (.strong (cfg.handles .first)) none handle loaded
  rw [footprint.arena,CellOwners.table_count_append]
  simp only [CellOwners.cellCount,Nat.add_zero] at popped ⊢
  exact popped.symm

theorem original_source_ownership_holds_at_the_actual_public_entry
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (lastOwner : CellOwners.cellCount (cfg.handles .first) before.cells = 1)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered) :
    MultiTargetInvariant.Ownership cfg entered := by
  let source := releasePrefix cfg who remaining outgoing before
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have selected := of_decide_eq_true accepted.1.1.1.1.1
  have idle := Option.isNone_iff_eq_none.mp accepted.1.1.1.1.2
  have queue := List.isEmpty_iff.mp accepted.1.1.2
  have scalarOne := (owned.counted outgoing).trans lastHolder
  have sourcePhase := real_last_holder_release_prefix_keeps_a_coherent_arena cfg who before remaining outgoing owned.occupied loaded scalarOne
  have coherence := actual_entry_keeps_scalar_arena_coherence cfg .first .guest source entered sourcePhase.1 actual
  have sourceIdle : (source.tasks source.selected).callback = none := by
    simp only [source,releasePrefix,debtInput,setTask,selected,↓reduceIte,idle]
  have entryRoots (query : Nat) := actual_entry_adds_exactly_two_invocation_roots cfg source entered query sourceIdle actual
  have popRoots := final_position_removal_has_exactly_one_actual_holder_debt who before remaining outgoing queue removed
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest source entered actual
  have fields := actual_entry_keeps_every_canonical_and_liveness_field cfg source entered actual
  have payloads := actual_entry_replaces_the_outgoing_strong_payload_without_changing_owner_totals cfg who before remaining outgoing entered loaded actual
  have popped : OwnershipCounters.release cfg.keys before.holders outgoing = some (Views.erase before.holders (cfg.keys.key outgoing),true) := by
    simp only [OwnershipCounters.release,scalarOne]
  have counts := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys before.holders _ outgoing true popped).2.1
  have guard := (actual_entry_stores_its_exact_ticket_and_capsule cfg .first .guest source entered actual).1
  refine ⟨?_,coherence,?_,?_,?_⟩
  · intro query
    have allocated := footprint.holders query
    have released := counts query
    have remainingRoots := popRoots query
    have addedRoots := entryRoots query
    have original := owned.counted query
    have sameRoots : roots source = roots (debtInput who remaining before) := rfl
    rw [sameRoots] at addedRoots
    change OwnershipCounters.get cfg.keys source.holders query + (if query = outgoing then 1 else 0) = _ at released
    omega
  · intro target
    rw [payloads,footprint.owners]
    cases target with
    | first =>
      change OwnershipCounters.get targetKeys (Views.erase before.owners (targetKeys.key .first)) .first + 1 = _
      simp only [OwnershipCounters.get,Views.erased_key_falls_through,Option.getD_none,Nat.zero_add,lastOwner]
    | second =>
      change OwnershipCounters.get targetKeys (Views.erase before.owners (targetKeys.key .first)) .second + 0 = _
      simp only [OwnershipCounters.get,Views.erasing_keeps_other_lookup _ _ _ (show targetKeys.key .first ≠ targetKeys.key .second by decide),Nat.add_zero]
      exact owned.objects .second
  · intro target
    rw [(fields target).2,payloads]
    cases target with
    | first =>
      rw [guard,lastOwner]
      have original := owned.live .first
      rw [lastOwner] at original
      simpa only [source,releasePrefix,debtInput,setTask,Nat.zero_lt_succ,decide_true,or_true,true_or] using original
    | second =>
      rw [footprint.otherRows .second (by decide)]
      exact owned.live .second
  · intro target
    rw [(fields target).1,(fields target).2]
    exact owned.canonical target

theorem each_default_body_prefix_has_its_exact_actual_root_delta
    (cfg : Config) (source entered : State) (phase : MultiTargetGuestControl.Phase)
    (body : phase ≠ .returned)
    (actual : beginEpisode cfg .first .guest source = some entered) :
    ∀ query, OwnershipCounters.occurrences query (roots (MultiTargetGuestControl.stateAt cfg source entered entered phase)) +
      (if phase = .cleared ∧ query = source.cells.length then 1 else 0) =
        OwnershipCounters.occurrences query (roots entered) := by
  have stored := (actual_entry_stores_its_exact_ticket_and_capsule cfg .first .guest source entered actual).2
  intro query
  have taskDelta (task : Fin 2) :
      OwnershipCounters.occurrences query ((MultiTargetGuestControl.stateAt cfg source entered entered phase).tasks task).roots +
        (if task = source.selected ∧ phase = .cleared ∧ query = source.cells.length then 1 else 0) =
          OwnershipCounters.occurrences query (entered.tasks task).roots := by
    by_cases own : task = source.selected
    · subst task
      cases phase with
      | returned => exact False.elim (body rfl)
      | entered => simp only [MultiTargetGuestControl.stateAt,reduceCtorEq,false_and,and_false,ite_false,Nat.add_zero]
      | registered | observed | cleared =>
        simp only [MultiTargetGuestControl.stateAt,cleared,clearStage,observed,registered,
          MultiTargetCallback.setCapsule,setTask,↓reduceIte,Task.roots,stored,
          registeredCap,observedCap,clearedCap,entryCapsule,TaskFinalizerCapsule.Control.roots,
          Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          CounterRelease.occurrences_append,OwnershipCounters.occurrences,reduceCtorEq,false_and,true_and,ite_false,Nat.add_zero]
        all_goals
          by_cases fresh : query = source.cells.length
          · simp only [ite_eq_left fresh]; omega
          · simp only [ite_eq_right fresh]; omega
    · cases phase with
      | returned => exact False.elim (body rfl)
      | entered | registered | observed | cleared =>
        simp only [MultiTargetGuestControl.stateAt,cleared,clearStage,observed,registered,
          MultiTargetCallback.setCapsule,setTask,own,↓reduceIte,false_and,Nat.add_zero]
  have canonical (target : Target) :
      ((MultiTargetGuestControl.stateAt cfg source entered entered phase).rows target).canonical =
        (entered.rows target).canonical := by
    cases phase with
    | returned => exact False.elim (body rfl)
    | entered | registered | observed | cleared => rfl
  have first := taskDelta 0
  have second := taskDelta 1
  have chosen : source.selected = 0 ∨ source.selected = 1 := by omega
  simp only [roots,List.flatMap_cons,List.flatMap_nil,List.append_nil,canonical,CounterRelease.occurrences_append]
  rcases chosen with zero | one
  · simp only [zero,show (1 : Fin 2) ≠ 0 by decide,false_and,true_and,ite_false,Nat.add_zero] at first second
    omega
  · simp only [one,show (0 : Fin 2) ≠ 1 by decide,false_and,true_and,ite_false,Nat.add_zero] at first second
    omega

/-- Registration and observation change no owning roots. Clear removes exactly
one argument-list holder while the separate invocation holder remains. -/
theorem actual_default_body_prefixes_preserve_whole_ownership
    (cfg : Config) (source entered : State) (phase : MultiTargetGuestControl.Phase)
    (body : phase ≠ .returned)
    (sourceCoherent : CellArenaLaws.Coherent cfg.keys source.cells source.holders)
    (owned : MultiTargetInvariant.Ownership cfg entered)
    (actual : beginEpisode cfg .first .guest source = some entered) :
    MultiTargetInvariant.Ownership cfg (MultiTargetGuestControl.stateAt cfg source entered entered phase) := by
  have rootDelta := each_default_body_prefix_has_its_exact_actual_root_delta cfg source entered phase body actual
  have freshTwo := (actual_entry_derives_two_holders_for_its_fresh_invocation cfg .first .guest source entered sourceCoherent actual).1
  have released : OwnershipCounters.release cfg.keys entered.holders source.cells.length =
      some (Views.put entered.holders (cfg.keys.key source.cells.length) 1,false) := by
    simp only [OwnershipCounters.release,freshTwo]
  have holderDelta := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys entered.holders _ source.cells.length false released).2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro query
    have roots := rootDelta query
    have counts := holderDelta query
    have original := owned.counted query
    cases phase with
    | returned => exact False.elim (body rfl)
    | entered => exact original
    | registered | observed =>
      simp only [reduceCtorEq,false_and,ite_false,Nat.add_zero] at roots
      exact original.trans roots.symm
    | cleared =>
      simp only [true_and] at roots
      change OwnershipCounters.get cfg.keys (Views.put entered.holders (cfg.keys.key source.cells.length) 1) query = _
      omega
  · cases phase with
    | returned => exact False.elim (body rfl)
    | entered | registered | observed => exact owned.occupied
    | cleared => exact actual_default_clear_keeps_complete_scalar_coherence cfg source entered sourceCoherent actual
  · intro target
    cases phase with
    | returned => exact False.elim (body rfl)
    | entered | registered | observed | cleared => exact owned.objects target
  · intro target
    cases phase with
    | returned => exact False.elim (body rfl)
    | entered | registered | observed | cleared => exact owned.live target
  · intro target
    cases phase with
    | returned => exact False.elim (body rfl)
    | entered | registered | observed | cleared => exact owned.canonical target

theorem original_source_has_whole_ownership_at_each_actual_body_prefix
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (phase : MultiTargetGuestControl.Phase)
    (body : phase ≠ .returned)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (lastOwner : CellOwners.cellCount (cfg.handles .first) before.cells = 1)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered) :
    MultiTargetInvariant.Ownership cfg (MultiTargetGuestControl.stateAt cfg (releasePrefix cfg who remaining outgoing before) entered entered phase) := by
  have entryOwned := original_source_ownership_holds_at_the_actual_public_entry cfg who before remaining outgoing entered owned available removed loaded lastHolder lastOwner actual
  have sourceCoherent := (real_last_holder_release_prefix_keeps_a_coherent_arena cfg who before remaining outgoing owned.occupied loaded ((owned.counted outgoing).trans lastHolder)).1
  exact actual_default_body_prefixes_preserve_whole_ownership cfg _ entered phase body sourceCoherent entryOwned actual

end PerlLocal.MultiTargetGuestOwnership
