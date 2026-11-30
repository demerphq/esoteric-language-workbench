import PerlLocal.MultiTargetPeerChildEntry

/-! Shared fresh-entry storage kernel for arbitrary targets and saved return
sites. Actual peer-pop removal supplies its original root and counter debt. -/
namespace PerlLocal.MultiTargetFreshEntryOwnership
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetPeerChildEntry
set_option autoImplicit false

theorem actual_entry_preserves_every_canonical_and_live_field_for_any_return_site
    (cfg : Config) (target : Target) (site : ReturnSite) (source entered : State)
    (actual : beginEpisode cfg target site source = some entered) :
    ∀ query, (entered.rows query).canonical = (source.rows query).canonical ∧
      (entered.rows query).live = (source.rows query).live := by
  unfold beginEpisode at actual
  split at actual
  · cases actual
  · simp only [Bind.bind,Option.bind_eq_some_iff] at actual
    obtain ⟨allocated,allocation,actual⟩ := actual
    have same := MultiTargetFinalizationLaws.a_successful_strong_allocation_has_one_current_arena_and_keyed_owner_delta cfg target source allocated allocation
    subst allocated
    cases actual
    intro query
    by_cases own : query = target <;> simp only [setTask,setRow,own,↓reduceIte,and_self]

theorem actual_entry_adds_exactly_two_current_invocation_roots_for_any_return_site
    (cfg : Config) (target : Target) (site : ReturnSite) (source entered : State)
    (idle : (source.tasks source.selected).callback = none)
    (actual : beginEpisode cfg target site source = some entered) :
    ∀ query, OwnershipCounters.occurrences query (roots entered) =
      OwnershipCounters.occurrences query (roots source) + (if query = source.cells.length then 2 else 0) := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target site source entered actual
  have rows := actual_entry_preserves_every_canonical_and_live_field_for_any_return_site cfg target site source entered actual
  have canonical (query : Target) := (rows query).1
  have stored := (MultiTargetSingletonEntryOwnership.actual_entry_stores_its_exact_ticket_and_capsule cfg target site source entered actual).2
  intro query
  have taskDelta (task : Fin 2) : OwnershipCounters.occurrences query (entered.tasks task).roots =
      OwnershipCounters.occurrences query (source.tasks task).roots +
        (if task = source.selected then if query = source.cells.length then 2 else 0 else 0) := by
    by_cases own : task = source.selected
    · subst task
      simp only [MultiTargetFinalization.Task.roots,footprint.selectedBinding,footprint.selectedContext,stored,idle,
        entryCapsule,TaskFinalizerCapsule.Control.roots,Option.toList_some,Option.toList_none,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,CounterRelease.occurrences_append,OwnershipCounters.occurrences,↓reduceIte]
      by_cases fresh : query = source.cells.length
      · simp only [ite_eq_left fresh]; omega
      · simp only [ite_eq_right fresh]; omega
    · rw [footprint.otherTasks task own,ite_eq_right own,Nat.add_zero]
  simp only [roots,canonical,List.flatMap_cons,List.flatMap_nil,List.append_nil,CounterRelease.occurrences_append,taskDelta]
  have choices : source.selected = 0 ∨ source.selected = 1 := by omega
  rcases choices with zero | one
  · simp only [zero,show (1 : Fin 2) ≠ 0 by decide,↓reduceIte]; omega
  · simp only [one,show (0 : Fin 2) ≠ 1 by decide,↓reduceIte]; omega

theorem actual_peer_child_entry_replaces_the_outgoing_payload_without_changing_payload_owner_totals
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    ∀ handle, CellOwners.cellCount handle entered.cells = CellOwners.cellCount handle before.cells := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) _ entered actual
  intro handle
  have popped := CellOwners.replacing_cell_changes_only_its_value_ownership before.cells cell (.strong (cfg.handles target)) none handle loaded
  rw [footprint.arena,CellOwners.table_count_append]
  simp only [CellOwners.cellCount,Nat.add_zero] at popped ⊢
  exact popped.symm

theorem original_needs_pop_ownership_derives_complete_actual_fresh_child_ownership
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (scalarOne : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (ownerOne : OwnershipCounters.get targetKeys before.owners target = 1)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    MultiTargetInvariant.Ownership cfg entered := by
  let source := releaseInput cfg request remaining cell target before
  have idle : (source.tasks source.selected).callback = none := by
    simpa only [source,releaseInput,dequeued,setTask,selected,↓reduceIte] using authority.idle
  have coherent := (actual_peer_child_release_input_has_a_coherent_arena_at_the_original_frontier cfg request remaining cell target before valid scalarOne loaded).1
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) source entered actual
  have rows := actual_entry_preserves_every_canonical_and_live_field_for_any_return_site cfg target (.peer request) source entered actual
  have rootsAdded := actual_entry_adds_exactly_two_current_invocation_roots_for_any_return_site cfg target (.peer request) source entered idle actual
  have rootDebt := actual_needs_pop_dequeue_has_exactly_one_root_occurrence_debt cfg request remaining cell before authority actualPosition
  have payloads := actual_peer_child_entry_replaces_the_outgoing_payload_without_changing_payload_owner_totals cfg request remaining cell target before entered loaded actual
  have scalarRelease : OwnershipCounters.release cfg.keys before.holders cell = some (Views.erase before.holders (cfg.keys.key cell),true) := by
    simp only [OwnershipCounters.release,scalarOne]
  have scalarDelta := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys before.holders _ cell true scalarRelease).2.1
  have guard := (MultiTargetSingletonEntryOwnership.actual_entry_stores_its_exact_ticket_and_capsule cfg target (.peer request) source entered actual).1
  refine ⟨?_,MultiTargetSingletonEntryOwnership.actual_entry_keeps_scalar_arena_coherence cfg target (.peer request) source entered coherent actual,?_,?_,?_⟩
  · intro query
    have counts := footprint.holders query
    have released := scalarDelta query
    have removed := rootDebt query
    have added := rootsAdded query
    have original := valid.ownership.counted query
    have sourceRoots : roots source = roots (dequeued request remaining before) := rfl
    rw [sourceRoots] at added
    change OwnershipCounters.get cfg.keys source.holders query + (if query = cell then 1 else 0) = _ at released
    omega
  · intro query
    rw [payloads,footprint.owners]
    by_cases same : query = target
    · subst query
      simp only [↓reduceIte]
      change OwnershipCounters.get targetKeys (Views.erase before.owners (targetKeys.key target)) target + 1 = _
      simp only [OwnershipCounters.get,Views.erased_key_falls_through,Option.getD_none,Nat.zero_add]
      exact (valid.ownership.objects target).symm.trans ownerOne |>.symm
    · change OwnershipCounters.get targetKeys (Views.erase before.owners (targetKeys.key target)) query + (if query = target then 1 else 0) = _
      have distinctKeys : targetKeys.key target ≠ targetKeys.key query := fun equal => same (targetKeys.injective equal).symm
      simp only [ite_eq_right same,Nat.add_zero,OwnershipCounters.get,Views.erasing_keeps_other_lookup _ _ _ distinctKeys]
      exact valid.ownership.objects query
  · intro query
    rw [(rows query).2,payloads]
    by_cases same : query = target
    · subst query
      rw [guard]
      have original := valid.ownership.live target
      have positive : 0 < CellOwners.cellCount (cfg.handles target) before.cells := by rw [← valid.ownership.objects,ownerOne]; decide
      simpa only [source,releaseInput,dequeued,setTask,Option.isSome_some,or_true,decide_true,decide_eq_true (Or.inl positive)] using original
    · rw [footprint.otherRows query same]
      exact valid.ownership.live query
  · intro query
    rw [(rows query).1,(rows query).2]
    exact valid.ownership.canonical query

end PerlLocal.MultiTargetFreshEntryOwnership
