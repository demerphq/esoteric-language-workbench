import PerlLocal.MultiTargetGuestGuards

/-! Domain preservation for the actual guest path. Canonical children may be
shared across both rows; observer IDs need allocation, not owning payloads. -/
namespace PerlLocal.MultiTargetGuestDomain
open MultiTargetFinalization MultiTargetSingletonPop MultiTargetSingletonEntryOwnership
open MultiTargetSingletonInitialBody MultiTargetSingletonRetirement
open MultiTargetGuestControl MultiTargetGuestGuards MultiTargetGuestPeers
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def canonicalRoots (state : State) : List Nat :=
  [Target.first,.second].flatMap fun target => (state.rows target).canonical.getD []
def parentRoots (state : State) : List Nat :=
  ([0,1] : List (Fin 2)).flatMap fun task => (state.tasks task).roots

theorem valid_source_places_every_canonical_child_before_the_fresh_invocation
    (cfg : Config) (before : State) (valid : MultiTargetInvariant.Valid cfg before) :
    ∀ child, child ∈ canonicalRoots before → child < before.cells.length := by
  have original := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original
  have canonical := original.1.1.1.2
  intro child member
  obtain ⟨target,targetMember,childMember⟩ := List.mem_flatMap.mp member
  have plain := List.all_eq_true.mp (List.all_eq_true.mp canonical target targetMember) child childMember
  cases loaded : CellOwners.lookup before.cells child with
  | none => rw [loaded] at plain; cases plain
  | some value => exact CellOwners.occupied_location_is_within_table before.cells child value loaded

theorem completed_guest_arena_is_an_actual_subheap_of_the_original_source
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    CellArenaLaws.Subheap before.cells (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).cells := by
  have retained := every_retained_original_scalar_keeps_its_stored_payload_after_retirement cfg who before remaining outgoing entered children drained owned loaded lastHolder actual cleanup
  intro cell value present
  have coherent := cleanup.coherent cell
  change CellOwners.lookup drained.cells cell = some value at present
  rw [present] at coherent
  have positive := of_decide_eq_true coherent.symm
  exact (retained cell positive).symm.trans present

theorem each_actual_guest_phase_keeps_or_removes_each_original_canonical_list
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (selected : before.selected = who)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    ((stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).rows .first).canonical =
        (if phase.isReturned then none else (before.rows .first).canonical) ∧
      ((stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).rows .second).canonical = (before.rows .second).canonical := by
  have fields := actual_entry_keeps_every_canonical_and_liveness_field cfg _ entered actual
  have other := (each_guest_phase_keeps_the_other_row_and_unselected_tasks cfg who before remaining outgoing entered children drained phase selected actual cleanup).1
  refine ⟨?_,congrArg ObjectRow.canonical other⟩
  cases phase with
  | entered | registered | observed | cleared => exact (fields .first).1
  | returned =>
    obtain ⟨cells,holders,same⟩ := (cleanup rfl).nonstorage
    simp only [stateAt,retireAndReturn,same,canonicalInput,setTask,setRow,MultiTargetGuestControl.Phase.isReturned,↓reduceIte]

theorem each_actual_guest_phase_contains_only_original_payloads_or_its_fresh_invocation
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    ∀ cell value, CellOwners.lookup (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).cells cell = some value →
      CellOwners.lookup before.cells cell = some value ∨
        (cell = before.cells.length ∧ value = .strong (cfg.handles .first)) := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest _ entered actual
  have frontier : (releasePrefix cfg who remaining outgoing before).cells.length = before.cells.length := List.length_set
  have entryOnly (cell : Nat) (value : WeakSlots.Value) (present : CellOwners.lookup entered.cells cell = some value) :
      CellOwners.lookup before.cells cell = some value ∨ (cell = before.cells.length ∧ value = .strong (cfg.handles .first)) := by
    rw [footprint.arena,CellOwners.lookup_append_new_cell,frontier] at present
    by_cases fresh : cell = before.cells.length
    · simp only [ite_eq_left fresh,Option.some.injEq] at present
      exact Or.inr ⟨fresh,present.symm⟩
    · simp only [ite_eq_right fresh] at present
      change CellOwners.lookup (before.cells.set outgoing none) cell = some value at present
      by_cases popped : cell = outgoing
      · subst cell
        have inside := CellOwners.occupied_location_is_within_table before.cells outgoing _ loaded
        rw [CellOwners.lookup_set_here _ _ _ inside] at present
        cases present
      · rw [CellOwners.lookup_set_elsewhere _ _ _ _ (Ne.symm popped)] at present
        exact Or.inl present
  intro cell value present
  cases phase with
  | entered | registered | observed | cleared => exact entryOnly cell value present
  | returned =>
    exact Or.inl (completed_guest_arena_is_an_actual_subheap_of_the_original_source cfg who before remaining outgoing entered children drained owned loaded lastHolder actual (cleanup rfl) cell value present)

theorem current_owning_roots_resolve_to_actual_occupied_scalars
    (cfg : Config) (current : State) (owned : MultiTargetInvariant.Ownership cfg current)
    (cell : Nat) (member : cell ∈ roots current) :
    ∃ value, CellOwners.lookup current.cells cell = some value := by
  have nonzero : OwnershipCounters.occurrences cell (roots current) ≠ 0 := by
    intro zero
    exact ((OwnershipCounters.occurrences_zero_iff_absent cell (roots current)).mp zero) member
  have positive : 0 < OwnershipCounters.get cfg.keys current.holders cell := by rw [owned.counted]; omega
  have coherent := owned.occupied cell
  rw [decide_eq_true positive] at coherent
  cases present : CellOwners.lookup current.cells cell with
  | none => rw [present] at coherent; cases coherent
  | some value => exact ⟨value,rfl⟩

theorem actual_guest_canonical_membership_is_a_subset_of_the_original_inventory
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (selected : before.selected = who)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    ∀ child, child ∈ canonicalRoots (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) →
      child ∈ canonicalRoots before := by
  have fields := each_actual_guest_phase_keeps_or_removes_each_original_canonical_list cfg who before remaining outgoing entered children drained phase selected actual cleanup
  intro child member
  simp only [canonicalRoots,List.flatMap_cons,List.flatMap_nil,List.append_nil,fields.1,fields.2] at member ⊢
  cases returned : phase.isReturned with
  | false => simpa only [returned,Bool.false_eq_true,↓reduceIte] using member
  | true =>
    simp only [returned,↓reduceIte,Option.getD_none,List.nil_append] at member
    exact List.mem_append_right _ member

theorem each_guest_phase_keeps_payload_admission_and_plain_shared_canonical_children
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (currentOwned : MultiTargetInvariant.Ownership cfg (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase))
    (selected : before.selected = who)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    let current := stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase
    (current.cells.all fun entry => match entry with
      | some (.strong handle) => (MultiTargetFinalization.resolve cfg handle).isSome
      | _ => true) = true ∧
    ([Target.first,.second].all fun target => ((current.rows target).canonical.getD []).all fun cell =>
      MixedLifetime.noStrongPayload (CellOwners.lookup current.cells cell)) = true := by
  let current := stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase
  have domain := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at domain
  have provenance := each_actual_guest_phase_contains_only_original_payloads_or_its_fresh_invocation cfg who before remaining outgoing entered children drained phase valid.ownership loaded lastHolder actual cleanup
  have subset := actual_guest_canonical_membership_is_a_subset_of_the_original_inventory cfg who before remaining outgoing entered children drained phase selected actual cleanup
  refine ⟨?_,?_⟩
  · apply CellArenaLaws.payload_lookups_imply_all_cells current.cells _ rfl
    intro cell value present
    rcases provenance cell value present with original | fresh
    · exact CellArenaLaws.all_cells_implies_payload_lookup before.cells _ domain.1.1.1.1 cell value original
    · simp only [fresh.2,admitted_full_handles_resolve_to_their_own_target_rows,Option.isSome_some]
  · apply List.all_eq_true.mpr
    intro target targetMember
    apply List.all_eq_true.mpr
    intro child childMember
    have currentMember : child ∈ canonicalRoots current := List.mem_flatMap.mpr ⟨target,targetMember,childMember⟩
    have originalMember := subset child currentMember
    have inside := valid_source_places_every_canonical_child_before_the_fresh_invocation cfg before valid child originalMember
    have rootMember : child ∈ roots current := List.mem_append_left (parentRoots current) currentMember
    obtain ⟨value,present⟩ := current_owning_roots_resolve_to_actual_occupied_scalars cfg current currentOwned child rootMember
    have originalPayload : CellOwners.lookup before.cells child = some value := by
      rcases provenance child value present with original | fresh
      · exact original
      · exact False.elim ((Nat.ne_of_lt inside) fresh.1)
    obtain ⟨oldTarget,oldTargetMember,oldChildMember⟩ := List.mem_flatMap.mp originalMember
    have plain := List.all_eq_true.mp (List.all_eq_true.mp domain.1.1.1.2 oldTarget oldTargetMember) child oldChildMember
    rw [present,originalPayload] at *
    exact plain

theorem guest_phases_add_no_old_parent_root_multiplicity
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (canonical : (before.rows .first).canonical = some children)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    ∀ query, query ≠ before.cells.length →
      OwnershipCounters.occurrences query (parentRoots (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase)) ≤
        OwnershipCounters.occurrences query (parentRoots before) := by
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have selected := of_decide_eq_true accepted.1.1.1.1.1
  have idle := Option.isNone_iff_eq_none.mp accepted.1.1.1.1.2
  have queue := List.isEmpty_iff.mp accepted.1.1.2
  have sourceIdle : ((releasePrefix cfg who remaining outgoing before).tasks (releasePrefix cfg who remaining outgoing before).selected).callback = none := by
    simp only [releasePrefix,debtInput,setTask,selected,↓reduceIte,idle]
  have entryRoots := MultiTargetGuestOwnership.actual_entry_adds_exactly_two_invocation_roots cfg (releasePrefix cfg who remaining outgoing before) entered
  have popped := final_position_removal_has_exactly_one_actual_holder_debt who before remaining outgoing queue removed
  have fields := each_actual_guest_phase_keeps_or_removes_each_original_canonical_list cfg who before remaining outgoing entered children drained phase selected actual cleanup
  intro query notFresh
  by_cases returned : phase = .returned
  · subst phase
    have final := MultiTargetSingletonOwnershipClosure.actual_final_roots_have_the_original_source_release_delta cfg who before remaining outgoing entered children drained available removed canonical actual (cleanup rfl) query
    have first : ((retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).rows .first).canonical = none := fields.1
    have second : ((retireAndReturn (releasePrefix cfg who remaining outgoing before) drained).rows .second).canonical = (before.rows .second).canonical := fields.2
    change OwnershipCounters.occurrences query (parentRoots (retireAndReturn (releasePrefix cfg who remaining outgoing before) drained)) ≤ _
    simp only [roots,List.flatMap_cons,List.flatMap_nil,List.append_nil,CounterRelease.occurrences_append,
      first,second,Option.getD_none,
      OwnershipCounters.occurrences,canonical,Option.getD_some] at final
    simp only [parentRoots,List.flatMap_cons,List.flatMap_nil,List.append_nil,CounterRelease.occurrences_append]
    omega
  · have rootsDelta := MultiTargetGuestOwnership.each_default_body_prefix_has_its_exact_actual_root_delta cfg _ entered phase returned actual query
    have entry := entryRoots query sourceIdle actual
    have removedRoot := popped query
    have frontier : (releasePrefix cfg who remaining outgoing before).cells.length = before.cells.length := List.length_set
    rw [frontier] at entry rootsDelta
    simp only [ite_eq_right notFresh,Nat.add_zero] at entry
    have sameRoots : roots (releasePrefix cfg who remaining outgoing before) = roots (debtInput who remaining before) := rfl
    rw [sameRoots] at entry
    have sameState : stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase =
        stateAt cfg (releasePrefix cfg who remaining outgoing before) entered entered phase := by
      cases phase with
      | returned => exact False.elim (returned rfl)
      | entered | registered | observed | cleared => rfl
    have notReturned : phase.isReturned = false := by
      cases phase with
      | returned => exact False.elim (returned rfl)
      | entered | registered | observed | cleared => rfl
    have rootsOrder : OwnershipCounters.occurrences query (roots (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase)) ≤
        OwnershipCounters.occurrences query (roots before) := by
      rw [sameState]
      omega
    simp only [roots,List.flatMap_cons,List.flatMap_nil,List.append_nil,CounterRelease.occurrences_append,
      fields.1,fields.2,notReturned,Bool.false_eq_true,↓reduceIte] at rootsOrder
    simp only [parentRoots,List.flatMap_cons,List.flatMap_nil,List.append_nil,CounterRelease.occurrences_append]
    omega

theorem every_actual_guest_phase_preserves_parent_child_role_separation
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (canonical : (before.rows .first).canonical = some children)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    let current := stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase
    ((parentRoots current).all fun parent => (canonicalRoots current).all fun child => decide (parent ≠ child)) = true := by
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have selected := of_decide_eq_true accepted.1.1.1.1.1
  have domain := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at domain
  have counts := guest_phases_add_no_old_parent_root_multiplicity cfg who before remaining outgoing entered children drained phase available removed canonical actual cleanup
  have subset := actual_guest_canonical_membership_is_a_subset_of_the_original_inventory cfg who before remaining outgoing entered children drained phase selected actual cleanup
  apply List.all_eq_true.mpr
  intro parent parentMember
  apply List.all_eq_true.mpr
  intro child childMember
  have originalChild := subset child childMember
  by_cases fresh : parent = before.cells.length
  · have inside := valid_source_places_every_canonical_child_before_the_fresh_invocation cfg before valid child originalChild
    exact decide_eq_true (fun same => (Nat.ne_of_lt inside) (same.symm.trans fresh))
  · have positive : 0 < OwnershipCounters.occurrences parent (parentRoots (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase)) := by
      have nonzero : OwnershipCounters.occurrences parent (parentRoots (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase)) ≠ 0 :=
        fun zero => ((OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero) parentMember
      omega
    have bound := counts parent fresh
    have oldPositive : 0 < OwnershipCounters.occurrences parent (parentRoots before) := by omega
    have oldParent := OwnershipCounters.positive_occurrences_witness_membership parent (parentRoots before) oldPositive
    exact List.all_eq_true.mp (List.all_eq_true.mp domain.2 parent oldParent) child originalChild

theorem every_guest_phase_keeps_captured_contexts_and_allocated_observer_identities
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (selected : before.selected = who)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    ∀ task,
      ((stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).tasks task).context =
        ((debtInput who remaining before).tasks task).context ∧
      ((stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).tasks task).argumentObserver =
        if task = who ∧ phase ≠ .entered ∧ phase ≠ .registered then some before.cells.length else (before.tasks task).argumentObserver := by
  have sourceSelected : (releasePrefix cfg who remaining outgoing before).selected = who := selected
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest _ entered actual
  have framed := each_guest_phase_keeps_the_other_row_and_unselected_tasks cfg who before remaining outgoing entered children drained phase selected actual cleanup
  intro task
  by_cases own : task = who
  · subst task
    have context := footprint.selectedContext
    have observer := footprint.selectedObserver
    simp only [releasePrefix,debtInput,setTask,selected,↓reduceIte] at context observer
    cases phase with
    | entered | registered =>
      simpa only [stateAt,registered,MultiTargetCallback.setCapsule,setTask,sourceSelected,↓reduceIte,
        ne_eq,reduceCtorEq,not_true_eq_false,false_and,and_false,true_and,debtInput] using And.intro context observer
    | observed | cleared =>
      simp only [stateAt,cleared,clearStage,observed,registered,MultiTargetCallback.setCapsule,setTask,sourceSelected,↓reduceIte,
        ne_eq,reduceCtorEq,not_false_eq_true,and_self,releasePrefix,debtInput,selected,List.length_set,context]
    | returned =>
      obtain ⟨cells,holders,same⟩ := (cleanup rfl).nonstorage
      simp only [stateAt,retireAndReturn,same,canonicalInput,invocationPrefix,cleared,clearStage,observed,registered,
        MultiTargetCallback.setCapsule,setTask,setRow,sourceSelected,↓reduceIte,ne_eq,reduceCtorEq,not_false_eq_true,and_self,
        releasePrefix,debtInput,selected,List.length_set,context]
  · rw [framed.2 task own]
    simp only [debtInput,setTask,own,↓reduceIte,false_and,and_self]

theorem every_guest_phase_preserves_readonly_allocation_and_task_context_domain
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (selected : before.selected = who)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    let current := stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase
    (current.readonly.all fun cell => decide (cell < current.cells.length)) = true ∧
    (([0,1] : List (Fin 2)).all fun task =>
      let context := (current.tasks task).context
      MultiTargetInvariant.observerBound current (current.tasks task).argumentObserver && decide (0 < context.aliases ∧ context.releases = []) &&
        MultiTargetInvariant.observerBound current context.scalarObserver && (MultiTargetFinalization.resolve cfg context.object).isNone &&
          (context.pending.all fun frame => match frame with | .array target _ _ => decide (target = context.object) | .hash _ => false)) = true := by
  let current := stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase
  have original := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original
  have metadata := each_actual_guest_phase_has_the_original_frontier_and_history_effects cfg who before remaining outgoing entered children drained phase selected actual cleanup
  have growth : before.cells.length ≤ current.cells.length := by rw [metadata.arenaLength]; omega
  have freshBound : MultiTargetInvariant.observerBound current (some before.cells.length) = true := by
    apply decide_eq_true
    rw [metadata.arenaLength]
    omega
  have captured := every_guest_phase_keeps_captured_contexts_and_allocated_observer_identities cfg who before remaining outgoing entered children drained phase selected actual cleanup
  refine ⟨?_,?_⟩
  · rw [metadata.readonly,List.all_cons]
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨freshBound,?_⟩
    apply List.all_eq_true.mpr
    intro cell member
    have bound := of_decide_eq_true (List.all_eq_true.mp original.1.1.2 cell member)
    exact decide_eq_true (Nat.lt_of_lt_of_le bound growth)
  · apply List.all_eq_true.mpr
    intro task member
    have old := List.all_eq_true.mp original.1.2 task member
    simp only [Bool.and_eq_true] at old ⊢
    have fields := captured task
    have argumentBound : MultiTargetInvariant.observerBound current (current.tasks task).argumentObserver = true := by
      rw [fields.2]
      split
      · exact freshBound
      · exact allocated_observer_bounds_survive_arena_growth before current _ growth old.1.1.1.1
    refine ⟨⟨⟨⟨argumentBound,?_⟩,?_⟩,?_⟩,?_⟩
    all_goals rw [fields.1]
    all_goals by_cases own : task = who
    all_goals try simp only [own] at old
    all_goals simp only [debtInput,setTask,own,↓reduceIte]
    · have positive := (of_decide_eq_true old.1.1.1.2).1
      exact decide_eq_true ⟨positive,True.intro⟩
    · exact old.1.1.1.2
    · exact allocated_observer_bounds_survive_arena_growth before current _ growth old.1.1.2
    · exact allocated_observer_bounds_survive_arena_growth before current _ growth old.1.1.2
    · exact old.1.2
    · exact old.1.2
    · exact old.2
    · exact old.2

theorem every_actual_guest_phase_preserves_the_complete_domain
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (currentOwned : MultiTargetInvariant.Ownership cfg (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase))
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some outgoing))
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (canonical : (before.rows .first).canonical = some children)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    MultiTargetInvariant.domain cfg (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) = true := by
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have selected := of_decide_eq_true accepted.1.1.1.1.1
  have payloads := each_guest_phase_keeps_payload_admission_and_plain_shared_canonical_children cfg who before remaining outgoing entered children drained phase valid currentOwned selected loaded lastHolder actual cleanup
  have allocation := every_guest_phase_preserves_readonly_allocation_and_task_context_domain cfg who before remaining outgoing entered children drained phase valid selected actual cleanup
  have separation := every_actual_guest_phase_preserves_parent_child_role_separation cfg who before remaining outgoing entered children drained phase valid available removed canonical actual cleanup
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true]
  exact ⟨⟨⟨⟨payloads.1,payloads.2⟩,allocation.1⟩,allocation.2⟩,separation⟩

end PerlLocal.MultiTargetGuestDomain
