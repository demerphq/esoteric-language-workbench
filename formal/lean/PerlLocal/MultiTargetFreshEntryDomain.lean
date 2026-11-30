import PerlLocal.MultiTargetFreshEntryPublication

/-! Fresh child domain closure over the real erased outgoing cell and appended
invocation. New parent roots are either retained source roots or the fresh
argument; canonical children retain original bounded identities. -/
namespace PerlLocal.MultiTargetFreshEntryDomain
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetPeerChildEntry
open MultiTargetFreshEntryOwnership MultiTargetFreshEntryControl MultiTargetGuestDomain
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

theorem every_actual_child_entry_payload_is_retained_from_source_or_the_fresh_argument
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    ∀ query value, CellOwners.lookup entered.cells query = some value →
      CellOwners.lookup before.cells query = some value ∨
        (query = before.cells.length ∧ value = .strong (cfg.handles target)) := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) _ entered actual
  have frontier : (releaseInput cfg request remaining cell target before).cells.length = before.cells.length := List.length_set
  have inside := CellOwners.occupied_location_is_within_table _ _ _ loaded
  intro query value present
  rw [footprint.arena,CellOwners.lookup_append_new_cell,frontier] at present
  by_cases fresh : query = before.cells.length
  · simp only [ite_eq_left fresh,Option.some.injEq] at present
    exact Or.inr ⟨fresh,present.symm⟩
  · simp only [ite_eq_right fresh] at present
    change CellOwners.lookup (before.cells.set cell none) query = some value at present
    by_cases outgoing : query = cell
    · subst query
      rw [CellOwners.lookup_set_here _ cell none inside] at present
      cases present
    · rw [CellOwners.lookup_set_elsewhere _ cell query none (Ne.symm outgoing)] at present
      exact Or.inl present

theorem actual_child_entry_canonical_children_keep_their_original_bounded_roles
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    ∀ child, child ∈ canonicalRoots entered → child ∈ canonicalRoots before ∧ child < before.cells.length := by
  have rows := actual_entry_preserves_every_canonical_and_live_field_for_any_return_site cfg target (.peer request) _ entered actual
  have canonical (query : Target) : (entered.rows query).canonical = (before.rows query).canonical := (rows query).1
  have same : canonicalRoots entered = canonicalRoots before := by simp only [canonicalRoots,canonical]
  intro child member
  rw [same] at member
  exact ⟨member,valid_source_places_every_canonical_child_before_the_fresh_invocation cfg before valid child member⟩

theorem actual_child_entry_adds_no_parent_role_except_the_fresh_argument
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (authority : Authority cfg request before) (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    ∀ parent, parent ∈ parentRoots entered → parent = before.cells.length ∨ parent ∈ parentRoots before := by
  let source := releaseInput cfg request remaining cell target before
  have idle : (source.tasks source.selected).callback = none := by
    simpa only [source,releaseInput,dequeued,setTask,selected,↓reduceIte] using authority.idle
  have additions := actual_entry_adds_exactly_two_current_invocation_roots_for_any_return_site cfg target (.peer request) source entered idle actual
  have debt := actual_needs_pop_dequeue_has_exactly_one_root_occurrence_debt cfg request remaining cell before authority actualPosition
  have sourceRoots : roots source = roots (dequeued request remaining before) := rfl
  have frontier : source.cells.length = before.cells.length := List.length_set
  have rows := actual_entry_preserves_every_canonical_and_live_field_for_any_return_site cfg target (.peer request) source entered actual
  have canonicalRows (query : Target) : (entered.rows query).canonical = (before.rows query).canonical := (rows query).1
  have canonical : canonicalRoots entered = canonicalRoots before := by simp only [canonicalRoots,canonicalRows]
  intro parent member
  by_cases fresh : parent = before.cells.length
  · exact Or.inl fresh
  · have added := additions parent
    rw [sourceRoots,frontier,ite_eq_right fresh,Nat.add_zero] at added
    have removed := debt parent
    rw [← added] at removed
    change OwnershipCounters.occurrences parent (canonicalRoots before ++ parentRoots before) =
      OwnershipCounters.occurrences parent (canonicalRoots entered ++ parentRoots entered) + _ at removed
    rw [canonical] at removed
    simp only [CounterRelease.occurrences_append] at removed
    have nonzero : OwnershipCounters.occurrences parent (parentRoots entered) ≠ 0 :=
      fun zero => ((OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero) member
    have positive : 0 < OwnershipCounters.occurrences parent (parentRoots before) := by omega
    exact Or.inr (OwnershipCounters.positive_occurrences_witness_membership parent (parentRoots before) positive)


theorem actual_fresh_peer_child_preserves_the_complete_current_domain
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (selected : before.selected = request.peer)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    MultiTargetInvariant.domain cfg entered = true := by
  let source := releaseInput cfg request remaining cell target before
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) source entered actual
  have metadata := actual_fresh_entry_publishes_readonly_and_keeps_current_request_and_return_records cfg target (.peer request) source entered actual
  have sourceSelected : source.selected = request.peer := selected
  have frontier : source.cells.length = before.cells.length := List.length_set
  have length : entered.cells.length = before.cells.length+1 := by rw [footprint.arena,List.length_append,List.length_cons,List.length_nil,frontier]
  have original := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original ⊢
  have contexts (task : Fin 2) : (entered.tasks task).context =
      if task = request.peer then { (before.tasks task).context with cells := remaining,releases := [] } else (before.tasks task).context := by
    by_cases peer : task = request.peer
    · subst task
      have kept := footprint.selectedContext
      simpa only [source,releaseInput,dequeued,setTask,selected,↓reduceIte] using kept
    · have kept := footprint.otherTasks task (by rw [sourceSelected]; exact peer)
      simp only [ite_eq_right peer]
      simpa only [source,releaseInput,dequeued,setTask,peer,↓reduceIte] using congrArg MultiTargetFinalization.Task.context kept
  have observers (task : Fin 2) : (entered.tasks task).argumentObserver = (before.tasks task).argumentObserver := by
    by_cases peer : task = request.peer
    · subst task
      have kept := footprint.selectedObserver
      simpa only [source,releaseInput,dequeued,setTask,selected,↓reduceIte] using kept
    · have kept := footprint.otherTasks task (by rw [sourceSelected]; exact peer)
      simpa only [source,releaseInput,dequeued,setTask,peer,↓reduceIte] using congrArg MultiTargetFinalization.Task.argumentObserver kept
  have bound (observer : Option Nat) (old : MultiTargetInvariant.observerBound before observer = true) :
      MultiTargetInvariant.observerBound entered observer = true :=
    MultiTargetGuestGuards.allocated_observer_bounds_survive_arena_growth before entered observer (by omega) old
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply CellArenaLaws.payload_lookups_imply_all_cells entered.cells _ rfl
    intro query value present
    rcases every_actual_child_entry_payload_is_retained_from_source_or_the_fresh_argument cfg request remaining cell target before entered loaded actual query value present with old | ⟨_fresh,newValue⟩
    · exact CellArenaLaws.all_cells_implies_payload_lookup before.cells _ original.1.1.1.1 query value old
    · subst value
      simp only [admitted_full_handles_resolve_to_their_own_target_rows,Option.isSome_some]
  · apply List.all_eq_true.mpr
    intro query member
    apply List.all_eq_true.mpr
    intro child childMember
    have canonical := (actual_entry_preserves_every_canonical_and_live_field_for_any_return_site cfg target (.peer request) source entered actual query).1
    have originalMember : child ∈ (before.rows query).canonical.getD [] := by rw [canonical] at childMember; exact childMember
    have plain := List.all_eq_true.mp (List.all_eq_true.mp original.1.1.1.2 query member) child originalMember
    have canonicalMember : child ∈ canonicalRoots entered := List.mem_flatMap.mpr ⟨query,member,childMember⟩
    have inside := (actual_child_entry_canonical_children_keep_their_original_bounded_roles cfg request remaining cell target before entered valid actual child canonicalMember).2
    have notFresh : child ≠ source.cells.length := by rw [frontier]; exact Nat.ne_of_lt inside
    have distinct : cell ≠ child := by intro same; rw [← same,loaded] at plain; cases plain
    rw [footprint.arena,CellOwners.lookup_append_new_cell,ite_eq_right notFresh]
    change MixedLifetime.noStrongPayload (CellOwners.lookup (before.cells.set cell none) child) = true
    rw [CellOwners.lookup_set_elsewhere _ cell child none distinct]
    exact plain
  · rw [metadata.1]
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨decide_eq_true (by rw [frontier,length]; omega),?_⟩
    change before.readonly.all (fun identity => decide (identity < entered.cells.length)) = true
    apply List.all_eq_true.mpr
    intro identity member
    have inside := of_decide_eq_true (List.all_eq_true.mp original.1.1.2 identity member)
    apply decide_eq_true
    rw [length]; omega
  · apply List.all_eq_true.mpr
    intro task member
    have old := List.all_eq_true.mp original.1.2 task member
    simp only [Bool.and_eq_true] at old ⊢
    refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
    · rw [observers]; exact bound _ old.1.1.1.1
    · have shape := of_decide_eq_true old.1.1.1.2
      apply decide_eq_true
      by_cases peer : task = request.peer
      · simp only [contexts,ite_eq_left peer]
        exact ⟨shape.1,True.intro⟩
      · simp only [contexts,ite_eq_right peer]; exact shape
    · have bounded := bound _ old.1.1.2
      by_cases peer : task = request.peer <;> simpa only [contexts,peer,↓reduceIte] using bounded
    · by_cases peer : task = request.peer <;> simpa only [contexts,peer,↓reduceIte] using old.1.2
    · by_cases peer : task = request.peer <;> simpa only [contexts,peer,↓reduceIte] using old.2
  · change (parentRoots entered).all (fun parent => (canonicalRoots entered).all fun child => decide (parent ≠ child)) = true
    apply List.all_eq_true.mpr
    intro parent parentMember
    apply List.all_eq_true.mpr
    intro child childMember
    have childSource := actual_child_entry_canonical_children_keep_their_original_bounded_roles cfg request remaining cell target before entered valid actual child childMember
    rcases actual_child_entry_adds_no_parent_role_except_the_fresh_argument cfg request remaining cell target before entered authority selected actualPosition actual parent parentMember with fresh | oldParent
    · apply decide_eq_true
      rw [fresh]
      exact Ne.symm (Nat.ne_of_lt childSource.2)
    · exact List.all_eq_true.mp (List.all_eq_true.mp original.2 parent oldParent) child childSource.1

end PerlLocal.MultiTargetFreshEntryDomain
