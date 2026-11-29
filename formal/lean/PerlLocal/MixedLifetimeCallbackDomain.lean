import PerlLocal.MixedLifetimeFinalizationOwnership
import PerlLocal.MixedLifetimeScopes

/-! The callback payload/capability domain is distinct from target accounting.
Argument-local cells can become captures, so they carry parent-role authority. -/
namespace PerlLocal.MixedLifetimeCallbackDomain
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws

def parentRoles (runtime : Runtime size) : List Nat :=
  parentCells runtime.memory ++ continuationRoots runtime

structure Domain (cfg : Config) (runtime : Runtime size) : Prop where
  admitted : runtime.memory.cells.all (fun entry => match entry with
    | some (.strong target) => decide (target = cfg.target) | _ => true) = true
  children : (childCells runtime.memory).all
    (fun cell => noStrongPayload (CellOwners.lookup runtime.memory.cells cell)) = true
  separated : (parentRoles runtime).all (fun parent =>
    (childCells runtime.memory).all (fun child => decide (parent ≠ child))) = true
  readonlyBounded : runtime.readonly.all (fun cell => decide (cell < runtime.memory.cells.length)) = true

theorem counted_retained_extended_root_has_an_actual_payload (cfg : Config) (ancestors : List Nat) (runtime : Runtime size)
    (counted : ∀ cell, OwnershipCounters.get cfg.keys runtime.memory.holders cell =
      OwnershipCounters.occurrences cell (ancestors ++ MixedLifetimeFinalization.roots runtime))
    (coherent : CellArenaLaws.Coherent cfg.keys runtime.memory.cells runtime.memory.holders)
    (cell : Nat) (member : cell ∈ MixedLifetimeFinalization.roots runtime) :
    ∃ value, CellOwners.lookup runtime.memory.cells cell = some value := by
  have nonzero : OwnershipCounters.occurrences cell (MixedLifetimeFinalization.roots runtime) ≠ 0 := by
    intro zero
    exact (OwnershipCounters.occurrences_zero_iff_absent cell (MixedLifetimeFinalization.roots runtime)).mp zero member
  have positive : 0 < OwnershipCounters.get cfg.keys runtime.memory.holders cell := by
    rw [counted,CounterRelease.occurrences_append]; omega
  have occupied := (coherent cell).trans (decide_eq_true positive)
  cases loaded : CellOwners.lookup runtime.memory.cells cell with
  | none => rw [loaded] at occupied; cases occupied
  | some value => exact ⟨value, rfl⟩

theorem framed_retained_extended_root_has_an_actual_payload (cfg : Config) (ancestors : List Nat) (runtime : Runtime size)
    (valid : FramedOwnership cfg ancestors runtime) (cell : Nat) (member : cell ∈ MixedLifetimeFinalization.roots runtime) :
    ∃ value, CellOwners.lookup runtime.memory.cells cell = some value :=
  counted_retained_extended_root_has_an_actual_payload cfg ancestors runtime valid.counted valid.occupied cell member

theorem retained_extended_root_has_an_actual_payload (cfg : Config) (runtime : Runtime size)
    (valid : Ownership cfg runtime) (cell : Nat) (member : cell ∈ MixedLifetimeFinalization.roots runtime) :
    ∃ value, CellOwners.lookup runtime.memory.cells cell = some value :=
  framed_retained_extended_root_has_an_actual_payload cfg [] runtime valid cell member

theorem a_plain_child_is_inside_the_existing_arena (cfg : Config) (runtime : Runtime size)
    (valid : Domain cfg runtime) (cell : Nat) (member : cell ∈ childCells runtime.memory) :
    cell < runtime.memory.cells.length := by
  have plain := List.all_eq_true.mp valid.children cell member
  cases loaded : CellOwners.lookup runtime.memory.cells cell with
  | none => rw [loaded] at plain; cases plain
  | some value => exact CellOwners.occupied_location_is_within_table _ cell value loaded

theorem counted_erasure_preserves_the_supported_callback_domain (cfg : Config) (ancestors : List Nat)
    (before after : Runtime size) (valid : Domain cfg before)
    (counted : ∀ cell, OwnershipCounters.get cfg.keys after.memory.holders cell =
      OwnershipCounters.occurrences cell (ancestors ++ MixedLifetimeFinalization.roots after))
    (coherent : CellArenaLaws.Coherent cfg.keys after.memory.cells after.memory.holders)
    (subheap : CellArenaLaws.Subheap before.memory.cells after.memory.cells)
    (parents : ∀ cell, cell ∈ parentRoles after → cell ∈ parentRoles before)
    (children : ∀ cell, cell ∈ childCells after.memory → cell ∈ childCells before.memory)
    (readonly : ∀ cell, cell ∈ after.readonly → cell ∈ before.readonly)
    (length : before.memory.cells.length ≤ after.memory.cells.length) : Domain cfg after := by
  refine ⟨CellArenaLaws.erasure_preserves_all_scalar_admission _ _ _ rfl valid.admitted subheap, ?_, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro cell member
    have root : cell ∈ MixedLifetimeFinalization.roots after := List.mem_append.mpr (Or.inl
      (MixedLifetimeScopes.child_role_is_a_retained_cell_root after.memory cell member))
    rcases counted_retained_extended_root_has_an_actual_payload cfg ancestors after counted coherent cell root with ⟨value, loaded⟩
    have old := subheap cell value loaded
    have plain := List.all_eq_true.mp valid.children cell (children cell member)
    rw [old] at plain
    rw [loaded]; exact plain
  · apply List.all_eq_true.mpr
    intro parent member
    have prior := List.all_eq_true.mp valid.separated parent (parents parent member)
    apply List.all_eq_true.mpr
    intro child member
    exact List.all_eq_true.mp prior child (children child member)
  · apply List.all_eq_true.mpr
    intro cell member
    have old : cell < before.memory.cells.length := of_decide_eq_true
      (List.all_eq_true.mp valid.readonlyBounded cell (readonly cell member))
    exact decide_eq_true (Nat.lt_of_lt_of_le old length)

theorem framed_erasure_preserves_the_supported_callback_domain (cfg : Config) (ancestors : List Nat)
    (before after : Runtime size) (valid : Domain cfg before) (ownership : FramedOwnership cfg ancestors after)
    (subheap : CellArenaLaws.Subheap before.memory.cells after.memory.cells)
    (parents : ∀ cell, cell ∈ parentRoles after → cell ∈ parentRoles before)
    (children : ∀ cell, cell ∈ childCells after.memory → cell ∈ childCells before.memory)
    (readonly : ∀ cell, cell ∈ after.readonly → cell ∈ before.readonly)
    (length : before.memory.cells.length ≤ after.memory.cells.length) : Domain cfg after :=
  counted_erasure_preserves_the_supported_callback_domain cfg ancestors before after valid
    ownership.counted ownership.occupied subheap parents children readonly length

theorem erasure_preserves_the_supported_callback_domain (cfg : Config)
    (before after : Runtime size) (valid : Domain cfg before) (ownership : Ownership cfg after)
    (subheap : CellArenaLaws.Subheap before.memory.cells after.memory.cells)
    (parents : ∀ cell, cell ∈ parentRoles after → cell ∈ parentRoles before)
    (children : ∀ cell, cell ∈ childCells after.memory → cell ∈ childCells before.memory)
    (readonly : ∀ cell, cell ∈ after.readonly → cell ∈ before.readonly)
    (length : before.memory.cells.length ≤ after.memory.cells.length) : Domain cfg after :=
  framed_erasure_preserves_the_supported_callback_domain cfg [] before after valid ownership subheap parents children readonly length

theorem fresh_scalar_publication_preserves_the_supported_domain (cfg : Config)
    (before after : Runtime size) (value : WeakSlots.Value) (valid : Domain cfg before)
    (cells : after.memory.cells = before.memory.cells ++ [some value])
    (admitted : (match value with | .strong target => decide (target = cfg.target) | _ => true) = true)
    (children : childCells after.memory = childCells before.memory)
    (parents : ∀ cell, cell ∈ parentRoles after → cell ∈ parentRoles before ∨ cell = before.memory.cells.length)
    (readonly : ∀ cell, cell ∈ after.readonly → cell ∈ before.readonly ∨ cell = before.memory.cells.length) : Domain cfg after := by
  have length : after.memory.cells.length = before.memory.cells.length + 1 := by rw [cells, List.length_append]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cells, List.all_append, valid.admitted]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and]
    cases value <;> exact admitted
  · rw [children]
    apply List.all_eq_true.mpr
    intro cell member
    have inside := a_plain_child_is_inside_the_existing_arena cfg before valid cell member
    have different : cell ≠ before.memory.cells.length := by omega
    rw [cells, CellOwners.lookup_append_new_cell, ite_eq_right different]
    exact List.all_eq_true.mp valid.children cell member
  · rw [children]
    apply List.all_eq_true.mpr
    intro parent member
    rcases parents parent member with old | fresh
    · exact List.all_eq_true.mp valid.separated parent old
    · subst parent
      apply List.all_eq_true.mpr
      intro child member
      have inside := a_plain_child_is_inside_the_existing_arena cfg before valid child member
      exact decide_eq_true (by omega)
  · apply List.all_eq_true.mpr
    intro cell member
    rw [length]
    rcases readonly cell member with old | fresh
    · have inside : cell < before.memory.cells.length := of_decide_eq_true
        (List.all_eq_true.mp valid.readonlyBounded cell old)
      exact decide_eq_true (by omega)
    · subst cell; exact decide_eq_true (by omega)


theorem plain_text_assignment_preserves_the_supported_domain (cfg : Config)
    (runtime : Runtime size) (cell : Nat) (old : WeakSlots.Value) (text : String)
    (valid : Domain cfg runtime) (loaded : CellOwners.lookup runtime.memory.cells cell = some old) :
    Domain cfg { runtime with memory := { runtime.memory with cells := runtime.memory.cells.set cell (some (.text text)) } } := by
  refine ⟨CellArenaLaws.occupied_replacement_preserves_scalar_admission runtime.memory.cells cell old (.text text) _ loaded rfl valid.admitted rfl,
    ?_, valid.separated, ?_⟩
  · apply List.all_eq_true.mpr
    intro child member
    change noStrongPayload (CellOwners.lookup (runtime.memory.cells.set cell (some (.text text))) child) = true
    by_cases same : child = cell
    · subst child
      rw [CellOwners.lookup_set_here _ _ _ (CellOwners.occupied_location_is_within_table _ cell old loaded)]
      rfl
    · rw [CellOwners.lookup_set_elsewhere _ cell child (some (.text text)) (Ne.symm same)]
      exact List.all_eq_true.mp valid.children child member
  · change runtime.readonly.all (fun child => decide (child < (runtime.memory.cells.set cell (some (.text text))).length)) = true
    rw [List.length_set]
    exact valid.readonlyBounded

theorem nonzero_occurrence_identifies_a_member (cell : Nat) (cells : List Nat)
    (positive : OwnershipCounters.occurrences cell cells ≠ 0) : cell ∈ cells := by
  induction cells with
  | nil => exact False.elim (positive rfl)
  | cons head rest ih =>
      by_cases same : cell = head
      · exact List.mem_cons.mpr (Or.inl same)
      · simp only [OwnershipCounters.occurrences, ite_eq_right same, Nat.zero_add] at positive
        exact List.mem_cons_of_mem _ (ih positive)

theorem fresh_occurrence_delta_adds_no_other_capability (before after : List Nat) (fresh cell : Nat)
    (delta : OwnershipCounters.occurrences cell after = OwnershipCounters.occurrences cell before + if cell = fresh then 1 else 0)
    (member : cell ∈ after) : cell ∈ before ∨ cell = fresh := by
  by_cases same : cell = fresh
  · exact Or.inr same
  · apply Or.inl
    apply nonzero_occurrence_identifies_a_member cell before
    intro zero
    have absent : OwnershipCounters.occurrences cell after = 0 := by rw [zero, ite_eq_right same] at delta; exact delta
    exact (OwnershipCounters.occurrences_zero_iff_absent cell after).mp absent member

local instance lawfulNatEquality : LawfulBEq Nat where
  rfl := by intro value; exact (Nat.beq_eq_true_eq _ _).mpr rfl
  eq_of_beq := by intro left right same; exact (Nat.beq_eq_true_eq _ _).mp same

theorem bounded_readonly_metadata_cannot_mark_the_next_fresh_cell (cfg : Config)
    (runtime : Runtime size) (valid : Domain cfg runtime) : writable runtime runtime.memory.cells.length = true := by
  have absent : runtime.memory.cells.length ∉ runtime.readonly := by
    intro member
    have inside : runtime.memory.cells.length < runtime.memory.cells.length := of_decide_eq_true
      (List.all_eq_true.mp valid.readonlyBounded _ member)
    exact Nat.lt_irrefl _ inside
  have notContains : runtime.readonly.contains runtime.memory.cells.length = false := by
    apply Bool.eq_false_iff.mpr
    intro present
    exact absent (List.contains_iff_mem.mp present)
  simp only [writable, notContains, Bool.not_false]


theorem actual_callback_entry_preserves_the_supported_domain (cfg : Config)
    (runtime after : Runtime size) (valid : Domain cfg runtime)
    (completed : beginEpisode cfg runtime = some after) : Domain cfg after := by
  rw [MixedLifetimeFinalizationOwnership.actual_episode_has_the_concrete_ownership_publication cfg runtime after completed]
  apply fresh_scalar_publication_preserves_the_supported_domain cfg runtime (MixedLifetimeFinalizationOwnership.opened cfg runtime) (.strong cfg.target) valid rfl (by exact decide_eq_true rfl) rfl
  · intro cell member
    simp only [parentRoles, continuationRoots, MixedLifetimeFinalizationOwnership.opened,
      Option.toList_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with native | ((fresh | fresh) | saved)
    · exact Or.inl (List.mem_append.mpr (Or.inl native))
    · exact Or.inr fresh
    · exact Or.inr fresh
    · exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr saved))))
  · intro cell member
    rcases List.mem_cons.mp member with fresh | old
    · exact Or.inr fresh
    · exact Or.inl old

theorem actual_local_argument_entry_preserves_the_supported_domain (cfg : Config)
    (runtime after : Runtime size) (text : String) (valid : Domain cfg runtime)
    (completed : localArgument cfg text runtime = some after) : Domain cfg after := by
  cases arguments : runtime.arguments with
  | nil => simp only [localArgument, arguments] at completed; cases completed
  | cons previous rest =>
      simp only [localArgument, arguments, Bind.bind, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, allocated, freshened, same⟩
      cases same
      rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication cfg runtime.memory allocated (.text text) freshened]
      let result : Runtime size := { runtime with
        memory := { runtime.memory with
          cells := runtime.memory.cells ++ [some (.text text)]
          holders := OwnershipCounters.acquire cfg.keys runtime.memory.holders runtime.memory.cells.length }
        arguments := runtime.memory.cells.length :: rest
        argumentFrames := previous :: runtime.argumentFrames }
      change Domain cfg result
      apply fresh_scalar_publication_preserves_the_supported_domain cfg runtime result (.text text) valid rfl rfl rfl
      · intro cell member
        apply fresh_occurrence_delta_adds_no_other_capability (parentRoles runtime) _ runtime.memory.cells.length cell ?_ member
        simp only [parentRoles, parentCells, continuationRoots, result, arguments, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
        omega
      · intro cell member
        exact Or.inl member

end PerlLocal.MixedLifetimeCallbackDomain
