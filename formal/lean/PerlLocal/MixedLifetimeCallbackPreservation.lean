import PerlLocal.MixedLifetimeFinalizationOwnership
import PerlLocal.MixedLifetimeCallbackCursor

/-! Generic callback primitives preserve maintained ownership. Intermediate
cell removal carries one real holder debt; ticket metadata never adds owners. -/
namespace PerlLocal.MixedLifetimeCallbackPreservation
open MixedLifetime MixedLifetimePreservation
open MixedLifetimeFinalization MixedLifetimeFinalizationLaws

theorem active_dispatch_changes_only_the_object_counter (cfg : Config)
    (runtime after : Runtime size) (value : WeakSlots.Value)
    (active : runtime.active.isSome = true) (completed : dispatch cfg value runtime = some after) :
    ∃ counter, after = { runtime with memory := { runtime.memory with objects := counter } } ∧
      OwnershipCounters.get TargetLifetime.encoding counter () + WeakSlots.owns cfg.target value =
        OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () := by
  cases value with
  | undef | text _ | weak _ =>
      cases completed
      exact ⟨runtime.memory.objects, rfl, rfl⟩
  | strong target =>
      simp only [dispatch] at completed
      split at completed
      · rename_i correct
        simp only [Bind.bind, Option.bind_eq_some_iff] at completed
        rcases completed with ⟨⟨counter, last⟩, released, completed⟩
        have delta := (OwnershipCounters.successful_release_decrements_exactly_one_count
          TargetLifetime.encoding runtime.memory.objects counter () last released).2.1 ()
        simp only [↓reduceIte] at delta
        cases last <;> simp only [Bool.false_eq_true, ↓reduceIte, active] at completed
        all_goals
          cases completed
          exact ⟨counter, rfl, by simpa only [WeakSlots.owns, correct, ↓reduceIte] using delta⟩
      · cases completed

theorem task_and_canonical_inventory_determine_extended_roots (runtime : Runtime size)
    (memory : State size) (tasks : memory.tasks = runtime.memory.tasks)
    (canonical : memory.canonical = runtime.memory.canonical) :
    MixedLifetimeFinalization.roots { runtime with memory } = MixedLifetimeFinalization.roots runtime := by
  simp only [MixedLifetimeFinalization.roots, continuationRoots, MixedLifetime.roots]
  rw [tasks, canonical]

theorem framed_active_cell_release_restores_exact_ownership (cfg : Config) (ancestors : List Nat)
    (runtime after : Runtime size) (cell : Nat)
    (memory : CellArenaLaws.Coherent cfg.keys runtime.memory.cells runtime.memory.holders)
    (pending : ∀ query, OwnershipCounters.get cfg.keys runtime.memory.holders query =
      OwnershipCounters.occurrences query (ancestors ++ MixedLifetimeFinalization.roots runtime) + if query = cell then 1 else 0)
    (objects : OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = MixedLifetime.owners cfg runtime.memory)
    (active : runtime.active.isSome = true) (alive : runtime.memory.registry cfg.target = true)
    (canonical : runtime.memory.canonical.isSome = true)
    (completed : dropCell cfg cell runtime = some after) : FramedOwnership cfg ancestors after := by
  unfold dropCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨detachedMemory, old⟩, detached, completed⟩
  let staged : Runtime size := { runtime with memory := detachedMemory }
  have safe := actual_detachment_keeps_occupancy_and_exact_delta cfg runtime.memory detachedMemory cell old memory detached
  have control := MixedLifetimeLaws.scalar_detachment_keeps_control cfg cell runtime.memory detachedMemory old detached
  have publication : ∃ counter, after = { staged with memory := { staged.memory with objects := counter } } ∧
      OwnershipCounters.get TargetLifetime.encoding counter () + CellArenaLaws.detachedOwner cfg.target old =
        OwnershipCounters.get TargetLifetime.encoding detachedMemory.objects () := by
    cases old with
    | none =>
        cases completed
        exact ⟨detachedMemory.objects, rfl, rfl⟩
    | some value =>
        rcases active_dispatch_changes_only_the_object_counter cfg staged after value active completed with ⟨counter, same, delta⟩
        exact ⟨counter, same, delta⟩
  rcases publication with ⟨counter, same, counterDelta⟩
  subst after
  have sameRoots := task_and_canonical_inventory_determine_extended_roots runtime detachedMemory control.1 control.2.2.2.1
  have ownerGap : MixedLifetime.owners cfg runtime.memory = MixedLifetime.owners cfg detachedMemory +
      CellArenaLaws.detachedOwner cfg.target old := by
    have actual := safe.2.2 cfg.target
    unfold MixedLifetime.owners
    rw [control.1]
    omega
  have exactObjects : OwnershipCounters.get TargetLifetime.encoding counter () = MixedLifetime.owners cfg detachedMemory := by
    rw [control.2.1, objects] at counterDelta
    omega
  refine ⟨?_, safe.1, exactObjects, ?_, ?_⟩
  · intro query
    change OwnershipCounters.get cfg.keys detachedMemory.holders query =
      OwnershipCounters.occurrences query (ancestors ++ MixedLifetimeFinalization.roots staged)
    rw [sameRoots]
    have before := pending query
    have delta := safe.2.1 query
    omega
  · change detachedMemory.registry cfg.target = decide (0 < MixedLifetime.owners cfg detachedMemory ∨ runtime.active.isSome = true)
    rw [control.2.2.1, alive]
    exact (decide_eq_true (Or.inr active)).symm
  · change detachedMemory.canonical.isSome = detachedMemory.registry cfg.target
    rw [control.2.2.2.1, control.2.2.1]
    exact canonical.trans alive.symm


theorem active_cell_release_restores_exact_ownership (cfg : Config)
    (runtime after : Runtime size) (cell : Nat)
    (memory : CellArenaLaws.Coherent cfg.keys runtime.memory.cells runtime.memory.holders)
    (pending : ∀ query, OwnershipCounters.get cfg.keys runtime.memory.holders query =
      OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots runtime) + if query = cell then 1 else 0)
    (objects : OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = MixedLifetime.owners cfg runtime.memory)
    (active : runtime.active.isSome = true) (alive : runtime.memory.registry cfg.target = true)
    (canonical : runtime.memory.canonical.isSome = true)
    (completed : dropCell cfg cell runtime = some after) : Ownership cfg after :=
  framed_active_cell_release_restores_exact_ownership cfg [] runtime after cell memory pending objects active alive canonical completed

theorem task_update_with_the_same_roots_keeps_global_inventory (state : State size)
    (next : MixedLifetime.Task) (same : next.roots = (state.tasks state.selected).roots) :
    MixedLifetime.roots (setTask state next) = MixedLifetime.roots state := by
  have fields := updated_task_keeps_a_field state next (·.roots) same
  unfold MixedLifetime.roots
  congr 1
  apply congrArg (fun f => (List.finRange size).flatMap f)
  funext who
  exact fields who

theorem rescuing_an_actual_argument_value_preserves_exact_ownership (cfg : Config)
    (runtime after : Runtime size) (valid : Ownership cfg runtime)
    (active : runtime.active.isSome = true) (completed : rescueValue cfg runtime = some after) : Ownership cfg after := by
  unfold rescueValue at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨value, _, acquired, acquisition, same⟩
  let copied := WeakSlots.copyValue runtime.memory.registry value
  have acquiredEq := acquisition_changes_only_the_target_counter cfg runtime.memory acquired copied acquisition
  have acquiredCount := acquired_counter_matches_incoming_strong_occurrence cfg runtime.memory acquired copied acquisition
  rw [acquiredEq] at acquiredCount
  cases same
  rw [acquiredEq]
  let next : MixedLifetime.Task := { runtime.memory.tasks runtime.memory.selected with
    copies := copied :: (runtime.memory.tasks runtime.memory.selected).copies }
  let publishedMemory := setTask runtime.memory next
  let result : Runtime size := { runtime with memory := { publishedMemory with objects := acquiredObjects copied runtime.memory.objects } }
  change Ownership cfg result
  have baseRoots := task_update_with_the_same_roots_keeps_global_inventory runtime.memory next rfl
  have rootSame : MixedLifetimeFinalization.roots result = MixedLifetimeFinalization.roots runtime := by
    change MixedLifetime.roots publishedMemory ++ continuationRoots runtime = _
    rw [baseRoots]
    rfl
  have ownerDelta : MixedLifetime.owners cfg result.memory = MixedLifetime.owners cfg runtime.memory + WeakSlots.owns cfg.target copied := by
    have balance := task_update_object_balance cfg runtime.memory next
    have frames : next.frameOwners = (runtime.memory.tasks runtime.memory.selected).frameOwners := rfl
    have copies : WeakSlots.count cfg.target next.copies = WeakSlots.owns cfg.target copied +
        WeakSlots.count cfg.target (runtime.memory.tasks runtime.memory.selected).copies := rfl
    rw [frames, copies] at balance
    change MixedLifetime.owners cfg result.memory + _ = _ at balance
    omega
  have alive : runtime.memory.registry cfg.target = true := valid.live.trans (decide_eq_true (Or.inr active))
  refine ⟨?_, valid.occupied, ?_, ?_, valid.canonical⟩
  · intro query
    change OwnershipCounters.get cfg.keys runtime.memory.holders query = _
    rw [rootSame]; exact valid.counted query
  · change OwnershipCounters.get TargetLifetime.encoding (acquiredObjects copied runtime.memory.objects) () = _
    rw [acquiredCount, valid.objects, ownerDelta]
  · change runtime.memory.registry cfg.target = decide (0 < MixedLifetime.owners cfg result.memory ∨ runtime.active.isSome = true)
    exact alive.trans (decide_eq_true (Or.inr active)).symm


theorem capture_register_adds_one_actual_cell_holder (state : State size) (cell query : Nat) :
    holders (setTask state { state.tasks state.selected with captured := cell :: (state.tasks state.selected).captured }) query =
      holders state query + if query = cell then 1 else 0 := by
  let next : MixedLifetime.Task := { state.tasks state.selected with captured := cell :: (state.tasks state.selected).captured }
  have balance := task_update_holder_balance state next query
  have roots : OwnershipCounters.occurrences query next.roots = OwnershipCounters.occurrences query (state.tasks state.selected).roots +
      if query = cell then 1 else 0 := by
    simp only [next, MixedLifetime.Task.roots, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
    omega
  rw [roots] at balance
  change holders (setTask state next) query = holders state query + if query = cell then 1 else 0
  omega

theorem rescuing_an_actual_argument_cell_preserves_exact_ownership (cfg : Config)
    (runtime after : Runtime size) (valid : Ownership cfg runtime)
    (completed : rescueCell cfg runtime = some after) : Ownership cfg after := by
  unfold rescueCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨cell, _, value, loaded, same⟩
  cases same
  let next : MixedLifetime.Task := { runtime.memory.tasks runtime.memory.selected with
    captured := cell :: (runtime.memory.tasks runtime.memory.selected).captured }
  let result : Runtime size := { runtime with memory := { setTask runtime.memory next with
    holders := OwnershipCounters.acquire cfg.keys runtime.memory.holders cell } }
  change Ownership cfg result
  have rootDelta : ∀ query, OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots result) =
      OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots runtime) + if query = cell then 1 else 0 := by
    intro query
    have delta := capture_register_adds_one_actual_cell_holder runtime.memory cell query
    change OwnershipCounters.occurrences query (MixedLifetime.roots (setTask runtime.memory next)) =
      OwnershipCounters.occurrences query (MixedLifetime.roots runtime.memory) + (if query = cell then 1 else 0) at delta
    simp only [MixedLifetimeFinalization.roots, CounterRelease.occurrences_append]
    change OwnershipCounters.occurrences query (MixedLifetime.roots (setTask runtime.memory next)) +
      OwnershipCounters.occurrences query (continuationRoots runtime) = _
    rw [delta]
    omega
  have sameOwners : MixedLifetime.owners cfg result.memory = MixedLifetime.owners cfg runtime.memory := by
    have balance := task_update_object_balance cfg runtime.memory next
    change MixedLifetime.owners cfg result.memory + _ = MixedLifetime.owners cfg runtime.memory +
      ((runtime.memory.tasks runtime.memory.selected).frameOwners + WeakSlots.count cfg.target (runtime.memory.tasks runtime.memory.selected).copies) at balance
    omega
  have positive : 0 < OwnershipCounters.get cfg.keys runtime.memory.holders cell :=
    of_decide_eq_true ((valid.occupied cell).symm.trans (by rw [loaded]; rfl))
  refine ⟨?_, ?_, ?_, ?_, valid.canonical⟩
  · intro query
    change OwnershipCounters.get cfg.keys (OwnershipCounters.acquire cfg.keys runtime.memory.holders cell) query = _
    simp only [List.nil_append]
    rw [OwnershipCounters.acquiring_updates_exactly_one_count, valid.counted, List.nil_append, rootDelta]
  · intro query
    change (CellOwners.lookup runtime.memory.cells query).isSome =
      decide (0 < OwnershipCounters.get cfg.keys (OwnershipCounters.acquire cfg.keys runtime.memory.holders cell) query)
    rw [OwnershipCounters.acquiring_updates_exactly_one_count]
    by_cases same : query = cell
    · subst query
      rw [loaded]
      simp only [↓reduceIte]
      exact (decide_eq_true (by omega)).symm
    · rw [ite_eq_right same, Nat.add_zero]; exact valid.occupied query
  · change OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = _
    rw [sameOwners]; exact valid.objects
  · change runtime.memory.registry cfg.target = decide (0 < MixedLifetime.owners cfg result.memory ∨ runtime.active.isSome = true)
    rw [sameOwners]; exact valid.live


theorem framed_observing_the_actual_argument_adds_no_ownership (cfg : Config) (retained : List Nat)
    (runtime after : Runtime size) (valid : FramedOwnership cfg retained runtime)
    (completed : observeArgument runtime = some after) : FramedOwnership cfg retained after := by
  unfold observeArgument at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨cell, _, value, _, same⟩
  cases same
  exact ⟨valid.counted, valid.occupied, valid.objects, valid.live, valid.canonical⟩

theorem observing_the_actual_argument_adds_no_ownership (cfg : Config)
    (runtime after : Runtime size) (valid : Ownership cfg runtime)
    (completed : observeArgument runtime = some after) : Ownership cfg after :=
  framed_observing_the_actual_argument_adds_no_ownership cfg [] runtime after valid completed

/-- The shared text-allocation kernel, independent of which actual binding or
argument operation publishes the fresh holder. Root lists are proof projections. -/
theorem framed_text_cell_publication_preserves_exact_ownership (cfg : Config)
    (beforeRoots afterRoots : List Nat) (before after : Runtime size) (text : String)
    (valid : FramedOwnership cfg beforeRoots before)
    (memory : after.memory = { before.memory with
      cells := before.memory.cells ++ [some (.text text)]
      holders := OwnershipCounters.acquire cfg.keys before.memory.holders before.memory.cells.length })
    (active : after.active = before.active)
    (roots : ∀ query, OwnershipCounters.occurrences query (afterRoots ++ MixedLifetimeFinalization.roots after) =
      OwnershipCounters.occurrences query (beforeRoots ++ MixedLifetimeFinalization.roots before) +
        if query = before.memory.cells.length then 1 else 0) :
    FramedOwnership cfg afterRoots after := by
  have ownersSame : MixedLifetime.owners cfg after.memory = MixedLifetime.owners cfg before.memory := by
    rw [memory]
    unfold MixedLifetime.owners
    rw [CellOwners.table_count_append]
    simp only [CellOwners.cellCount,WeakSlots.owns,Nat.add_zero]
  have absent : CellOwners.lookup before.memory.cells before.memory.cells.length = none := by
    simp only [CellOwners.lookup,List.getElem?_eq_none (Nat.le_refl _),Option.join_none]
  have zero : OwnershipCounters.get cfg.keys before.memory.holders before.memory.cells.length = 0 := by
    have notPositive : ¬ 0 < OwnershipCounters.get cfg.keys before.memory.holders before.memory.cells.length :=
      of_decide_eq_false ((valid.occupied before.memory.cells.length).symm.trans (by rw [absent]; rfl))
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro query
    rw [roots,memory]
    exact (OwnershipCounters.acquiring_updates_exactly_one_count cfg.keys before.memory.holders
      before.memory.cells.length query).trans (by rw [valid.counted])
  · intro query
    rw [memory]
    change (CellOwners.lookup (before.memory.cells ++ [some (.text text)]) query).isSome =
      decide (0 < OwnershipCounters.get cfg.keys
        (OwnershipCounters.acquire cfg.keys before.memory.holders before.memory.cells.length) query)
    rw [CellOwners.lookup_append_new_cell,OwnershipCounters.acquiring_updates_exactly_one_count]
    by_cases same : query = before.memory.cells.length
    · subst query; rw [ite_eq_left rfl,ite_eq_left rfl,zero]; rfl
    · rw [ite_eq_right same,ite_eq_right same,Nat.add_zero]; exact valid.occupied query
  · change OwnershipCounters.get TargetLifetime.encoding after.memory.objects () = _
    rw [ownersSame,memory]
    exact valid.objects
  · rw [ownersSame,active,memory]
    exact valid.live
  · rw [memory]
    exact valid.canonical

theorem framed_local_argument_rebinding_preserves_exact_ownership (cfg : Config) (ancestors : List Nat)
    (runtime after : Runtime size) (text : String) (valid : FramedOwnership cfg ancestors runtime)
    (completed : localArgument cfg text runtime = some after) : FramedOwnership cfg ancestors after := by
  cases arguments : runtime.arguments with
  | nil => simp only [localArgument, arguments] at completed; cases completed
  | cons previous rest =>
      simp only [localArgument, arguments, Bind.bind, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, allocated, freshened, same⟩
      cases same
      rw [fresh_cell_is_the_only_storage_publication cfg runtime.memory allocated (.text text) freshened]
      let memory : State size := { runtime.memory with
        cells := runtime.memory.cells ++ [some (.text text)]
        holders := OwnershipCounters.acquire cfg.keys runtime.memory.holders runtime.memory.cells.length }
      let result : Runtime size := { runtime with
        memory
        arguments := runtime.memory.cells.length :: rest
        argumentFrames := previous :: runtime.argumentFrames }
      change FramedOwnership cfg ancestors result
      have roots : ∀ query, OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots result) =
          OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots runtime) +
            if query = runtime.memory.cells.length then 1 else 0 := by
        intro query
        simp only [MixedLifetimeFinalization.roots, continuationRoots, result, memory,
          MixedLifetime.roots, arguments, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
        omega
      apply framed_text_cell_publication_preserves_exact_ownership cfg ancestors ancestors runtime result text valid rfl rfl
      intro query
      simp only [CounterRelease.occurrences_append,roots]
      omega


theorem local_argument_rebinding_preserves_exact_ownership (cfg : Config)
    (runtime after : Runtime size) (text : String) (valid : Ownership cfg runtime)
    (completed : localArgument cfg text runtime = some after) : Ownership cfg after :=
  framed_local_argument_rebinding_preserves_exact_ownership cfg [] runtime after text valid completed

theorem active_cell_release_changes_only_memory (cfg : Config)
    (runtime after : Runtime size) (cell : Nat) (active : runtime.active.isSome = true)
    (completed : dropCell cfg cell runtime = some after) :
    ∃ memory, after = { runtime with memory } := by
  unfold dropCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨memory, old⟩, _, completed⟩
  cases old with
  | none => cases completed; exact ⟨memory, rfl⟩
  | some value =>
      rcases active_dispatch_changes_only_the_object_counter cfg { runtime with memory } after value active completed with
        ⟨counter, same, _⟩
      exact ⟨{ memory with objects := counter }, same⟩

theorem removing_an_argument_publishes_one_holder_debt (runtime : Runtime size)
    (cell : Nat) (rest : List Nat) (arguments : runtime.arguments = cell :: rest) (query : Nat) :
    OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots { runtime with arguments := rest }) +
      (if query = cell then 1 else 0) = OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots runtime) := by
  simp only [MixedLifetimeFinalization.roots, continuationRoots, arguments,
    CounterRelease.occurrences_append, OwnershipCounters.occurrences]
  omega

theorem framed_clearing_argument_holders_preserves_exact_ownership (cfg : Config) (ancestors : List Nat)
    (fuel : Nat) (runtime after : Runtime size) (valid : FramedOwnership cfg ancestors runtime)
    (active : runtime.active.isSome = true) (completed : clearArguments cfg fuel runtime = some after) : FramedOwnership cfg ancestors after := by
  induction fuel generalizing runtime with
  | zero =>
      simp only [clearArguments] at completed
      split at completed
      · cases completed; exact valid
      · cases completed
  | succ fuel ih =>
      cases arguments : runtime.arguments with
      | nil => simp only [clearArguments, arguments] at completed; cases completed; exact valid
      | cons cell rest =>
          simp only [clearArguments, arguments, Bind.bind, Option.bind_eq_some_iff] at completed
          rcases completed with ⟨next, released, completed⟩
          let staged : Runtime size := { runtime with arguments := rest }
          have alive : runtime.memory.registry cfg.target = true := valid.live.trans (decide_eq_true (Or.inr active))
          have pending : ∀ query, OwnershipCounters.get cfg.keys staged.memory.holders query =
              OwnershipCounters.occurrences query (ancestors ++ MixedLifetimeFinalization.roots staged) + if query = cell then 1 else 0 := by
            intro query
            have counted := valid.counted query
            have delta := removing_an_argument_publishes_one_holder_debt runtime cell rest arguments query
            rw [CounterRelease.occurrences_append] at counted ⊢
            change OwnershipCounters.get cfg.keys runtime.memory.holders query = _
            change OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots staged) +
              (if query = cell then 1 else 0) = OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots runtime) at delta
            omega
          have nextValid := framed_active_cell_release_restores_exact_ownership cfg ancestors staged next cell valid.occupied pending valid.objects
            active alive (valid.canonical.trans alive) released
          rcases active_cell_release_changes_only_memory cfg staged next cell active released with ⟨memory, same⟩
          have nextActive : next.active.isSome = true := by rw [same]; exact active
          exact ih next nextValid nextActive completed


theorem clearing_argument_holders_preserves_exact_ownership (cfg : Config)
    (fuel : Nat) (runtime after : Runtime size) (valid : Ownership cfg runtime)
    (active : runtime.active.isSome = true) (completed : clearArguments cfg fuel runtime = some after) : Ownership cfg after :=
  framed_clearing_argument_holders_preserves_exact_ownership cfg [] fuel runtime after valid active completed

theorem dropping_a_rescued_value_preserves_active_ownership (cfg : Config)
    (runtime after : Runtime size) (valid : Ownership cfg runtime)
    (active : runtime.active.isSome = true) (completed : dropRescuedValue cfg runtime = some after) : Ownership cfg after := by
  cases copies : (runtime.memory.tasks runtime.memory.selected).copies with
  | nil => simp only [dropRescuedValue, copies] at completed; cases completed
  | cons value rest =>
      simp only [dropRescuedValue, copies] at completed
      let next : MixedLifetime.Task := { runtime.memory.tasks runtime.memory.selected with copies := rest }
      let staged : Runtime size := { runtime with memory := setTask runtime.memory next }
      rcases active_dispatch_changes_only_the_object_counter cfg staged after value active completed with ⟨counter, same, delta⟩
      subst after
      have baseRoots := task_update_with_the_same_roots_keeps_global_inventory runtime.memory next rfl
      have rootsSame : MixedLifetimeFinalization.roots staged = MixedLifetimeFinalization.roots runtime := by
        change MixedLifetime.roots (setTask runtime.memory next) ++ continuationRoots runtime = _
        rw [baseRoots]; rfl
      have ownerGap : MixedLifetime.owners cfg runtime.memory = MixedLifetime.owners cfg staged.memory + WeakSlots.owns cfg.target value := by
        have balance := task_update_object_balance cfg runtime.memory next
        have oldCopies : WeakSlots.count cfg.target (runtime.memory.tasks runtime.memory.selected).copies =
            WeakSlots.owns cfg.target value + WeakSlots.count cfg.target rest := by rw [copies]; rfl
        have sameFrames : next.frameOwners = (runtime.memory.tasks runtime.memory.selected).frameOwners := rfl
        rw [sameFrames, oldCopies] at balance
        change MixedLifetime.owners cfg staged.memory + _ = MixedLifetime.owners cfg runtime.memory +
          ((runtime.memory.tasks runtime.memory.selected).frameOwners + WeakSlots.count cfg.target rest) at balance
        omega
      have exactObjects : OwnershipCounters.get TargetLifetime.encoding counter () = MixedLifetime.owners cfg staged.memory := by
        change OwnershipCounters.get TargetLifetime.encoding counter () + _ = OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () at delta
        rw [valid.objects] at delta
        omega
      have alive : runtime.memory.registry cfg.target = true := valid.live.trans (decide_eq_true (Or.inr active))
      refine ⟨?_, valid.occupied, exactObjects, ?_, valid.canonical⟩
      · intro query
        change OwnershipCounters.get cfg.keys runtime.memory.holders query =
          OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots staged)
        rw [rootsSame]; exact valid.counted query
      · change runtime.memory.registry cfg.target = decide (0 < MixedLifetime.owners cfg staged.memory ∨ runtime.active.isSome = true)
        exact alive.trans (decide_eq_true (Or.inr active)).symm

theorem dropping_a_rescued_cell_preserves_active_ownership (cfg : Config)
    (runtime after : Runtime size) (valid : Ownership cfg runtime)
    (active : runtime.active.isSome = true) (completed : dropRescuedCell cfg runtime = some after) : Ownership cfg after := by
  cases captured : (runtime.memory.tasks runtime.memory.selected).captured with
  | nil => simp only [dropRescuedCell, captured] at completed; cases completed
  | cons cell rest =>
      simp only [dropRescuedCell, captured] at completed
      let next : MixedLifetime.Task := { runtime.memory.tasks runtime.memory.selected with captured := rest }
      let staged : Runtime size := { runtime with memory := setTask runtime.memory next }
      have pending : ∀ query, OwnershipCounters.get cfg.keys staged.memory.holders query =
          OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots staged) + if query = cell then 1 else 0 := by
        intro query
        have balance := task_update_holder_balance runtime.memory next query
        have rootGap : OwnershipCounters.occurrences query (runtime.memory.tasks runtime.memory.selected).roots =
            OwnershipCounters.occurrences query next.roots + if query = cell then 1 else 0 := by
          simp only [MixedLifetime.Task.roots, next, captured, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
          omega
        rw [rootGap] at balance
        have changed : holders (setTask runtime.memory next) query + (if query = cell then 1 else 0) = holders runtime.memory query := by omega
        have extended : OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots staged) + (if query = cell then 1 else 0) =
            OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots runtime) := by
          simp only [MixedLifetimeFinalization.roots, CounterRelease.occurrences_append]
          change holders (setTask runtime.memory next) query + OwnershipCounters.occurrences query (continuationRoots runtime) + _ =
            holders runtime.memory query + OwnershipCounters.occurrences query (continuationRoots runtime)
          omega
        exact (valid.counted query).trans extended.symm
      have sameOwners : MixedLifetime.owners cfg staged.memory = MixedLifetime.owners cfg runtime.memory := by
        have balance := task_update_object_balance cfg runtime.memory next
        change MixedLifetime.owners cfg staged.memory + _ = MixedLifetime.owners cfg runtime.memory +
          ((runtime.memory.tasks runtime.memory.selected).frameOwners + WeakSlots.count cfg.target (runtime.memory.tasks runtime.memory.selected).copies) at balance
        omega
      have objects : OwnershipCounters.get TargetLifetime.encoding staged.memory.objects () = MixedLifetime.owners cfg staged.memory := by
        rw [sameOwners]; exact valid.objects
      have alive : runtime.memory.registry cfg.target = true := valid.live.trans (decide_eq_true (Or.inr active))
      exact active_cell_release_restores_exact_ownership cfg staged after cell valid.occupied pending objects active alive
        (valid.canonical.trans alive) completed

theorem framed_leaving_an_argument_local_preserves_active_ownership (cfg : Config) (ancestors : List Nat)
    (runtime after : Runtime size) (valid : FramedOwnership cfg ancestors runtime)
    (active : runtime.active.isSome = true) (completed : leaveArgument cfg runtime = some after) : FramedOwnership cfg ancestors after := by
  cases saved : runtime.argumentFrames with
  | nil =>
      cases arguments : runtime.arguments <;> simp only [leaveArgument, arguments, saved] at completed <;> cases completed
  | cons previous rest =>
      cases arguments : runtime.arguments with
      | nil =>
          simp only [leaveArgument, arguments, saved] at completed
          cases completed
          have roots := (restoring_a_missing_argument_transfers_its_existing_saved_holder cfg runtime previous rest arguments saved).2.1
          refine ⟨?_, valid.occupied, valid.objects, valid.live, valid.canonical⟩
          intro query
          rw [roots]; exact valid.counted query
      | cons outgoing remaining =>
          simp only [leaveArgument, arguments, saved] at completed
          let staged : Runtime size := { runtime with arguments := previous :: remaining, argumentFrames := rest }
          have pending : ∀ query, OwnershipCounters.get cfg.keys staged.memory.holders query =
              OwnershipCounters.occurrences query (ancestors ++ MixedLifetimeFinalization.roots staged) + if query = outgoing then 1 else 0 := by
            intro query
            have gap : OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots staged) + (if query = outgoing then 1 else 0) =
                OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots runtime) := by
              simp only [MixedLifetimeFinalization.roots, continuationRoots, staged, arguments, saved,
                CounterRelease.occurrences_append, OwnershipCounters.occurrences]
              omega
            have counted := valid.counted query
            rw [CounterRelease.occurrences_append] at counted ⊢
            change OwnershipCounters.get cfg.keys runtime.memory.holders query = _
            omega
          have alive : runtime.memory.registry cfg.target = true := valid.live.trans (decide_eq_true (Or.inr active))
          exact framed_active_cell_release_restores_exact_ownership cfg ancestors staged after outgoing valid.occupied pending valid.objects active alive
            (valid.canonical.trans alive) completed


theorem leaving_an_argument_local_preserves_active_ownership (cfg : Config)
    (runtime after : Runtime size) (valid : Ownership cfg runtime)
    (active : runtime.active.isSome = true) (completed : leaveArgument cfg runtime = some after) : Ownership cfg after :=
  framed_leaving_an_argument_local_preserves_active_ownership cfg [] runtime after valid active completed

theorem framed_replacing_an_actual_plain_payload_with_text_preserves_ownership (cfg : Config) (retained : List Nat)
    (runtime : Runtime size) (cell : Nat) (old : WeakSlots.Value) (text : String)
    (valid : FramedOwnership cfg retained runtime) (loaded : CellOwners.lookup runtime.memory.cells cell = some old)
    (plain : noStrongPayload (some old) = true) :
    FramedOwnership cfg retained { runtime with memory := { runtime.memory with cells := runtime.memory.cells.set cell (some (.text text)) } } := by
  let memory : State size := { runtime.memory with cells := runtime.memory.cells.set cell (some (.text text)) }
  have noOwner : WeakSlots.owns cfg.target old = 0 := by
    cases old <;> first | rfl | cases plain
  have sameOwners : MixedLifetime.owners cfg memory = MixedLifetime.owners cfg runtime.memory := by
    have balance := CellOwners.replacing_cell_changes_only_its_value_ownership runtime.memory.cells cell old (some (.text text)) cfg.target loaded
    simp only [CellOwners.entryOwns] at balance
    change CellOwners.cellCount cfg.target runtime.memory.cells + 0 =
      CellOwners.cellCount cfg.target (runtime.memory.cells.set cell (some (.text text))) + WeakSlots.owns cfg.target old at balance
    simp only [noOwner, Nat.add_zero] at balance
    unfold MixedLifetime.owners
    change CellOwners.cellCount cfg.target (runtime.memory.cells.set cell (some (.text text))) +
      ViewLifetime.total (fun who => (runtime.memory.tasks who).frameOwners + WeakSlots.count cfg.target (runtime.memory.tasks who).copies) = _
    rw [← balance]
  have rootsSame := task_and_canonical_inventory_determine_extended_roots runtime memory rfl rfl
  refine ⟨?_, CellArenaLaws.occupied_replacement_keeps_scalar_occupancy cfg.keys runtime.memory.cells runtime.memory.holders cell old (.text text) valid.occupied loaded,
    ?_, ?_, valid.canonical⟩
  · intro query
    change OwnershipCounters.get cfg.keys runtime.memory.holders query = _
    rw [rootsSame]; exact valid.counted query
  · change OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = MixedLifetime.owners cfg memory
    rw [sameOwners]; exact valid.objects
  · change runtime.memory.registry cfg.target = decide (0 < MixedLifetime.owners cfg memory ∨ runtime.active.isSome = true)
    rw [sameOwners]; exact valid.live

theorem replacing_an_actual_plain_payload_with_text_preserves_ownership (cfg : Config)
    (runtime : Runtime size) (cell : Nat) (old : WeakSlots.Value) (text : String)
    (valid : Ownership cfg runtime) (loaded : CellOwners.lookup runtime.memory.cells cell = some old)
    (plain : noStrongPayload (some old) = true) :
    Ownership cfg { runtime with memory := { runtime.memory with cells := runtime.memory.cells.set cell (some (.text text)) } } :=
  framed_replacing_an_actual_plain_payload_with_text_preserves_ownership cfg [] runtime cell old text valid loaded plain

theorem actual_referent_text_mutation_preserves_exact_ownership (cfg : Config)
    (runtime after : Runtime size) (index : Nat) (text : String) (valid : Ownership cfg runtime)
    (completed : writeReferentText cfg index text runtime = some after) : Ownership cfg after := by
  unfold writeReferentText at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨value, _, completed⟩
  cases value <;> simp only at completed
  all_goals first | cases completed | skip
  split at completed
  · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
    rcases completed with ⟨cells, _, cell, _, old, loaded, completed⟩
    split at completed
    · cases old with
      | undef | text _ | weak _ =>
          cases completed
          exact replacing_an_actual_plain_payload_with_text_preserves_ownership cfg runtime cell _ text valid loaded rfl
      | strong target => cases completed
    · cases completed
  · cases completed


theorem every_supported_body_instruction_preserves_accounted_ownership (cfg : Config)
    (instruction : MixedLifetimeCallbackCursor.Instruction) (runtime after : Runtime size)
    (valid : Ownership cfg runtime) (active : runtime.active.isSome = true)
    (body : instruction.isFinish = false)
    (completed : MixedLifetimeCallbackCursor.execute cfg instruction runtime = some after) : Ownership cfg after := by
  cases instruction with
  | observe => exact observing_the_actual_argument_adds_no_ownership cfg runtime after valid completed
  | copy => exact rescuing_an_actual_argument_value_preserves_exact_ownership cfg runtime after valid active completed
  | capture => exact rescuing_an_actual_argument_cell_preserves_exact_ownership cfg runtime after valid completed
  | clear => exact clearing_argument_holders_preserves_exact_ownership cfg _ runtime after valid active completed
  | «local» text => exact local_argument_rebinding_preserves_exact_ownership cfg runtime after text valid completed
  | leave => exact leaving_an_argument_local_preserves_active_ownership cfg runtime after valid active completed
  | write index text => exact actual_referent_text_mutation_preserves_exact_ownership cfg runtime after index text valid completed
  | dropCopy => exact dropping_a_rescued_value_preserves_active_ownership cfg runtime after valid active completed
  | dropCapture => exact dropping_a_rescued_cell_preserves_active_ownership cfg runtime after valid active completed
  | finish => cases body

theorem actual_callback_ticks_before_return_preserve_ownership (cfg : Config)
    (cursor after : MixedLifetimeCallbackCursor.Cursor size) (valid : Ownership cfg cursor.runtime)
    (notReturned : after.done = false)
    (completed : MixedLifetimeCallbackCursor.tick cfg cursor = some after) : Ownership cfg after.runtime := by
  unfold MixedLifetimeCallbackCursor.tick at completed
  split at completed
  · cases completed
  · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
    rcases completed with ⟨ticket, active, completed⟩
    split at completed
    · simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨instruction, _, runtime, executed, same⟩
      cases same
      have owned := every_supported_body_instruction_preserves_accounted_ownership cfg instruction cursor.runtime runtime valid
        (by rw [active]; rfl) notReturned executed
      exact ⟨owned.counted, owned.occupied, owned.objects, owned.live, owned.canonical⟩
    · cases completed


theorem scheduler_traces_keep_completed_callbacks_complete (cfg : Config)
    (commands : List MixedLifetimeCallbackCursor.Command)
    (cursor after : MixedLifetimeCallbackCursor.Cursor size) (done : cursor.done = true)
    (completed : MixedLifetimeCallbackCursor.run cfg commands cursor = some after) : after.done = true := by
  induction commands generalizing cursor with
  | nil => cases completed; exact done
  | cons command rest ih =>
      simp only [MixedLifetimeCallbackCursor.run, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, first, completed⟩
      cases command with
      | tick =>
          change MixedLifetimeCallbackCursor.tick cfg cursor = some next at first
          rw [MixedLifetimeCallbackCursor.completed_callbacks_cannot_execute_again cfg cursor done] at first
          cases first
      | pause => cases first; exact ih (MixedLifetimeCallbackCursor.pause cursor) done completed
      | resume => cases first; exact ih (MixedLifetimeCallbackCursor.resume cursor) done completed

theorem every_successful_callback_prefix_before_return_preserves_ownership (cfg : Config)
    (commands : List MixedLifetimeCallbackCursor.Command)
    (cursor after : MixedLifetimeCallbackCursor.Cursor size) (valid : Ownership cfg cursor.runtime)
    (notReturned : after.done = false)
    (completed : MixedLifetimeCallbackCursor.run cfg commands cursor = some after) : Ownership cfg after.runtime := by
  induction commands generalizing cursor with
  | nil => cases completed; exact valid
  | cons command rest ih =>
      simp only [MixedLifetimeCallbackCursor.run, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, first, completed⟩
      have nextNotDone : next.done = false := by
        cases flag : next.done with
        | false => rfl
        | true =>
            have done := scheduler_traces_keep_completed_callbacks_complete cfg rest next after flag completed
            rw [notReturned] at done
            cases done
      have nextValid : Ownership cfg next.runtime := by
        cases command with
        | tick => exact actual_callback_ticks_before_return_preserve_ownership cfg cursor next valid nextNotDone first
        | pause | resume => cases first; exact valid
      exact ih next nextValid completed

end PerlLocal.MixedLifetimeCallbackPreservation
