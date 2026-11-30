import PerlLocal.MixedLifetimeCallbackContext

/-! Return is a distinct phase: internal argument holders disappear before
rescue is decided. Totality requires the supported scalar payload domain. -/
namespace PerlLocal.MixedLifetimeCallbackReturn
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackDomain MixedLifetimeCallbackContext MixedLifetimeCallbackCursor

/-- Detachment totality is independent of whether the ensuing object release
will start a callback. A strong outgoing payload is admitted and has a count. -/
theorem admitted_positive_cell_detachment_is_total (cfg : Config) (runtime : Runtime size) (cell : Nat)
    (memory : CellArenaLaws.Coherent cfg.keys runtime.memory.cells runtime.memory.holders)
    (positive : 0 < OwnershipCounters.get cfg.keys runtime.memory.holders cell)
    (objects : OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = MixedLifetime.owners cfg runtime.memory)
    (admitted : runtime.memory.cells.all (fun entry => match entry with
      | some (.strong target) => decide (target = cfg.target) | _ => true) = true) :
    ∃ detachedMemory old, detach cfg cell runtime.memory = some (detachedMemory,old) ∧
      ∀ target, old = some (.strong target) → target = cfg.target ∧
        0 < OwnershipCounters.get TargetLifetime.encoding detachedMemory.objects () := by
  rcases CellArenaLaws.positive_holder_release_is_total cfg.keys runtime.memory.holders runtime.memory.cells cell memory positive with
    ⟨result,kernel⟩
  let detachedMemory : State size := { runtime.memory with cells := result.storage,holders := result.holders }
  have native : detach cfg cell runtime.memory = some (detachedMemory,result.detached) := by
    change (CellArenaLaws.kernel cfg.keys runtime.memory.holders cell runtime.memory.cells).map _ = _
    rw [kernel]; rfl
  have control := MixedLifetimeLaws.scalar_detachment_keeps_control cfg cell runtime.memory detachedMemory result.detached native
  have safe := MixedLifetimePreservation.actual_detachment_keeps_occupancy_and_exact_delta cfg runtime.memory detachedMemory cell result.detached memory native
  refine ⟨detachedMemory,result.detached,native,?_⟩
  intro target outgoing
  have stored : CellOwners.lookup runtime.memory.cells cell = some (.strong target) := by
    have storage := HolderDetach.successful_detachment_storage_cases cfg.keys runtime.memory.holders cell runtime.memory.cells CellOwners.lookup
      (fun cells location => cells.set location none) result kernel
    rcases storage with retained | ⟨value,returned,loaded,_⟩
    · rw [outgoing] at retained; cases retained.1
    · rw [outgoing] at returned
      cases returned; exact loaded
  have allowed := CellArenaLaws.all_cells_implies_payload_lookup runtime.memory.cells _ admitted cell (.strong target) stored
  change decide (target = cfg.target) = true at allowed
  have correct := of_decide_eq_true allowed
  refine ⟨correct,?_⟩
  subst target
  have ownerGap : MixedLifetime.owners cfg runtime.memory = MixedLifetime.owners cfg detachedMemory + 1 := by
    have cells := safe.2.2 cfg.target
    rw [outgoing] at cells
    simp only [CellArenaLaws.detachedOwner,WeakSlots.owns,↓reduceIte] at cells
    unfold MixedLifetime.owners
    rw [control.1]
    omega
  rw [control.2.1,objects]
  omega

/-- A positive coherent cell holder can always be released during an active
 episode when all stored strong payloads use the admitted target dispatcher. -/
theorem active_admitted_cell_release_is_total (cfg : Config) (runtime : Runtime size) (cell : Nat)
    (memory : CellArenaLaws.Coherent cfg.keys runtime.memory.cells runtime.memory.holders)
    (positive : 0 < OwnershipCounters.get cfg.keys runtime.memory.holders cell)
    (objects : OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = MixedLifetime.owners cfg runtime.memory)
    (admitted : runtime.memory.cells.all (fun entry => match entry with
      | some (.strong target) => decide (target = cfg.target) | _ => true) = true)
    (active : runtime.active.isSome = true) : ∃ after, dropCell cfg cell runtime = some after := by
  obtain ⟨memory,old,detached,supported⟩ := admitted_positive_cell_detachment_is_total cfg runtime cell memory positive objects admitted
  have releasedCell : dropCell cfg cell runtime = (match old with
      | none => some { runtime with memory }
      | some value => dispatch cfg value { runtime with memory }) := by
    simp only [dropCell,Bind.bind,detached,Option.bind_some]
    cases old <;> rfl
  cases old with
  | none => exact ⟨_,by rw [releasedCell]⟩
  | some value =>
      cases value with
      | undef | text _ | weak _ => exact ⟨_,by rw [releasedCell]; rfl⟩
      | strong target =>
          obtain ⟨correct,positive⟩ := supported target rfl
          subst target
          cases released : OwnershipCounters.release TargetLifetime.encoding memory.objects () with
          | none =>
              have zero := (OwnershipCounters.release_fails_exactly_at_zero TargetLifetime.encoding memory.objects ()).mp released
              have impossible : False := by omega
              exact False.elim impossible
          | some pair =>
              obtain ⟨counter,last⟩ := pair
              refine ⟨{ runtime with memory := { memory with objects := counter } },?_⟩
              rw [releasedCell]
              simp only [dispatch,↓reduceIte,Bind.bind,released,Option.bind_some]
              cases last <;> simp only [Bool.false_eq_true,↓reduceIte,active]

theorem framed_clearing_all_admitted_arguments_is_total (cfg : Config) (ancestors : List Nat) (fuel : Nat)
    (before : Runtime size) (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (length : before.arguments.length = fuel) :
    ∃ after, clearArguments cfg fuel before = some after := by
  induction fuel generalizing before with
  | zero =>
      have empty : before.arguments = [] := List.length_eq_zero_iff.mp length
      exact ⟨before, by simp only [clearArguments, empty, ↓reduceIte]⟩
  | succ fuel ih =>
      cases arguments : before.arguments with
      | nil =>
          have impossible : False := by rw [arguments] at length; cases length
          exact False.elim impossible
      | cons cell rest =>
          let staged : Runtime size := { before with arguments := rest }
          have root : cell ∈ MixedLifetimeFinalization.roots before := List.mem_append.mpr (Or.inr
            (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by rw [arguments]; exact List.mem_cons_self))))))
          rcases framed_retained_extended_root_has_an_actual_payload cfg ancestors before ownership cell root with ⟨value, loaded⟩
          have positive : 0 < OwnershipCounters.get cfg.keys before.memory.holders cell :=
            of_decide_eq_true ((ownership.occupied cell).symm.trans (by rw [loaded]; rfl))
          rcases active_admitted_cell_release_is_total cfg staged cell ownership.occupied positive ownership.objects domain.admitted active with
            ⟨next, released⟩
          have pending : ∀ query, OwnershipCounters.get cfg.keys staged.memory.holders query =
              OwnershipCounters.occurrences query (ancestors ++ MixedLifetimeFinalization.roots staged) + if query = cell then 1 else 0 := by
            intro query
            have counted := ownership.counted query
            have delta := MixedLifetimeCallbackPreservation.removing_an_argument_publishes_one_holder_debt before cell rest arguments query
            rw [CounterRelease.occurrences_append] at counted ⊢
            change OwnershipCounters.get cfg.keys before.memory.holders query = _
            change OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots staged) +
              (if query = cell then 1 else 0) = OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots before) at delta
            omega
          have alive : before.memory.registry cfg.target = true := ownership.live.trans (decide_eq_true (Or.inr active))
          have nextOwnership := MixedLifetimeCallbackPreservation.framed_active_cell_release_restores_exact_ownership cfg ancestors staged next cell ownership.occupied
            pending ownership.objects active alive (ownership.canonical.trans alive) released
          have stagedFacts := removing_argument_head_preserves_the_supported_domain cfg before cell rest domain arguments
          have native := framed_active_cell_release_preserves_the_callback_context cfg ancestors staged next cell active released
          have nextDomain := native.2.2.2 stagedFacts.2.2 nextOwnership
          have nextActive : next.active.isSome = true := by rw [native.1.active]; exact active
          rcases MixedLifetimeCallbackPreservation.active_cell_release_changes_only_memory cfg staged next cell active released with ⟨memory, same⟩
          have nextArguments : next.arguments = rest := congrArg Runtime.arguments same
          have nextLength : next.arguments.length = fuel := by
            rw [nextArguments]
            rw [arguments, List.length_cons] at length
            omega
          rcases ih next nextOwnership nextDomain nextActive nextLength with ⟨after, completed⟩
          refine ⟨after, ?_⟩
          simp only [clearArguments, arguments, Bind.bind]
          rw [released]
          exact completed


theorem clearing_all_admitted_arguments_is_total (cfg : Config) (fuel : Nat)
    (before : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (length : before.arguments.length = fuel) :
    ∃ after, clearArguments cfg fuel before = some after :=
  framed_clearing_all_admitted_arguments_is_total cfg [] fuel before ownership domain active length

theorem active_argument_clear_changes_only_arguments_and_memory (cfg : Config) (fuel : Nat)
    (before after : Runtime size) (active : before.active.isSome = true)
    (completed : clearArguments cfg fuel before = some after) :
    ∃ memory, after = { before with memory, arguments := [] } := by
  induction fuel generalizing before with
  | zero =>
      simp only [clearArguments] at completed
      split at completed
      · rename_i empty
        cases completed
        refine ⟨after.memory, ?_⟩
        rw [← empty]
      · cases completed
  | succ fuel ih =>
      cases arguments : before.arguments with
      | nil =>
          simp only [clearArguments, arguments] at completed
          cases completed
          refine ⟨after.memory, ?_⟩
          rw [← arguments]
      | cons cell rest =>
          simp only [clearArguments, arguments, Bind.bind, Option.bind_eq_some_iff] at completed
          rcases completed with ⟨next, released, completed⟩
          let staged : Runtime size := { before with arguments := rest }
          rcases MixedLifetimeCallbackPreservation.active_cell_release_changes_only_memory cfg staged next cell active released with
            ⟨memory, same⟩
          have nextActive : next.active.isSome = true := by rw [same]; exact active
          rcases ih next nextActive completed with ⟨lastMemory, final⟩
          refine ⟨lastMemory, ?_⟩
          rw [final, same]

theorem removing_invocation_publishes_one_actual_holder_debt (before : Runtime size)
    (cell : Nat) (invocation : before.invocation = some cell) (query : Nat) :
    OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots { before with invocation := none }) +
      (if query = cell then 1 else 0) = OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots before) := by
  simp only [MixedLifetimeFinalization.roots, continuationRoots, invocation, Option.toList_none,
    Option.toList_some, List.nil_append, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
  omega

theorem framed_retained_invocation_can_be_dropped_at_return (cfg : Config) (ancestors : List Nat)
    (before : Runtime size) (cell : Nat) (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (invocation : before.invocation = some cell) :
    ∃ after, dropCell cfg cell { before with invocation := none } = some after ∧ FramedOwnership cfg ancestors after := by
  have root : cell ∈ MixedLifetimeFinalization.roots before := List.mem_append.mpr (Or.inr
    (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (by rw [invocation]; exact List.mem_cons_self))))))
  rcases framed_retained_extended_root_has_an_actual_payload cfg ancestors before ownership cell root with ⟨value, loaded⟩
  have positive : 0 < OwnershipCounters.get cfg.keys before.memory.holders cell :=
    of_decide_eq_true ((ownership.occupied cell).symm.trans (by rw [loaded]; rfl))
  let staged : Runtime size := { before with invocation := none }
  rcases active_admitted_cell_release_is_total cfg staged cell ownership.occupied positive ownership.objects domain.admitted active with
    ⟨after, released⟩
  have pending : ∀ query, OwnershipCounters.get cfg.keys staged.memory.holders query =
      OwnershipCounters.occurrences query (ancestors ++ MixedLifetimeFinalization.roots staged) + if query = cell then 1 else 0 := by
    intro query
    have counted := ownership.counted query
    have delta := removing_invocation_publishes_one_actual_holder_debt before cell invocation query
    rw [CounterRelease.occurrences_append] at counted ⊢
    change OwnershipCounters.get cfg.keys before.memory.holders query = _
    change OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots staged) +
      (if query = cell then 1 else 0) = OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots before) at delta
    omega
  have alive : before.memory.registry cfg.target = true := ownership.live.trans (decide_eq_true (Or.inr active))
  exact ⟨after, released, MixedLifetimeCallbackPreservation.framed_active_cell_release_restores_exact_ownership cfg ancestors staged after cell
    ownership.occupied pending ownership.objects active alive (ownership.canonical.trans alive) released⟩


theorem retained_invocation_can_be_dropped_at_return (cfg : Config)
    (before : Runtime size) (cell : Nat) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (invocation : before.invocation = some cell) :
    ∃ after, dropCell cfg cell { before with invocation := none } = some after ∧ Ownership cfg after :=
  framed_retained_invocation_can_be_dropped_at_return cfg [] before cell ownership domain active invocation

theorem invocation_removal_keeps_the_supported_domain (cfg : Config) (before : Runtime size)
    (cell : Nat) (domain : Domain cfg before) (invocation : before.invocation = some cell) :
    Domain cfg { before with invocation := none } := by
  refine ⟨domain.admitted,domain.children,?_,domain.readonlyBounded⟩
  apply List.all_eq_true.mpr
  intro query member
  have older : query ∈ parentRoles before := by
    apply occurrence_budget_cannot_introduce_a_role (parentRoles before) _ query ?_ member
    simp only [parentRoles, continuationRoots, invocation, Option.toList_none, Option.toList_some,
      List.nil_append, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
    omega
  exact List.all_eq_true.mp domain.separated query older

/-- Internal return boundary after removing both kinds of invocation holders.
The active ticket pins the body; current guest owners may now be zero. -/
structure FramedReturnReady (cfg : Config) (ancestors : List Nat) (runtime : Runtime size) (ticket : Ticket size) : Prop where
  ownership : FramedOwnership cfg ancestors runtime
  domain : Domain cfg runtime
  native : NativeAlignment cfg runtime
  active : runtime.active = some ticket
  invocation : runtime.invocation = none
  arguments : runtime.arguments = []
  frames : runtime.argumentFrames = []
  continuation : ticket.continuation = runtime.waiting
  task : ticket.task = runtime.memory.selected
  retirement : ∀ pending, ticket.continuation = some pending → pending.task = ticket.task

abbrev ReturnReady (cfg : Config) (runtime : Runtime size) (ticket : Ticket size) : Prop :=
  FramedReturnReady cfg [] runtime ticket

theorem balanced_framed_callback_can_remove_its_internal_holders (cfg : Config) (ancestors : List Nat)
    (before : Runtime size) (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active.isSome = true) (frames : before.argumentFrames = []) :
    ∃ ticket cleared released, before.active = some ticket ∧
      clearArguments cfg before.arguments.length before = some cleared ∧
      cleared.invocation = some ticket.argument ∧
      dropCell cfg ticket.argument { cleared with invocation := none } = some released ∧
      FramedReturnReady cfg ancestors released ticket := by
  cases ticketEq : before.active with
  | none => rw [ticketEq] at active; cases active
  | some ticket =>
      rcases framed_clearing_all_admitted_arguments_is_total cfg ancestors before.arguments.length before ownership domain active rfl with ⟨cleared, clearedAll⟩
      have clearedOwnership := MixedLifetimeCallbackPreservation.framed_clearing_argument_holders_preserves_exact_ownership cfg ancestors _ before cleared ownership active clearedAll
      have clearContext := framed_actual_argument_clearing_preserves_context_and_domain cfg ancestors _ before cleared ownership domain active clearedAll
      have clearedNative := unchanged_context_preserves_native_view_alignment cfg before cleared clearContext.1 native
      have clearedAligned := framed_retained_body_context_preserves_ticket_alignment cfg ancestors before cleared clearContext.1 clearedOwnership clearContext.2.1 active aligned
      have clearedActive : cleared.active = some ticket := clearContext.1.active.trans ticketEq
      have clearedFlag : cleared.active.isSome = true := by rw [clearedActive]; rfl
      simp only [Aligned, clearedActive] at clearedAligned
      have invocation := clearedAligned.2.1
      rcases framed_retained_invocation_can_be_dropped_at_return cfg ancestors cleared ticket.argument clearedOwnership clearContext.2.2 clearedFlag invocation with
        ⟨released, dropped, releasedOwnership⟩
      let staged : Runtime size := { cleared with invocation := none }
      have stagedDomain := invocation_removal_keeps_the_supported_domain cfg cleared ticket.argument clearContext.2.2 invocation
      have stagedNative : NativeAlignment cfg staged := ⟨clearedNative.depths,clearedNative.targets,clearedNative.views⟩
      have releaseContext := framed_active_cell_release_preserves_the_callback_context cfg ancestors staged released ticket.argument clearedFlag dropped
      have releasedNative := unchanged_context_preserves_native_view_alignment cfg staged released releaseContext.1 stagedNative
      have releasedDomain := releaseContext.2.2.2 stagedDomain releasedOwnership
      rcases active_argument_clear_changes_only_arguments_and_memory cfg _ before cleared active clearedAll with ⟨clearMemory, clearEq⟩
      rcases MixedLifetimeCallbackPreservation.active_cell_release_changes_only_memory cfg staged released ticket.argument clearedFlag dropped with ⟨releasedMemory, releaseEq⟩
      refine ⟨ticket,cleared,released,rfl,clearedAll,invocation,dropped,
        ⟨releasedOwnership,releasedDomain,releasedNative,?_,?_,?_,?_,?_,?_,?_⟩⟩
      · exact releaseContext.1.active.trans clearedActive
      · rw [releaseEq]
      · rw [releaseEq]
        change cleared.arguments = []
        exact congrArg Runtime.arguments clearEq
      · rw [releaseEq]
        change cleared.argumentFrames = []
        rw [clearEq]; exact frames
      · exact clearedAligned.2.2.2.2.1.trans releaseContext.1.waiting.symm
      · exact clearedAligned.1.trans releaseContext.1.selected.symm
      · intro pending continuation
        exact (clearedAligned.2.2.2.2.2 pending continuation).1


theorem balanced_callback_can_remove_its_internal_holders (cfg : Config)
    (before : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active.isSome = true) (frames : before.argumentFrames = []) :
    ∃ ticket cleared released, before.active = some ticket ∧
      clearArguments cfg before.arguments.length before = some cleared ∧
      cleared.invocation = some ticket.argument ∧
      dropCell cfg ticket.argument { cleared with invocation := none } = some released ∧
      ReturnReady cfg released ticket :=
  balanced_framed_callback_can_remove_its_internal_holders cfg [] before ownership domain native aligned active frames

theorem matching_private_retirement_is_total (cfg : Config) (before : Runtime size)
    (boundary : MixedLifetimeRelease.Boundary cfg before.memory) (domain : Domain cfg before)
    (native : NativeAlignment cfg before)
    (caller : ∀ pending, before.waiting = some pending → pending.task = before.memory.selected) :
    ∃ after, finishPrivate cfg before = some after := by
  cases waiting : before.waiting with
  | none => exact ⟨before, by simp only [finishPrivate, waiting]⟩
  | some pending =>
      have selected := caller pending waiting
      have view := native.views pending.task
      rw [waiting] at view
      simp only [↓reduceIte] at view
      have selectedView : (before.memory.tasks before.memory.selected).view = some pending.cells := by rw [← selected]; exact view.2
      let staged := setTask before.memory { before.memory.tasks before.memory.selected with view := none }
      have counts : ∀ query, OwnershipCounters.get cfg.keys staged.holders query =
          holders staged query + OwnershipCounters.occurrences query pending.cells := by
        intro query
        exact (boundary.counted query).trans
          (MixedLifetimeRelease.retiring_selected_inventory_has_exact_root_delta before.memory pending.cells selectedView query).symm
      have plain : ∀ cell, cell ∈ pending.cells → noStrongPayload (CellOwners.lookup staged.cells cell) = true := by
        intro cell member
        have child : cell ∈ childCells before.memory := List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨before.memory.selected,List.mem_finRange _,List.mem_append.mpr (Or.inl (by rw [selectedView]; exact member))⟩))
        exact List.all_eq_true.mp domain.children cell child
      rcases MixedLifetimeRelease.plain_batch_is_total_for_its_actual_inventory cfg pending.cells (fun query => holders staged query)
        staged boundary.occupied counts plain with ⟨memory, released⟩
      refine ⟨{ before with memory, waiting := none }, ?_⟩
      simp only [finishPrivate, waiting, selected, MixedLifetime.select]
      change (releasePlainMany cfg pending.cells staged).bind _ = _
      rw [released]; rfl


theorem plain_cell_release_keeps_arena_length (cfg : Config) (before after : State size) (cell : Nat)
    (completed : releasePlainCell cfg cell before = some after) : after.cells.length = before.cells.length := by
  unfold releasePlainCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨memory,old⟩,detached,completed⟩
  have length := native_detachment_keeps_arena_length cfg before memory cell old detached
  split at completed <;> first | (cases completed; exact length) | cases completed

theorem plain_batch_release_keeps_arena_length (cfg : Config) (cells : List Nat) (before after : State size)
    (completed : releasePlainMany cfg cells before = some after) : after.cells.length = before.cells.length := by
  induction cells generalizing before with
  | nil => cases completed; rfl
  | cons cell rest ih =>
      simp only [releasePlainMany, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next,released,completed⟩
      exact (ih next completed).trans (plain_cell_release_keeps_arena_length cfg before next cell released)

theorem empty_internal_roots_leave_native_inventory (runtime : Runtime size)
    (invocation : runtime.invocation = none) (arguments : runtime.arguments = []) (frames : runtime.argumentFrames = []) :
    MixedLifetimeFinalization.roots runtime = MixedLifetime.roots runtime.memory := by
  simp only [MixedLifetimeFinalization.roots,continuationRoots,invocation,arguments,frames,
    Option.toList_none,List.nil_append,List.append_nil]

theorem ordinary_boundary_with_empty_internal_roots_has_exact_ownership (cfg : Config)
    (runtime : Runtime size) (boundary : MixedLifetimeRelease.Boundary cfg runtime.memory)
    (active : runtime.active = none) (invocation : runtime.invocation = none)
    (arguments : runtime.arguments = []) (frames : runtime.argumentFrames = []) : Ownership cfg runtime := by
  have roots := empty_internal_roots_leave_native_inventory runtime invocation arguments frames
  refine ⟨?_,boundary.occupied,boundary.objects,?_,boundary.canonical⟩
  · intro cell
    rw [roots]
    exact boundary.counted cell
  · simpa only [active,Option.isSome_none,Bool.false_eq_true,or_false] using boundary.live

theorem ready_cell_counts_are_the_native_inventory (cfg : Config) (runtime : Runtime size)
    (ticket : Ticket size) (ready : ReturnReady cfg runtime ticket) :
    ∀ cell, OwnershipCounters.get cfg.keys runtime.memory.holders cell = holders runtime.memory cell := by
  have roots := empty_internal_roots_leave_native_inventory runtime ready.invocation ready.arguments ready.frames
  intro cell
  have counted := ready.ownership.counted cell
  rw [roots] at counted
  exact counted


def retiredCanonical (cfg : Config) (memory : State size) : State size :=
  { memory with canonical := none, registry := WeakSlots.retire memory.registry cfg.target }

theorem zero_owner_ready_can_retire_its_canonical_inventory (cfg : Config)
    (before : Runtime size) (ticket : Ticket size) (ready : ReturnReady cfg before ticket)
    (zero : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = 0) :
    ∃ cells memory, before.memory.canonical = some cells ∧
      releasePlainMany cfg cells (retiredCanonical cfg before.memory) = some memory ∧
      MixedLifetimeRelease.Boundary cfg memory ∧
      Domain cfg { before with memory, active := none, awaitingStart := false } ∧
      NativeAlignment cfg { before with memory, active := none, awaitingStart := false } := by
  have active : before.active.isSome = true := by rw [ready.active]; rfl
  have alive : before.memory.registry cfg.target = true := ready.ownership.live.trans (decide_eq_true (Or.inr active))
  have present : before.memory.canonical.isSome = true := ready.ownership.canonical.trans alive
  have noOwners : MixedLifetime.owners cfg before.memory = 0 := ready.ownership.objects.symm.trans zero
  have counted := ready_cell_counts_are_the_native_inventory cfg before ticket ready
  cases canonical : before.memory.canonical with
  | none => rw [canonical] at present; cases present
  | some cells =>
      let staged := retiredCanonical cfg before.memory
      have pending : ∀ query, OwnershipCounters.get cfg.keys staged.holders query = holders staged query + OwnershipCounters.occurrences query cells := by
        intro query
        exact (counted query).trans (MixedLifetimeRelease.removing_canonical_inventory_has_exact_delta before.memory cells canonical query).symm
      have plain : ∀ cell, cell ∈ cells → noStrongPayload (CellOwners.lookup staged.cells cell) = true := by
        intro cell member
        have child : cell ∈ childCells before.memory := List.mem_append.mpr (Or.inl (by rw [canonical]; exact member))
        exact List.all_eq_true.mp ready.domain.children cell child
      rcases MixedLifetimeRelease.plain_batch_is_total_for_its_actual_inventory cfg cells (fun query => holders staged query)
        staged ready.ownership.occupied pending plain with ⟨memory, released⟩
      have safe := MixedLifetimePreservation.plain_batch_preserves_occupancy_counts_and_owners cfg cells staged memory ready.ownership.occupied released
      have control := MixedLifetimeLaws.plain_batch_keeps_control cfg cells staged memory released
      have sameRoots := MixedLifetimeRelease.task_and_canonical_fields_determine_holder_inventory staged memory control.1 control.2.2.2.1
      have sameOwners := MixedLifetimeRelease.plain_batch_keeps_target_ownership cfg cells staged memory ready.ownership.occupied released
      have afterZero : MixedLifetime.owners cfg memory = 0 := sameOwners.trans noOwners
      have afterCount : OwnershipCounters.get TargetLifetime.encoding memory.objects () = 0 := control.2.1 ▸ zero
      have weakRetired : memory.registry cfg.target = false := by
        rw [control.2.2.1]
        simp only [staged,retiredCanonical,WeakSlots.retire,↓reduceIte]
      have canonicalRetired : memory.canonical = none := control.2.2.2.1
      have boundary : MixedLifetimeRelease.Boundary cfg memory := by
        refine ⟨?_,safe.1,afterCount.trans afterZero.symm,?_,?_⟩
        · intro query
          have delta := safe.2.1 query
          have debt := pending query
          have roots := sameRoots query
          omega
        · rw [weakRetired,afterZero]; rfl
        · rw [canonicalRetired,weakRetired]; rfl
      let after : Runtime size := { before with memory, active := none, awaitingStart := false }
      have afterOwnership : Ownership cfg after := ordinary_boundary_with_empty_internal_roots_has_exact_ownership cfg after boundary
        rfl ready.invocation ready.arguments ready.frames
      have subheap := MixedLifetimeRelease.plain_batch_is_a_subheap cfg cells staged memory released
      have length := plain_batch_release_keeps_arena_length cfg cells staged memory released
      have domain : Domain cfg after := by
        apply erasure_preserves_the_supported_callback_domain cfg before after ready.domain afterOwnership subheap
        · intro cell member
          simp only [parentRoles,parentCells,continuationRoots,after] at member ⊢
          rw [control.1] at member
          exact member
        · intro cell member
          exact MixedLifetimeScopes.retired_canonical_inventory_has_no_new_child_capability before.memory memory control.1 (Or.inr canonicalRetired) cell member
        · intro cell member; exact member
        · exact Nat.le_of_eq length.symm
      let source : Runtime size := { before with memory := staged, active := none, awaitingStart := false }
      have sourceNative : NativeAlignment cfg source := ⟨ready.native.depths,ready.native.targets,ready.native.views⟩
      have context : Context source after :=
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,control.2.2.2.2.1,control.2.2.1,control.2.2.2.1,
          fun who => by rw [control.1]⟩
      exact ⟨cells,memory,rfl,released,boundary,domain,
        unchanged_context_preserves_native_view_alignment cfg source after context sourceNative⟩


theorem ready_episode_completion_is_total (cfg : Config) (before : Runtime size)
    (ticket : Ticket size) (ready : ReturnReady cfg before ticket) :
    ∃ after, completeEpisode cfg ticket before = some after := by
  by_cases zero : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = 0
  · rcases zero_owner_ready_can_retire_its_canonical_inventory cfg before ticket ready zero with
      ⟨cells,memory,canonical,released,boundary,domain,native⟩
    let staged : Runtime size := { before with memory, active := none, awaitingStart := false }
    have control := MixedLifetimeLaws.plain_batch_keeps_control cfg cells (retiredCanonical cfg before.memory) memory released
    have caller : ∀ pending, staged.waiting = some pending → pending.task = staged.memory.selected := by
      intro pending waiting
      have continuation : ticket.continuation = some pending := ready.continuation.trans waiting
      exact ((ready.retirement pending continuation).trans ready.task).trans control.2.2.2.2.1.symm
    rcases matching_private_retirement_is_total cfg staged boundary domain native caller with ⟨after,completed⟩
    refine ⟨after, ?_⟩
    simp only [completeEpisode,zero,↓reduceIte,canonical,Bind.bind,Option.bind_some]
    change (releasePlainMany cfg cells (retiredCanonical cfg before.memory)).bind _ = _
    rw [released]
    simpa only [Option.bind_some,ready.continuation] using completed
  · have counted := ready_cell_counts_are_the_native_inventory cfg before ticket ready
    have active : before.active.isSome = true := by rw [ready.active]; rfl
    have alive : before.memory.registry cfg.target = true := ready.ownership.live.trans (decide_eq_true (Or.inr active))
    have positive : 0 < MixedLifetime.owners cfg before.memory := by rw [← ready.ownership.objects]; omega
    have boundary : MixedLifetimeRelease.Boundary cfg before.memory :=
      ⟨counted,ready.ownership.occupied,ready.ownership.objects,alive.trans (decide_eq_true positive).symm,ready.ownership.canonical⟩
    let staged : Runtime size := { before with active := none, awaitingStart := false, waiting := ticket.continuation }
    have domain : Domain cfg staged :=
      ⟨ready.domain.admitted,ready.domain.children,ready.domain.separated,ready.domain.readonlyBounded⟩
    have native : NativeAlignment cfg staged := by
      refine ⟨ready.native.depths,ready.native.targets,?_⟩
      intro who
      change (match ticket.continuation with
        | none => (before.memory.tasks who).view.isSome = decide (0 < (before.memory.tasks who).arrayDepth)
        | some pending => if who = pending.task then
            (before.memory.tasks who).arrayDepth = 0 ∧ (before.memory.tasks who).view = some pending.cells
          else (before.memory.tasks who).view.isSome = decide (0 < (before.memory.tasks who).arrayDepth))
      rw [ready.continuation]; exact ready.native.views who
    have caller : ∀ pending, staged.waiting = some pending → pending.task = staged.memory.selected := by
      intro pending continuation
      exact (ready.retirement pending continuation).trans ready.task
    rcases matching_private_retirement_is_total cfg staged boundary domain native caller with ⟨after,completed⟩
    refine ⟨after, ?_⟩
    simpa only [completeEpisode,zero,↓reduceIte] using completed

theorem normal_callback_return_is_total_when_argument_locals_are_balanced (cfg : Config)
    (before : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (aligned : Aligned cfg before)
    (active : before.active.isSome = true) (frames : before.argumentFrames = []) :
    ∃ after, returnFromCallback cfg before = some after := by
  rcases balanced_callback_can_remove_its_internal_holders cfg before ownership domain native aligned active frames with
    ⟨ticket,cleared,released,ticketEq,clearedAll,invocation,dropped,ready⟩
  rcases ready_episode_completion_is_total cfg released ticket ready with ⟨after,completed⟩
  refine ⟨after, ?_⟩
  simp only [returnFromCallback,ticketEq,frames,not_true_eq_false,↓reduceIte,Bind.bind,
    clearedAll,Option.bind_some,invocation,dropped]
  exact completed

end PerlLocal.MixedLifetimeCallbackReturn
