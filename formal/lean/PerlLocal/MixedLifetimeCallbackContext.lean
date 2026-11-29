import PerlLocal.MixedLifetimeCallbackPreservation

/-! Body steps retain the automatic episode and native restoration context.
Read-only payloads may disappear when their last holder drops, but cannot be
replaced or revived. Poststep ownership protects the current invocation. -/
namespace PerlLocal.MixedLifetimeCallbackContext
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackCursor MixedLifetimeCallbackDomain

structure TaskShape where
  view : Option (List Nat)
  pending : List MixedLifetime.Frame
  depth : Nat

def taskShape (task : MixedLifetime.Task) : TaskShape := { view := task.view, pending := task.pending, depth := task.arrayDepth }

structure Context (before after : Runtime size) : Prop where
  active : after.active = before.active
  invocation : after.invocation = before.invocation
  readonly : after.readonly = before.readonly
  waiting : after.waiting = before.waiting
  nextTicket : after.nextTicket = before.nextTicket
  dispatched : after.dispatched = before.dispatched
  awaitingStart : after.awaitingStart = before.awaitingStart
  selected : after.memory.selected = before.memory.selected
  registry : after.memory.registry = before.memory.registry
  canonical : after.memory.canonical = before.memory.canonical
  tasks : ∀ who, taskShape (after.memory.tasks who) = taskShape (before.memory.tasks who)

def ReadonlySupport (before after : Runtime size) : Prop :=
  ∀ cell, writable before cell = false →
    CellOwners.lookup after.memory.cells cell = CellOwners.lookup before.memory.cells cell ∨
      CellOwners.lookup after.memory.cells cell = none

theorem context_reflexive (runtime : Runtime size) : Context runtime runtime :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem context_transitive (before middle after : Runtime size)
    (first : Context before middle) (last : Context middle after) : Context before after :=
  ⟨last.active.trans first.active, last.invocation.trans first.invocation, last.readonly.trans first.readonly,
    last.waiting.trans first.waiting, last.nextTicket.trans first.nextTicket, last.dispatched.trans first.dispatched,
    last.awaitingStart.trans first.awaitingStart, last.selected.trans first.selected,
    last.registry.trans first.registry, last.canonical.trans first.canonical,
    fun who => (last.tasks who).trans (first.tasks who)⟩

theorem context_keeps_each_task_view (before after : Runtime size) (context : Context before after) (who : Fin size) :
    (after.memory.tasks who).view = (before.memory.tasks who).view := congrArg TaskShape.view (context.tasks who)

theorem context_keeps_each_pending_stack (before after : Runtime size) (context : Context before after) (who : Fin size) :
    (after.memory.tasks who).pending = (before.memory.tasks who).pending := congrArg TaskShape.pending (context.tasks who)

theorem context_keeps_each_cached_depth (before after : Runtime size) (context : Context before after) (who : Fin size) :
    (after.memory.tasks who).arrayDepth = (before.memory.tasks who).arrayDepth := congrArg TaskShape.depth (context.tasks who)

theorem readonly_support_transitive (before middle after : Runtime size)
    (readonly : middle.readonly = before.readonly)
    (first : ReadonlySupport before middle) (last : ReadonlySupport middle after) : ReadonlySupport before after := by
  intro cell sealedCell
  have middleSealed : writable middle cell = false := by simp only [writable, readonly]; exact sealedCell
  rcases last cell middleSealed with unchanged | retired
  · rcases first cell sealedCell with older | retired
    · exact Or.inl (unchanged.trans older)
    · exact Or.inr (unchanged.trans retired)
  · exact Or.inr retired

theorem erasure_preserves_every_readonly_payload (before after : Runtime size)
    (subheap : CellArenaLaws.Subheap before.memory.cells after.memory.cells) : ReadonlySupport before after := by
  intro cell _
  cases loaded : CellOwners.lookup after.memory.cells cell with
  | none => exact Or.inr rfl
  | some value =>
      have old := subheap cell value loaded
      exact Or.inl old.symm

theorem fresh_append_preserves_every_old_readonly_payload (cfg : Config) (before after : Runtime size)
    (value : WeakSlots.Value) (domain : Domain cfg before)
    (cells : after.memory.cells = before.memory.cells ++ [some value]) : ReadonlySupport before after := by
  intro cell sealedCell
  have freshWritable := bounded_readonly_metadata_cannot_mark_the_next_fresh_cell cfg before domain
  have different : cell ≠ before.memory.cells.length := by
    intro same
    rw [same, freshWritable] at sealedCell
    cases sealedCell
  exact Or.inl (by rw [cells, CellOwners.lookup_append_new_cell, ite_eq_right different])

theorem guarded_assignment_preserves_every_readonly_payload (before after : Runtime size)
    (cell : Nat) (value : WeakSlots.Value) (allowed : writable before cell = true)
    (cells : after.memory.cells = before.memory.cells.set cell (some value)) : ReadonlySupport before after := by
  intro old sealedCell
  have different : cell ≠ old := by
    intro same
    rw [← same, allowed] at sealedCell
    cases sealedCell
  exact Or.inl (by rw [cells]; exact CellOwners.lookup_set_elsewhere _ cell old (some value) different)

theorem unchanged_context_preserves_native_view_alignment (cfg : Config)
    (before after : Runtime size) (context : Context before after) (valid : NativeAlignment cfg before) :
    NativeAlignment cfg after := by
  refine ⟨?_,?_,?_⟩
  · intro who
    rw [context_keeps_each_cached_depth before after context who]
    unfold MixedLifetime.Task.frameOwners
    rw [context_keeps_each_pending_stack before after context who]
    exact valid.depths who
  · intro who frame member
    rw [context_keeps_each_pending_stack before after context who] at member
    exact valid.targets who frame member
  · intro who
    have view := context_keeps_each_task_view before after context who
    have depth := context_keeps_each_cached_depth before after context who
    rw [context.waiting, view, depth]
    exact valid.views who

theorem framed_retained_invocation_root_preserves_its_actual_readonly_value (cfg : Config) (ancestors : List Nat)
    (before after : Runtime size) (cell : Nat) (ownership : FramedOwnership cfg ancestors after)
    (invocation : after.invocation = some cell) (sealedCell : writable before cell = false)
    (loaded : CellOwners.lookup before.memory.cells cell = some (.strong cfg.target))
    (support : ReadonlySupport before after) : CellOwners.lookup after.memory.cells cell = some (.strong cfg.target) := by
  have root : cell ∈ MixedLifetimeFinalization.roots after :=
    List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inl (by rw [invocation]; exact List.mem_cons_self))))))
  rcases framed_retained_extended_root_has_an_actual_payload cfg ancestors after ownership cell root with ⟨value, actual⟩
  rcases support cell sealedCell with unchanged | retired
  · exact unchanged.trans loaded
  · rw [retired] at actual; cases actual

theorem retained_invocation_root_preserves_its_actual_readonly_value (cfg : Config)
    (before after : Runtime size) (cell : Nat) (ownership : Ownership cfg after)
    (invocation : after.invocation = some cell) (sealedCell : writable before cell = false)
    (loaded : CellOwners.lookup before.memory.cells cell = some (.strong cfg.target))
    (support : ReadonlySupport before after) : CellOwners.lookup after.memory.cells cell = some (.strong cfg.target) :=
  framed_retained_invocation_root_preserves_its_actual_readonly_value cfg [] before after cell ownership invocation sealedCell loaded support

theorem framed_retained_body_context_preserves_ticket_alignment (cfg : Config) (ancestors : List Nat)
    (before after : Runtime size) (context : Context before after) (ownership : FramedOwnership cfg ancestors after)
    (support : ReadonlySupport before after) (active : before.active.isSome = true)
    (valid : Aligned cfg before) : Aligned cfg after := by
  cases ticketEq : before.active with
  | none => rw [ticketEq] at active; cases active
  | some ticket =>
      have previous := valid
      simp only [Aligned, ticketEq] at previous
      have afterTicket : after.active = some ticket := context.active.trans ticketEq
      simp only [Aligned, afterTicket]
      refine ⟨previous.1.trans context.selected.symm, context.invocation.trans previous.2.1, ?_, ?_,
        previous.2.2.2.2.1.trans context.waiting.symm, ?_⟩
      · exact framed_retained_invocation_root_preserves_its_actual_readonly_value cfg ancestors before after ticket.argument ownership
          (context.invocation.trans previous.2.1) previous.2.2.2.1 previous.2.2.1 support
      · simpa only [writable, context.readonly] using previous.2.2.2.1
      · intro pending continuation
        have old := previous.2.2.2.2.2 pending continuation
        exact ⟨old.1, (context_keeps_each_task_view before after context ticket.task).trans old.2⟩


theorem retained_body_context_preserves_ticket_alignment (cfg : Config)
    (before after : Runtime size) (context : Context before after) (ownership : Ownership cfg after)
    (support : ReadonlySupport before after) (active : before.active.isSome = true)
    (valid : Aligned cfg before) : Aligned cfg after :=
  framed_retained_body_context_preserves_ticket_alignment cfg [] before after context ownership support active valid

theorem native_detachment_keeps_arena_length (cfg : Config)
    (state after : State size) (cell : Nat) (old : Option WeakSlots.Value)
    (completed : detach cfg cell state = some (after, old)) : after.cells.length = state.cells.length := by
  unfold detach at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨result, native, same⟩
  cases same
  have storage := HolderDetach.successful_detachment_storage_cases cfg.keys state.holders cell state.cells CellOwners.lookup
    (fun cells location => cells.set location none) result native
  rcases storage with retained | ⟨_, _, _, erased⟩
  · rw [retained.2]
  · rw [erased, List.length_set]

theorem native_detachment_keeps_runtime_restoration_context (cfg : Config)
    (runtime : Runtime size) (memory : State size) (cell : Nat) (old : Option WeakSlots.Value)
    (completed : detach cfg cell runtime.memory = some (memory, old)) : Context runtime { runtime with memory } := by
  have control := MixedLifetimeLaws.scalar_detachment_keeps_control cfg cell runtime.memory memory old completed
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,control.2.2.2.2.1,control.2.2.1,control.2.2.2.1,?_⟩
  intro who
  rw [control.1]

theorem framed_active_cell_release_preserves_the_callback_context (cfg : Config) (ancestors : List Nat)
    (before after : Runtime size) (cell : Nat) (active : before.active.isSome = true)
    (completed : dropCell cfg cell before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ after.memory.cells.length = before.memory.cells.length ∧
      (Domain cfg before → FramedOwnership cfg ancestors after → Domain cfg after) := by
  unfold dropCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨memory, old⟩, detached, completed⟩
  let staged : Runtime size := { before with memory }
  have nativeContext := native_detachment_keeps_runtime_restoration_context cfg before memory cell old detached
  have nativeControl := MixedLifetimeLaws.scalar_detachment_keeps_control cfg cell before.memory memory old detached
  have subheap := MixedLifetimeRelease.native_detachment_is_a_subheap cfg before.memory memory cell old detached
  have length := native_detachment_keeps_arena_length cfg before.memory memory cell old detached
  have publication : ∃ counter, after = { staged with memory := { memory with objects := counter } } := by
    cases old with
    | none => cases completed; exact ⟨memory.objects, rfl⟩
    | some value =>
        rcases MixedLifetimeCallbackPreservation.active_dispatch_changes_only_the_object_counter cfg staged after value active completed with
          ⟨counter, same, _⟩
        exact ⟨counter, same⟩
  rcases publication with ⟨counter, same⟩
  subst after
  have context : Context before { staged with memory := { memory with objects := counter } } :=
    ⟨nativeContext.active,nativeContext.invocation,nativeContext.readonly,nativeContext.waiting,
      nativeContext.nextTicket,nativeContext.dispatched,nativeContext.awaitingStart,nativeContext.selected,
      nativeContext.registry,nativeContext.canonical,nativeContext.tasks⟩
  refine ⟨context, erasure_preserves_every_readonly_payload before _ subheap, length, ?_⟩
  intro domain ownership
  apply framed_erasure_preserves_the_supported_callback_domain cfg ancestors before _ domain ownership subheap
  · intro location member
    simp only [parentRoles, parentCells, continuationRoots, staged] at member ⊢
    rw [nativeControl.1] at member
    exact member
  · intro location member
    simp only [childCells, staged] at member ⊢
    rw [nativeControl.1, nativeControl.2.2.2.1] at member
    exact member
  · intro location member
    exact member
  · exact Nat.le_of_eq length.symm


theorem active_cell_release_preserves_the_callback_context (cfg : Config)
    (before after : Runtime size) (cell : Nat) (active : before.active.isSome = true)
    (completed : dropCell cfg cell before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ after.memory.cells.length = before.memory.cells.length ∧
      (Domain cfg before → Ownership cfg after → Domain cfg after) :=
  framed_active_cell_release_preserves_the_callback_context cfg [] before after cell active completed

theorem actual_referent_text_write_preserves_context_and_domain (cfg : Config)
    (before after : Runtime size) (index : Nat) (text : String) (domain : Domain cfg before)
    (completed : writeReferentText cfg index text before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  unfold writeReferentText at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨value, _, completed⟩
  cases value <;> simp only at completed
  all_goals first | cases completed | skip
  split at completed
  · simp only [Option.bind_eq_some_iff] at completed
    rcases completed with ⟨cells, _, cell, _, old, loaded, completed⟩
    split at completed
    · rename_i allowed
      cases old with
      | undef | text _ | weak _ =>
          cases completed
          exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩,
            guarded_assignment_preserves_every_readonly_payload before _ cell (.text text) allowed rfl,
            plain_text_assignment_preserves_the_supported_domain cfg before cell _ text domain loaded⟩
      | strong target => cases completed
    · cases completed
  · cases completed

theorem actual_local_argument_preserves_context_and_domain (cfg : Config)
    (before after : Runtime size) (text : String) (domain : Domain cfg before)
    (completed : localArgument cfg text before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  have supported := actual_local_argument_entry_preserves_the_supported_domain cfg before after text domain completed
  cases arguments : before.arguments with
  | nil => simp only [localArgument, arguments] at completed; cases completed
  | cons previous rest =>
      simp only [localArgument, arguments, Bind.bind, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨value, _, allocated, freshened, same⟩
      cases same
      rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication cfg before.memory allocated (.text text) freshened] at supported ⊢
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩,
        fresh_append_preserves_every_old_readonly_payload cfg before _ (.text text) domain rfl, supported⟩

theorem actual_argument_observation_preserves_context_and_domain (cfg : Config)
    (before after : Runtime size) (domain : Domain cfg before)
    (completed : observeArgument before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  unfold observeArgument at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨cell, _, value, _, same⟩
  cases same
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩,
    fun _ _ => Or.inl rfl, ⟨domain.admitted,domain.children,domain.separated,domain.readonlyBounded⟩⟩


theorem unchanged_context_keeps_the_exact_child_inventory (before after : Runtime size)
    (context : Context before after) : childCells after.memory = childCells before.memory := by
  unfold childCells
  rw [context.canonical]
  congr 1
  apply congrArg (fun f => (List.finRange size).flatMap f)
  funext who
  rw [context_keeps_each_task_view before after context who, context_keeps_each_pending_stack before after context who]

theorem unchanged_payloads_and_reduced_roles_preserve_domain (cfg : Config)
    (before after : Runtime size) (domain : Domain cfg before) (context : Context before after)
    (cells : after.memory.cells = before.memory.cells)
    (parents : ∀ cell, cell ∈ parentRoles after → cell ∈ parentRoles before) : Domain cfg after := by
  have children := unchanged_context_keeps_the_exact_child_inventory before after context
  refine ⟨?_,?_,?_,?_⟩
  · rw [cells]; exact domain.admitted
  · rw [children, cells]; exact domain.children
  · rw [children]
    apply List.all_eq_true.mpr
    intro parent member
    exact List.all_eq_true.mp domain.separated parent (parents parent member)
  · rw [context.readonly, cells]; exact domain.readonlyBounded

theorem occurrence_budget_cannot_introduce_a_role (before after : List Nat) (cell : Nat)
    (budget : OwnershipCounters.occurrences cell after ≤ OwnershipCounters.occurrences cell before)
    (member : cell ∈ after) : cell ∈ before := by
  apply nonzero_occurrence_identifies_a_member cell before
  intro zero
  have afterZero : OwnershipCounters.occurrences cell after = 0 := by omega
  exact (OwnershipCounters.occurrences_zero_iff_absent cell after).mp afterZero member


def taskParents (task : MixedLifetime.Task) : List Nat :=
  task.binding :: (task.pending.filterMap (fun frame => match frame with
    | .hash previous => some previous | .array _ _ _ => none) ++ task.captured)

theorem task_update_keeps_parent_inventory (state : State size) (next : MixedLifetime.Task)
    (same : taskParents next = taskParents (state.tasks state.selected)) :
    parentCells (setTask state next) = parentCells state := by
  have fields := MixedLifetimePreservation.updated_task_keeps_a_field state next taskParents same
  unfold parentCells
  apply congrArg (fun f => (List.finRange size).flatMap f)
  funext who
  exact fields who

theorem register_update_retains_context_and_supported_domain (cfg : Config)
    (before : Runtime size) (next : MixedLifetime.Task) (counter : OwnershipCounters.Table)
    (shape : taskShape next = taskShape (before.memory.tasks before.memory.selected))
    (parents : taskParents next = taskParents (before.memory.tasks before.memory.selected))
    (domain : Domain cfg before) :
    let after := { before with memory := { setTask before.memory next with objects := counter } }
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  let after : Runtime size := { before with memory := { setTask before.memory next with objects := counter } }
  have context : Context before after :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      MixedLifetimePreservation.updated_task_keeps_a_field before.memory next taskShape shape⟩
  refine ⟨context, fun _ _ => Or.inl rfl, ?_⟩
  apply unchanged_payloads_and_reduced_roles_preserve_domain cfg before after domain context rfl
  intro cell member
  have same : parentRoles after = parentRoles before := by
    unfold parentRoles
    change parentCells (setTask before.memory next) ++ continuationRoots before = parentCells before.memory ++ continuationRoots before
    rw [task_update_keeps_parent_inventory before.memory next parents]
  rw [same] at member
  exact member

theorem actual_value_rescue_preserves_context_and_domain (cfg : Config)
    (before after : Runtime size) (domain : Domain cfg before)
    (completed : rescueValue cfg before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  unfold rescueValue at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨value, _, acquired, acquisition, same⟩
  have acquiredEq := MixedLifetimePreservation.acquisition_changes_only_the_target_counter cfg before.memory acquired
    (WeakSlots.copyValue before.memory.registry value) acquisition
  cases same
  rw [acquiredEq]
  exact register_update_retains_context_and_supported_domain cfg before _ _ rfl rfl domain

theorem actual_rescued_value_drop_preserves_context_and_domain (cfg : Config)
    (before after : Runtime size) (domain : Domain cfg before) (active : before.active.isSome = true)
    (completed : dropRescuedValue cfg before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  cases copies : (before.memory.tasks before.memory.selected).copies with
  | nil => simp only [dropRescuedValue, copies] at completed; cases completed
  | cons value rest =>
      simp only [dropRescuedValue, copies] at completed
      let next : MixedLifetime.Task := { before.memory.tasks before.memory.selected with copies := rest }
      let staged : Runtime size := { before with memory := setTask before.memory next }
      rcases MixedLifetimeCallbackPreservation.active_dispatch_changes_only_the_object_counter cfg staged after value active completed with
        ⟨counter, same, _⟩
      subst after
      exact register_update_retains_context_and_supported_domain cfg before next counter rfl rfl domain


theorem capture_adds_no_native_parent_except_its_actual_cell (state : State size) (cell query : Nat)
    (member : query ∈ parentCells (setTask state { state.tasks state.selected with captured := cell :: (state.tasks state.selected).captured })) :
    query = cell ∨ query ∈ parentCells state := by
  simp only [parentCells, List.mem_flatMap] at member
  rcases member with ⟨who, present, member⟩
  by_cases selected : who = state.selected
  · subst who
    simp only [setTask, ↓reduceIte, List.mem_cons, List.mem_append] at member
    rcases member with binding | saved | fresh | prior
    · exact Or.inr (List.mem_flatMap.mpr ⟨state.selected, present, List.mem_cons.mpr (Or.inl binding)⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨state.selected, present,
        List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl saved)))⟩)
    · exact Or.inl fresh
    · exact Or.inr (List.mem_flatMap.mpr ⟨state.selected, present,
        List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr prior)))⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨who, present,
      by simpa only [setTask, ite_eq_right selected] using member⟩)

theorem actual_argument_capture_preserves_context_and_domain (cfg : Config)
    (before after : Runtime size) (domain : Domain cfg before)
    (completed : rescueCell cfg before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  unfold rescueCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨cell, argument, value, _, same⟩
  cases same
  let next : MixedLifetime.Task := { before.memory.tasks before.memory.selected with captured := cell :: (before.memory.tasks before.memory.selected).captured }
  let result : Runtime size := { before with memory := { setTask before.memory next with
    holders := OwnershipCounters.acquire cfg.keys before.memory.holders cell } }
  change Context before result ∧ ReadonlySupport before result ∧ Domain cfg result
  have context : Context before result :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      MixedLifetimePreservation.updated_task_keeps_a_field before.memory next taskShape rfl⟩
  refine ⟨context, fun _ _ => Or.inl rfl, ?_⟩
  have source : cell ∈ before.arguments := ArrayScopes.get_at_returns_member before.arguments 0 cell argument
  have sourceRole : cell ∈ parentRoles before :=
    List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr source)))))
  apply unchanged_payloads_and_reduced_roles_preserve_domain cfg before result domain context rfl
  intro query member
  rcases List.mem_append.mp member with native | continuation
  · rcases capture_adds_no_native_parent_except_its_actual_cell before.memory cell query native with same | prior
    · subst query; exact sourceRole
    · exact List.mem_append.mpr (Or.inl prior)
  · exact List.mem_append.mpr (Or.inr continuation)


theorem removing_argument_head_preserves_the_supported_domain (cfg : Config)
    (before : Runtime size) (cell : Nat) (rest : List Nat) (domain : Domain cfg before)
    (arguments : before.arguments = cell :: rest) :
    let staged := { before with arguments := rest }
    Context before staged ∧ ReadonlySupport before staged ∧ Domain cfg staged := by
  let staged : Runtime size := { before with arguments := rest }
  have context : Context before staged := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  refine ⟨context, fun _ _ => Or.inl rfl, ?_⟩
  apply unchanged_payloads_and_reduced_roles_preserve_domain cfg before staged domain context rfl
  intro query member
  apply occurrence_budget_cannot_introduce_a_role (parentRoles before) (parentRoles staged) query ?_ member
  simp only [parentRoles, continuationRoots, staged, arguments, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
  omega

theorem framed_actual_argument_clearing_preserves_context_and_domain (cfg : Config) (ancestors : List Nat)
    (fuel : Nat) (before after : Runtime size) (ownership : FramedOwnership cfg ancestors before)
    (domain : Domain cfg before) (active : before.active.isSome = true)
    (completed : clearArguments cfg fuel before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  induction fuel generalizing before with
  | zero =>
      simp only [clearArguments] at completed
      split at completed
      · cases completed; exact ⟨context_reflexive after, fun _ _ => Or.inl rfl, domain⟩
      · cases completed
  | succ fuel ih =>
      cases arguments : before.arguments with
      | nil =>
          simp only [clearArguments, arguments] at completed
          cases completed; exact ⟨context_reflexive after, fun _ _ => Or.inl rfl, domain⟩
      | cons cell rest =>
          simp only [clearArguments, arguments, Bind.bind, Option.bind_eq_some_iff] at completed
          rcases completed with ⟨next, released, completed⟩
          let staged : Runtime size := { before with arguments := rest }
          have stagedFacts := removing_argument_head_preserves_the_supported_domain cfg before cell rest domain arguments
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
          have nextOwnership := MixedLifetimeCallbackPreservation.framed_active_cell_release_restores_exact_ownership cfg ancestors staged next cell
            ownership.occupied pending ownership.objects active alive (ownership.canonical.trans alive) released
          have native := framed_active_cell_release_preserves_the_callback_context cfg ancestors staged next cell active released
          have prefixContext := context_transitive before staged next stagedFacts.1 native.1
          have prefixSupport := readonly_support_transitive before staged next rfl stagedFacts.2.1 native.2.1
          have nextDomain := native.2.2.2 stagedFacts.2.2 nextOwnership
          have nextActive : next.active.isSome = true := by rw [prefixContext.active]; exact active
          have suffix := ih next nextOwnership nextDomain nextActive completed
          exact ⟨context_transitive before next after prefixContext suffix.1,
            readonly_support_transitive before next after prefixContext.readonly prefixSupport suffix.2.1, suffix.2.2⟩


theorem actual_argument_clearing_preserves_context_and_domain (cfg : Config)
    (fuel : Nat) (before after : Runtime size) (ownership : Ownership cfg before)
    (domain : Domain cfg before) (active : before.active.isSome = true)
    (completed : clearArguments cfg fuel before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after :=
  framed_actual_argument_clearing_preserves_context_and_domain cfg [] fuel before after ownership domain active completed

theorem removing_capture_cannot_add_native_parent_roles (state : State size)
    (cell : Nat) (rest : List Nat) (captured : (state.tasks state.selected).captured = cell :: rest)
    (query : Nat) (member : query ∈ parentCells (setTask state { state.tasks state.selected with captured := rest })) :
    query ∈ parentCells state := by
  simp only [parentCells, List.mem_flatMap] at member ⊢
  rcases member with ⟨who, present, member⟩
  refine ⟨who,present,?_⟩
  by_cases selected : who = state.selected
  · subst who
    simp only [setTask, ↓reduceIte, List.mem_cons, List.mem_append] at member
    rw [captured]
    simp only [List.mem_cons, List.mem_append]
    rcases member with binding | saved | alias
    · exact Or.inl binding
    · exact Or.inr (Or.inl saved)
    · exact Or.inr (Or.inr (Or.inr alias))
  · simpa only [setTask, ite_eq_right selected] using member

theorem actual_rescued_cell_drop_preserves_context_and_domain (cfg : Config)
    (before after : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (completed : dropRescuedCell cfg before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  have afterOwnership := MixedLifetimeCallbackPreservation.dropping_a_rescued_cell_preserves_active_ownership cfg before after ownership active completed
  cases captured : (before.memory.tasks before.memory.selected).captured with
  | nil => simp only [dropRescuedCell, captured] at completed; cases completed
  | cons cell rest =>
      simp only [dropRescuedCell, captured] at completed
      let next : MixedLifetime.Task := { before.memory.tasks before.memory.selected with captured := rest }
      let staged : Runtime size := { before with memory := setTask before.memory next }
      have stagedContext : Context before staged :=
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
          MixedLifetimePreservation.updated_task_keeps_a_field before.memory next taskShape rfl⟩
      have stagedDomain : Domain cfg staged := by
        apply unchanged_payloads_and_reduced_roles_preserve_domain cfg before staged domain stagedContext rfl
        intro query member
        rcases List.mem_append.mp member with native | external
        · exact List.mem_append.mpr (Or.inl (removing_capture_cannot_add_native_parent_roles before.memory cell rest captured query native))
        · exact List.mem_append.mpr (Or.inr external)
      have native := active_cell_release_preserves_the_callback_context cfg staged after cell active completed
      exact ⟨context_transitive before staged after stagedContext native.1,
        readonly_support_transitive before staged after rfl (fun _ _ => Or.inl rfl) native.2.1,
        native.2.2.2 stagedDomain afterOwnership⟩

theorem framed_actual_argument_local_exit_preserves_context_and_domain (cfg : Config) (ancestors : List Nat)
    (before after : Runtime size) (ownership : FramedOwnership cfg ancestors before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (completed : leaveArgument cfg before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  have afterOwnership := MixedLifetimeCallbackPreservation.framed_leaving_an_argument_local_preserves_active_ownership cfg ancestors before after ownership active completed
  cases saved : before.argumentFrames with
  | nil =>
      cases arguments : before.arguments <;> simp only [leaveArgument, arguments, saved] at completed <;> cases completed
  | cons previous rest =>
      cases arguments : before.arguments with
      | nil =>
          simp only [leaveArgument, arguments, saved] at completed
          cases completed
          have context : Context before { before with arguments := [previous], argumentFrames := rest } :=
            ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
          refine ⟨context, fun _ _ => Or.inl rfl, ?_⟩
          apply unchanged_payloads_and_reduced_roles_preserve_domain cfg before _ domain context rfl
          intro query member
          apply occurrence_budget_cannot_introduce_a_role (parentRoles before) _ query ?_ member
          simp only [parentRoles, continuationRoots, arguments, saved, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
          omega
      | cons outgoing remaining =>
          simp only [leaveArgument, arguments, saved] at completed
          let staged : Runtime size := { before with arguments := previous :: remaining, argumentFrames := rest }
          have stagedContext : Context before staged := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
          have stagedDomain : Domain cfg staged := by
            apply unchanged_payloads_and_reduced_roles_preserve_domain cfg before staged domain stagedContext rfl
            intro query member
            apply occurrence_budget_cannot_introduce_a_role (parentRoles before) _ query ?_ member
            simp only [parentRoles, continuationRoots, staged, arguments, saved, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
            omega
          have native := framed_active_cell_release_preserves_the_callback_context cfg ancestors staged after outgoing active completed
          exact ⟨context_transitive before staged after stagedContext native.1,
            readonly_support_transitive before staged after rfl (fun _ _ => Or.inl rfl) native.2.1,
            native.2.2.2 stagedDomain afterOwnership⟩


theorem actual_argument_local_exit_preserves_context_and_domain (cfg : Config)
    (before after : Runtime size) (ownership : Ownership cfg before) (domain : Domain cfg before)
    (active : before.active.isSome = true) (completed : leaveArgument cfg before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after :=
  framed_actual_argument_local_exit_preserves_context_and_domain cfg [] before after ownership domain active completed

theorem every_supported_body_instruction_preserves_context_and_domain (cfg : Config)
    (instruction : Instruction) (before after : Runtime size)
    (ownership : Ownership cfg before) (domain : Domain cfg before) (active : before.active.isSome = true)
    (body : instruction.isFinish = false) (completed : execute cfg instruction before = some after) :
    Context before after ∧ ReadonlySupport before after ∧ Domain cfg after := by
  cases instruction with
  | observe => exact actual_argument_observation_preserves_context_and_domain cfg before after domain completed
  | copy => exact actual_value_rescue_preserves_context_and_domain cfg before after domain completed
  | capture => exact actual_argument_capture_preserves_context_and_domain cfg before after domain completed
  | clear => exact actual_argument_clearing_preserves_context_and_domain cfg _ before after ownership domain active completed
  | «local» text => exact actual_local_argument_preserves_context_and_domain cfg before after text domain completed
  | leave => exact actual_argument_local_exit_preserves_context_and_domain cfg before after ownership domain active completed
  | write index text => exact actual_referent_text_write_preserves_context_and_domain cfg before after index text domain completed
  | dropCopy => exact actual_rescued_value_drop_preserves_context_and_domain cfg before after domain active completed
  | dropCapture => exact actual_rescued_cell_drop_preserves_context_and_domain cfg before after ownership domain active completed
  | finish => cases body

theorem selected_instruction_is_inside_the_code (code : List Instruction) (index : Nat) (instruction : Instruction)
    (loaded : ArrayLocal.getAt code index = some instruction) : index < code.length := by
  induction code generalizing index with
  | nil => cases loaded
  | cons head rest ih =>
      cases index with
      | zero => exact Nat.zero_lt_succ _
      | succ index => exact Nat.succ_lt_succ (ih index loaded)

theorem actual_framed_callback_body_tick_preserves_boundary_and_context (cfg : Config) (retained : List Nat)
    (cursor after : Cursor size) (valid : FramedWellFormed cfg retained cursor) (body : after.done = false)
    (operation : ∀ instruction runtime,
      ArrayLocal.getAt cursor.code cursor.next = some instruction → instruction.isFinish = false →
      execute cfg instruction cursor.runtime = some runtime →
      FramedOwnership cfg retained runtime ∧ Context cursor.runtime runtime ∧
        ReadonlySupport cursor.runtime runtime ∧ Domain cfg runtime)
    (completed : tick cfg cursor = some after) :
    FramedWellFormed cfg retained after ∧ Context cursor.runtime after.runtime := by
  unfold tick at completed
  split at completed
  · cases completed
  · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
    rcases completed with ⟨ticket, active, completed⟩
    split at completed
    · rename_i matchesTicket
      simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨instruction, loaded, runtime, executed, same⟩
      cases same
      change instruction.isFinish = false at body
      have activeFlag : cursor.runtime.active.isSome = true := by rw [active]; rfl
      obtain ⟨ownership,native⟩ := operation instruction runtime loaded body executed
      let marked : Runtime size := { runtime with awaitingStart := false }
      have markedOwnership : FramedOwnership cfg retained marked :=
        ⟨ownership.counted,ownership.occupied,ownership.objects,ownership.live,ownership.canonical⟩
      have context : Context cursor.runtime marked :=
        ⟨native.1.active,native.1.invocation,native.1.readonly,native.1.waiting,native.1.nextTicket,native.1.dispatched,
          valid.registered.symm,native.1.selected,native.1.registry,native.1.canonical,native.1.tasks⟩
      have domain : Domain cfg marked :=
        ⟨native.2.2.admitted,native.2.2.children,native.2.2.separated,native.2.2.readonlyBounded⟩
      refine ⟨?_,context⟩
      refine ⟨markedOwnership, domain, unchanged_context_preserves_native_view_alignment cfg cursor.runtime marked context valid.native,
        framed_retained_body_context_preserves_ticket_alignment cfg retained cursor.runtime marked context markedOwnership native.2.1 activeFlag valid.alignment,
        ?_, ?_, ?_, ?_, rfl⟩
      · intro identity member
        rw [context.dispatched] at member
        rw [context.nextTicket]
        exact valid.history identity member
      · unfold PublishedHistory
        rw [context.dispatched, context.active, context.nextTicket]
        exact valid.publication
      · exact Nat.succ_le_of_lt (selected_instruction_is_inside_the_code cursor.code cursor.next instruction loaded)
      · change if instruction.isFinish then marked.active = none else
          ∃ ticket, marked.active = some ticket ∧ ticket.identity = cursor.ticket ∧ ticket.task = cursor.task
        rw [body]
        exact ⟨ticket,context.active.trans active,matchesTicket.1,matchesTicket.2.1⟩
    · cases completed

theorem actual_framed_callback_body_tick_preserves_the_public_boundary (cfg : Config) (retained : List Nat)
    (cursor after : Cursor size) (valid : FramedWellFormed cfg retained cursor) (body : after.done = false)
    (operation : ∀ instruction runtime,
      ArrayLocal.getAt cursor.code cursor.next = some instruction → instruction.isFinish = false →
      execute cfg instruction cursor.runtime = some runtime →
      FramedOwnership cfg retained runtime ∧ Context cursor.runtime runtime ∧
        ReadonlySupport cursor.runtime runtime ∧ Domain cfg runtime)
    (completed : tick cfg cursor = some after) : FramedWellFormed cfg retained after :=
  (actual_framed_callback_body_tick_preserves_boundary_and_context cfg retained cursor after valid body operation completed).1

theorem actual_callback_body_tick_preserves_the_public_boundary (cfg : Config)
    (cursor after : Cursor size) (valid : WellFormed cfg cursor) (body : after.done = false)
    (completed : tick cfg cursor = some after) : WellFormed cfg after := by
  apply actual_framed_callback_body_tick_preserves_the_public_boundary cfg [] cursor after valid body _ completed
  intro instruction runtime _loaded body executed
  have active := successful_tick_has_an_active_input cfg cursor after completed
  exact ⟨MixedLifetimeCallbackPreservation.every_supported_body_instruction_preserves_accounted_ownership cfg instruction
      cursor.runtime runtime valid.ownership active body executed,
    every_supported_body_instruction_preserves_context_and_domain cfg instruction cursor.runtime runtime
      valid.ownership valid.domain active body executed⟩


theorem every_successful_body_schedule_preserves_the_public_boundary (cfg : Config)
    (commands : List MixedLifetimeCallbackCursor.Command) (cursor after : Cursor size) (valid : WellFormed cfg cursor)
    (body : after.done = false) (completed : run cfg commands cursor = some after) : WellFormed cfg after := by
  induction commands generalizing cursor with
  | nil => cases completed; exact valid
  | cons command rest ih =>
      simp only [run, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, first, completed⟩
      have nextBody : next.done = false := by
        cases flag : next.done with
        | false => rfl
        | true =>
            have finished := MixedLifetimeCallbackPreservation.scheduler_traces_keep_completed_callbacks_complete cfg rest next after flag completed
            rw [body] at finished
            cases finished
      have nextValid : WellFormed cfg next := by
        cases command with
        | tick => exact actual_callback_body_tick_preserves_the_public_boundary cfg cursor next valid nextBody first
        | pause => cases first; exact scheduler_pause_preserves_callback_boundary cfg cursor valid
        | resume => cases first; exact scheduler_resume_preserves_callback_boundary cfg cursor valid
      exact ih next nextValid completed

end PerlLocal.MixedLifetimeCallbackContext
