import PerlLocal.StructuralArrayExecutionInvariant

/-! Capability and phase establishment through actual queued detachment.
Transient detachment retains counted/coherent storage while its payload owner
still awaits dispatch; it is not asserted to be a complete ready state. -/
namespace PerlLocal.StructuralArrayDequeuePhase
open StructuralArrayLifetime StructuralArrayLifetimeLaws StructuralArrayExecutionInvariant
open MixedLifetimeFinalizationLaws MixedLifetimeCallbackDomain MixedLifetimeCallbackContext
open MixedLifetimeCallbackCursor

theorem dropping_a_queue_head_retains_only_preexisting_structural_roots
    (context : StructuralArrayLifetime.Context) (head : Nat) (tail : List Nat)
    (queued : context.releases = head :: tail) (cell : Nat)
    (member : cell ∈ ({ context with releases := tail } : StructuralArrayLifetime.Context).roots) :
    cell ∈ context.roots := by
  simp only [StructuralArrayLifetime.Context.roots,queued,List.mem_append,List.mem_cons] at member ⊢
  exact member.elim Or.inl (fun present => Or.inr (Or.inr present))

theorem queue_head_removal_preserves_layout_under_reduced_children_and_monotone_arena
    (cfg : StructuralArrayLifetime.Config) (before : State size)
    (after : MixedLifetimeFinalization.Runtime size) (head : Nat) (tail : List Nat)
    (layout : AdmittedLayout cfg before) (queued : before.context.releases = head :: tail)
    (children : ∀ cell, cell ∈ MixedLifetime.childCells after.memory → cell ∈ MixedLifetime.childCells before.runtime.memory)
    (length : before.runtime.memory.cells.length ≤ after.memory.cells.length) :
    AdmittedLayout cfg { context := { before.context with releases := tail },runtime := after } := by
  refine ⟨layout.distinct,layout.retained,layout.frames,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro outer member
    have prior := List.all_eq_true.mp layout.separated outer
      (dropping_a_queue_head_retains_only_preexisting_structural_roots before.context head tail queued outer member)
    apply List.all_eq_true.mpr
    intro child member
    exact List.all_eq_true.mp prior child (children child member)
  · cases observed : before.context.scalarObserver with
    | none => rfl
    | some cell =>
        have bounded := layout.observerBounded
        rw [observed] at bounded
        have old : cell < before.runtime.memory.cells.length := of_decide_eq_true bounded
        change decide (cell < after.memory.cells.length) = true
        exact decide_eq_true (Nat.lt_of_lt_of_le old length)

structure DetachedInventory (cfg : StructuralArrayLifetime.Config) (before : State size) (tail : List Nat)
    (runtime : MixedLifetimeFinalization.Runtime size) (retained : List Nat := []) : Prop where
  coherent : CellArenaLaws.Coherent cfg.child.keys runtime.memory.cells runtime.memory.holders
  counted : ∀ cell, OwnershipCounters.get cfg.child.keys runtime.memory.holders cell =
    OwnershipCounters.occurrences cell ((retained ++ ({ before.context with releases := tail } : StructuralArrayLifetime.Context).roots) ++
      MixedLifetimeFinalization.roots runtime)
  domain : Domain cfg.child runtime
  native : NativeAlignment cfg.child runtime
  context : MixedLifetimeCallbackContext.Context before.runtime runtime
  length : runtime.memory.cells.length = before.runtime.memory.cells.length
  layout : AdmittedLayout cfg { context := { before.context with releases := tail },runtime }

theorem actual_dequeue_detachment_preserves_the_counted_storage_domain {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (before : State size) (head : Nat) (tail : List Nat)
    (memory : MixedLifetime.State size) (old : Option WeakSlots.Value)
    (valid : Ready cfg before retained) (queued : before.context.releases = head :: tail)
    (completed : MixedLifetime.detach cfg.child head before.runtime.memory = some (memory,old)) :
    DetachedInventory cfg before tail { before.runtime with memory } retained := by
  let staged : MixedLifetimeFinalization.Runtime size := { before.runtime with memory }
  have safe := MixedLifetimePreservation.actual_detachment_keeps_occupancy_and_exact_delta
    cfg.child before.runtime.memory memory head old valid.ownership.occupied completed
  have control := MixedLifetimeLaws.scalar_detachment_keeps_control cfg.child head before.runtime.memory memory old completed
  have context := native_detachment_keeps_runtime_restoration_context cfg.child before.runtime memory head old completed
  have sameRoots := MixedLifetimeCallbackPreservation.task_and_canonical_inventory_determine_extended_roots
    before.runtime memory control.1 control.2.2.2.1
  have counted : ∀ cell, OwnershipCounters.get cfg.child.keys memory.holders cell =
      OwnershipCounters.occurrences cell ((retained ++ ({ before.context with releases := tail } : StructuralArrayLifetime.Context).roots) ++
        MixedLifetimeFinalization.roots staged) := by
    intro cell
    have prior := valid.ownership.counted cell
    have delta := safe.2.1 cell
    have transfer := dequeue_transfers_exactly_one_actual_head_holder before.context head tail queued cell
    simp only [CounterRelease.occurrences_append] at prior ⊢
    rw [sameRoots]
    omega
  have children := unchanged_context_keeps_the_exact_child_inventory before.runtime staged context
  have parents : parentRoles staged = parentRoles before.runtime := by
    simp only [parentRoles,MixedLifetime.parentCells,MixedLifetimeFinalization.continuationRoots,staged]
    rw [control.1]
  have length := native_detachment_keeps_arena_length cfg.child before.runtime.memory memory head old completed
  have domain := counted_erasure_preserves_the_supported_callback_domain cfg.child
    (retained ++ ({ before.context with releases := tail } : StructuralArrayLifetime.Context).roots) before.runtime staged valid.domain
    counted safe.1 (MixedLifetimeRelease.native_detachment_is_a_subheap cfg.child before.runtime.memory memory head old completed)
    (fun cell member => parents ▸ member) (fun cell member => children ▸ member) (fun _ member => member) (Nat.le_of_eq length.symm)
  refine ⟨safe.1,counted,domain,unchanged_context_preserves_native_view_alignment cfg.child before.runtime staged context valid.native,
    context,length,?_⟩
  exact queue_head_removal_preserves_layout_under_reduced_children_and_monotone_arena cfg before staged head tail valid.layout queued
    (fun cell member => children ▸ member) (Nat.le_of_eq length.symm)

theorem actual_dequeue_without_child_establishes_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (before : State size) (after : MixedLifetimeFinalization.Runtime size) (head : Nat) (tail : List Nat)
    (valid : Ready cfg before retained) (queued : before.context.releases = head :: tail)
    (returned : after.active.isSome = false)
    (completed : MixedLifetimeFinalization.dropCell cfg.child head before.runtime = some after) :
    Ready cfg { context := { before.context with releases := tail },runtime := after } retained := by
  have inactive : before.runtime.active.isSome = false := by rw [valid.inactive]; rfl
  have owned := actual_dequeue_without_child_preserves_relative_ownership cfg before after head tail
    valid.ownership queued inactive returned completed
  unfold MixedLifetimeFinalization.dropCell at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨⟨memory,old⟩,detached,dispatched⟩ := completed
  have prefixInventory := actual_dequeue_detachment_preserves_the_counted_storage_domain cfg before head tail memory old valid queued detached
  let staged : MixedLifetimeFinalization.Runtime size := { before.runtime with memory }
  have publication : ∃ counter, after = { staged with memory := { memory with objects := counter } } := by
    cases old with
    | none => cases dispatched; exact ⟨memory.objects,rfl⟩
    | some value =>
        obtain ⟨counter,same,_⟩ := dispatch_without_callback_keeps_referent_liveness
          cfg.child staged after value inactive returned dispatched
        exact ⟨counter,same⟩
  obtain ⟨counter,same⟩ := publication
  subst after
  refine ⟨owned,?_,?_,?_,valid.inactive,valid.registered,valid.history,valid.publication,?_⟩
  · exact ⟨prefixInventory.domain.admitted,prefixInventory.domain.children,
      prefixInventory.domain.separated,prefixInventory.domain.readonlyBounded⟩
  · exact ⟨prefixInventory.native.depths,prefixInventory.native.targets,prefixInventory.native.views⟩
  · have alignment := valid.alignment
    simp only [Aligned,staged,valid.inactive] at alignment ⊢
    exact alignment
  · exact ⟨prefixInventory.layout.distinct,prefixInventory.layout.retained,prefixInventory.layout.frames,
      prefixInventory.layout.separated,prefixInventory.layout.observerBounded⟩

theorem actual_episode_establishes_no_private_callback_capabilities (cfg : MixedLifetime.Config)
    (before after : MixedLifetimeFinalization.Runtime size) (domain : Domain cfg before)
    (native : NativeAlignment cfg before) (history : FreshHistory before) (publication : PublishedHistory before)
    (waiting : before.waiting = none)
    (completed : MixedLifetimeFinalization.beginEpisode cfg before = some after) :
    Domain cfg after ∧ NativeAlignment cfg after ∧ Aligned cfg after ∧
      FreshHistory after ∧ PublishedHistory after ∧ after.waiting = none := by
  have admitted := actual_callback_entry_preserves_the_supported_domain cfg before after domain completed
  have historyAfter := (fresh_episode_does_not_reuse_a_prior_ticket cfg before after history completed).2
  have publicationAfter := actual_episode_publication_appends_one_fresh_latest_ticket cfg before after history publication completed
  have facts := successful_episode_publishes_one_fresh_readonly_argument cfg before after completed
  have shape := MixedLifetimeFinalizationOwnership.actual_episode_has_the_concrete_ownership_publication cfg before after completed
  have nativeAfter : NativeAlignment cfg after := by
    rw [shape]
    exact ⟨native.depths,native.targets,native.views⟩
  refine ⟨admitted,nativeAfter,?_,historyAfter,publicationAfter,?_⟩
  · rw [shape]
    refine ⟨rfl,rfl,?_,?_,rfl,?_⟩
    · have loaded := facts.2.2.1
      rw [shape] at loaded
      exact loaded
    · have readonly := facts.2.2.2.1
      rw [shape] at readonly
      exact readonly
    · intro pending impossible
      change before.waiting = some pending at impossible
      rw [waiting] at impossible
      cases impossible
  · rw [shape]
    exact waiting

theorem actual_dequeue_entering_a_child_establishes_registered_running {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (before : State size) (after : MixedLifetimeFinalization.Runtime size)
    (head : Nat) (tail : List Nat) (cursor : Cursor size)
    (valid : Ready cfg before retained) (queued : before.context.releases = head :: tail)
    (entered : after.active.isSome = true)
    (completed : MixedLifetimeFinalization.dropCell cfg.child head before.runtime = some after)
    (registered : MixedLifetimeCallbackCursor.start after cfg.callback = some cursor) :
    Running cfg { before.context with releases := tail } cursor retained := by
  have inactive : before.runtime.active.isSome = false := by rw [valid.inactive]; rfl
  have empty := valid.alignment
  simp only [Aligned,valid.inactive] at empty
  have owned := actual_dequeue_entering_a_child_preserves_relative_ownership cfg before after head tail
    valid.ownership queued inactive empty.1 empty.2.1 empty.2.2.1 entered completed
  unfold MixedLifetimeFinalization.dropCell at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨⟨memory,old⟩,detached,dispatched⟩ := completed
  have prefixInventory := actual_dequeue_detachment_preserves_the_counted_storage_domain cfg before head tail memory old valid queued detached
  let staged : MixedLifetimeFinalization.Runtime size := { before.runtime with memory }
  cases old with
  | none =>
      cases dispatched
      change before.runtime.active.isSome = true at entered
      rw [inactive] at entered
      cases entered
  | some value =>
      cases value with
      | undef | text _ | weak _ =>
          cases dispatched
          change before.runtime.active.isSome = true at entered
          rw [inactive] at entered
          cases entered
      | strong target =>
          obtain ⟨_correct,_one,counter,_released,began⟩ :=
            callback_entry_requires_an_actual_last_owner_decrement cfg.child staged after target inactive entered dispatched
          let consumed : MixedLifetimeFinalization.Runtime size := { staged with memory := { memory with objects := counter } }
          have consumedDomain : Domain cfg.child consumed :=
            ⟨prefixInventory.domain.admitted,prefixInventory.domain.children,
              prefixInventory.domain.separated,prefixInventory.domain.readonlyBounded⟩
          have consumedNative : NativeAlignment cfg.child consumed :=
            ⟨prefixInventory.native.depths,prefixInventory.native.targets,prefixInventory.native.views⟩
          obtain ⟨domain,native,aligned,history,publication,noPrivate⟩ :=
            actual_episode_establishes_no_private_callback_capabilities cfg.child consumed after consumedDomain consumedNative
              valid.history valid.publication empty.2.2.2 began
          have boundary := actual_start_establishes_the_framed_callback_boundary cfg.child
            (retained ++ ({ before.context with releases := tail } : StructuralArrayLifetime.Context).roots) after cfg.callback cursor
            owned aligned history publication domain native registered
          obtain ⟨registrationShape,code⟩ := actual_registration_keeps_the_runtime_and_supplied_code after cfg.callback cursor registered
          have episodeShape := MixedLifetimeFinalizationOwnership.actual_episode_has_the_concrete_ownership_publication cfg.child consumed after began
          have control := MixedLifetimeLaws.scalar_detachment_keeps_control cfg.child head before.runtime.memory memory (some (.strong target)) detached
          have sameChildren : MixedLifetime.childCells after.memory = MixedLifetime.childCells before.runtime.memory := by
            rw [episodeShape]
            change MixedLifetime.childCells memory = MixedLifetime.childCells before.runtime.memory
            simp only [MixedLifetime.childCells,control.1,control.2.2.2.1]
          have children : ∀ cell, cell ∈ MixedLifetime.childCells cursor.runtime.memory →
              cell ∈ MixedLifetime.childCells before.runtime.memory := by
            intro cell member
            rw [registrationShape] at member
            exact sameChildren ▸ member
          have length : before.runtime.memory.cells.length ≤ cursor.runtime.memory.cells.length := by
            rw [registrationShape,episodeShape]
            change before.runtime.memory.cells.length ≤ (memory.cells ++ [some (WeakSlots.Value.strong cfg.child.target)]).length
            simp only [List.length_append,List.length_singleton,prefixInventory.length]
            omega
          refine ⟨boundary,code,?_,?_⟩
          · rw [registrationShape]
            exact noPrivate
          · exact queue_head_removal_preserves_layout_under_reduced_children_and_monotone_arena
              cfg before cursor.runtime head tail valid.layout queued children length

theorem actual_ready_cleanup_step_preserves_the_full_execution_invariant {retained : List Nat}
    (cfg : StructuralArrayLifetime.Config) (before : State size) (after : Execution size)
    (valid : Ready cfg before retained)
    (completed : StructuralArrayLifetime.step cfg (.ready before) = some after) : Valid cfg after retained := by
  cases queued : before.context.releases with
  | nil => simp only [StructuralArrayLifetime.step,queued] at completed; cases completed
  | cons head tail =>
      simp only [StructuralArrayLifetime.step,queued,Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨runtime,released,entered⟩ := completed
      cases active : runtime.active.isSome with
      | false =>
          simp only [enterRuntime,active,Bool.false_eq_true,↓reduceIte] at entered
          cases entered
          exact actual_dequeue_without_child_establishes_ready cfg before runtime head tail valid queued active released
      | true =>
          simp only [enterRuntime,active,↓reduceIte,Bind.bind,Option.bind_eq_some_iff] at entered
          obtain ⟨cursor,registered,same⟩ := entered
          cases same
          exact actual_dequeue_entering_a_child_establishes_registered_running cfg before runtime head tail cursor
            valid queued active released registered

end PerlLocal.StructuralArrayDequeuePhase
