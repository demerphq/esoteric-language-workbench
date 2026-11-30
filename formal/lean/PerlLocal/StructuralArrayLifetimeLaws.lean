import PerlLocal.StructuralArrayLifetime

/-! Structural publication precedes cleanup. These laws describe actual
control/root transfers without enumerating a shadow canonical outer array. -/
namespace PerlLocal.StructuralArrayLifetimeLaws
open StructuralArrayLifetime
open MixedLifetimeFinalizationLaws

def contextOf : Execution size → Context
  | .ready state => state.context
  | .callback context _ => context

structure AdmittedLayout (cfg : Config) (state : State size) : Prop where
  distinct : state.context.object ≠ cfg.child.target
  retained : 0 < state.context.aliases
  frames : state.context.pending.all (fun frame => match frame with
    | .array target _ _ => decide (target = state.context.object)
    | .hash _ => false) = true
  separated : state.context.roots.all (fun outer => (MixedLifetime.childCells state.runtime.memory).all
    (fun child => decide (outer ≠ child))) = true
  observerBounded : (match state.context.scalarObserver with
    | none => true
    | some cell => decide (cell < state.runtime.memory.cells.length)) = true

theorem actual_outer_holdings_resolve_in_the_same_shared_arena (cfg : Config) (state : State size)
    (ownership : FramedOwnership cfg.child state.context.roots state.runtime)
    (cell : Nat) (member : cell ∈ state.context.roots) :
    ∃ value, CellOwners.lookup state.runtime.memory.cells cell = some value := by
  have nonzero : OwnershipCounters.occurrences cell
      (state.context.roots ++ MixedLifetimeFinalization.roots state.runtime) ≠ 0 := by
    intro zero
    exact (OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero (List.mem_append.mpr (Or.inl member))
  have positive : 0 < OwnershipCounters.get cfg.child.keys state.runtime.memory.holders cell := by
    rw [ownership.counted]; omega
  have occupied := (ownership.occupied cell).trans (decide_eq_true positive)
  cases loaded : CellOwners.lookup state.runtime.memory.cells cell with
  | none => rw [loaded] at occupied; cases occupied
  | some value => exact ⟨value,rfl⟩

theorem outer_aliases_preserve_the_same_positional_inventory_and_child_heap (state : State size) :
    (aliasOuter state).context.roots = state.context.roots ∧
      (aliasOuter state).runtime = state.runtime ∧
      (aliasOuter state).context.object = state.context.object := ⟨rfl,rfl,rfl⟩

theorem weak_scalar_observation_selects_a_real_slot_without_acquiring_ownership (index : Nat)
    (before after : State size) (completed : observeScalar index before = some after) :
    ∃ cell, ArrayLocal.getAt before.context.cells index = some (some cell) ∧
      after.context.scalarObserver = some cell ∧ after.runtime = before.runtime ∧
      after.context.roots = before.context.roots := by
  unfold observeScalar at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    rcases completed with ⟨selected,position,completed⟩
    cases selected with
    | none => cases completed
    | some cell =>
        simp only [Option.bind_eq_some_iff] at completed
        rcases completed with ⟨value,loaded,same⟩
        cases same
        exact ⟨cell,position,rfl,rfl,rfl⟩
  · cases completed

theorem outer_aliases_preserve_relative_ownership {retained : List Nat} (cfg : Config) (state : State size)
    (ownership : FramedOwnership cfg.child (retained ++ state.context.roots) state.runtime) :
    FramedOwnership cfg.child (retained ++ (aliasOuter state).context.roots) (aliasOuter state).runtime := ownership

theorem removing_a_head_moves_its_actual_holder_into_the_cleanup_queue (cfg : Config)
    (state : State size) (head : Option Nat) (tail : List (Option Nat))
    (ready : available state = true) (empty : state.context.releases = []) (cells : state.context.cells = head :: tail) :
    shift cfg state = some { state with context := { state.context with cells := tail,releases := head.toList } } ∧
      (∀ cell, OwnershipCounters.occurrences cell
        ({ state.context with cells := tail,releases := head.toList } : Context).roots =
        OwnershipCounters.occurrences cell state.context.roots) := by
  refine ⟨?_,?_⟩
  · simp only [shift,ready,↓reduceIte,cells]
  · intro cell
    cases head <;> simp only [Context.roots,cells,empty,List.filterMap_cons,id,Option.toList_none,Option.toList_some,
      List.append_nil,CounterRelease.occurrences_append,OwnershipCounters.occurrences] <;> omega

theorem a_published_head_removal_still_has_exact_relative_ownership {retained : List Nat} (cfg : Config)
    (state : State size) (head : Option Nat) (tail : List (Option Nat))
    (ownership : FramedOwnership cfg.child (retained ++ state.context.roots) state.runtime)
    (ready : available state = true) (empty : state.context.releases = []) (cells : state.context.cells = head :: tail) :
    FramedOwnership cfg.child (retained ++ ({ state.context with cells := tail,releases := head.toList } : Context).roots) state.runtime := by
  have transfer := (removing_a_head_moves_its_actual_holder_into_the_cleanup_queue cfg state head tail ready empty cells).2
  refine ⟨?_,ownership.occupied,ownership.objects,ownership.live,ownership.canonical⟩
  intro cell
  simpa only [CounterRelease.occurrences_append,transfer] using ownership.counted cell

/-- Root inventory is a specification projection: reordering actual holders
changes cleanup order, but never their multiplicity. -/
theorem occurrences_ignore_permutation (cell : Nat) (first last : List Nat)
    (permutation : first.Perm last) :
    OwnershipCounters.occurrences cell first = OwnershipCounters.occurrences cell last := by
  induction permutation with
  | nil => rfl
  | cons value _ ih => simp only [OwnershipCounters.occurrences,ih]
  | swap first second rest => simp only [OwnershipCounters.occurrences]; omega
  | trans _ _ ihFirst ihLast => exact ihFirst.trans ihLast

theorem unchanged_heap_and_root_multiplicity_preserve_relative_ownership {retained : List Nat}
    (cfg : Config) (before after : Context) (runtime : MixedLifetimeFinalization.Runtime size)
    (ownership : FramedOwnership cfg.child (retained ++ before.roots) runtime)
    (transferred : ∀ cell, OwnershipCounters.occurrences cell after.roots =
      OwnershipCounters.occurrences cell before.roots) :
    FramedOwnership cfg.child (retained ++ after.roots) runtime := by
  refine ⟨?_,ownership.occupied,ownership.objects,ownership.live,ownership.canonical⟩
  intro cell
  simpa only [CounterRelease.occurrences_append,transferred] using ownership.counted cell

theorem prefix_splice_moves_every_removed_holder_to_its_forward_queue
    (cfg : Config) (count : Nat) (state : State size)
    (ready : available state = true) (empty : state.context.releases = []) :
    ∃ after, splicePrefix cfg count state = some after ∧ after.runtime = state.runtime ∧
      after.context.cells = state.context.cells.drop count ∧ after.context.releases = (state.context.cells.take count).filterMap id ∧
      ∀ cell, OwnershipCounters.occurrences cell after.context.roots =
        OwnershipCounters.occurrences cell state.context.roots := by
  refine ⟨{ state with context := { state.context with cells := state.context.cells.drop count, releases := (state.context.cells.take count).filterMap id } },by simp only [splicePrefix,ready,↓reduceIte],rfl,rfl,rfl,?_⟩
  intro cell
  have splitCells := congrArg (fun cells : List (Option Nat) => cells.filterMap id)
    (List.take_append_drop count state.context.cells)
  rw [List.filterMap_append] at splitCells
  have counts := congrArg (OwnershipCounters.occurrences cell) splitCells
  simp only [CounterRelease.occurrences_append] at counts
  simp only [Context.roots,empty,List.append_nil,CounterRelease.occurrences_append]
  omega

theorem clear_moves_every_holder_to_its_reverse_queue (cfg : Config) (state : State size)
    (ready : available state = true) (empty : state.context.releases = []) :
    ∃ after, clear cfg state = some after ∧ after.runtime = state.runtime ∧
      after.context.cells = [] ∧ after.context.releases = state.context.cells.reverse.filterMap id ∧
      ∀ cell, OwnershipCounters.occurrences cell after.context.roots =
        OwnershipCounters.occurrences cell state.context.roots := by
  refine ⟨{ state with context := { state.context with cells := [], releases := state.context.cells.reverse.filterMap id } },by simp only [clear,ready,↓reduceIte],rfl,rfl,rfl,?_⟩
  intro cell
  have reversed := occurrences_ignore_permutation cell
    (state.context.cells.reverse.filterMap id) (state.context.cells.filterMap id)
    (List.reverse_perm _ |>.filterMap id)
  simp only [Context.roots,empty,List.filterMap_nil,List.nil_append,List.append_nil,
    CounterRelease.occurrences_append,reversed]
  omega

theorem removeLast_returns_the_actual_front_and_last (cells : List α) (front : List α) (last : α)
    (removed : removeLast cells = some (front,last)) : cells = front ++ [last] := by
  induction cells generalizing front with
  | nil => cases removed
  | cons head rest ih =>
      cases rest with
      | nil => cases removed; rfl
      | cons next rest =>
          simp only [removeLast,Option.map_eq_some_iff] at removed
          rcases removed with ⟨⟨prior,tail⟩,removed,same⟩
          cases same
          simpa only [List.cons_append] using congrArg (List.cons head) (ih _ removed)

theorem pop_moves_the_actual_last_holder_to_its_queue (cfg : Config) (state : State size)
    (front : List (Option Nat)) (last : Option Nat)
    (ready : available state = true) (empty : state.context.releases = [])
    (removed : removeLast state.context.cells = some (front,last)) :
    ∃ after, pop cfg state = some after ∧ after.runtime = state.runtime ∧
      after.context.cells = front ∧ after.context.releases = last.toList ∧
      ∀ cell, OwnershipCounters.occurrences cell after.context.roots =
        OwnershipCounters.occurrences cell state.context.roots := by
  refine ⟨{ state with context := { state.context with cells := front, releases := last.toList } },by simp only [pop,ready,↓reduceIte,removed],rfl,rfl,rfl,?_⟩
  have sequence := removeLast_returns_the_actual_front_and_last _ _ _ removed
  intro cell
  cases last <;> simp only [Context.roots,sequence,empty,List.filterMap_append,
    List.filterMap_cons,List.filterMap_nil,id,Option.toList_none,Option.toList_some,
    List.append_nil,CounterRelease.occurrences_append,OwnershipCounters.occurrences] <;> omega

theorem actual_prefix_splice_preserves_relative_ownership {retained : List Nat} (cfg : Config) (count : Nat)
    (before after : State size) (ownership : FramedOwnership cfg.child (retained ++ before.context.roots) before.runtime)
    (ready : available before = true) (empty : before.context.releases = [])
    (completed : splicePrefix cfg count before = some after) :
    FramedOwnership cfg.child (retained ++ after.context.roots) after.runtime := by
  obtain ⟨published,actual,sameRuntime,_shape,_queue,transferred⟩ :=
    prefix_splice_moves_every_removed_holder_to_its_forward_queue cfg count before ready empty
  have same : published = after := Option.some.inj (actual.symm.trans completed)
  subst published
  rw [sameRuntime]
  exact unchanged_heap_and_root_multiplicity_preserve_relative_ownership cfg _ _ _ ownership transferred

theorem actual_clear_preserves_relative_ownership {retained : List Nat} (cfg : Config) (before after : State size)
    (ownership : FramedOwnership cfg.child (retained ++ before.context.roots) before.runtime)
    (ready : available before = true) (empty : before.context.releases = [])
    (completed : clear cfg before = some after) :
    FramedOwnership cfg.child (retained ++ after.context.roots) after.runtime := by
  obtain ⟨published,actual,sameRuntime,_shape,_queue,transferred⟩ :=
    clear_moves_every_holder_to_its_reverse_queue cfg before ready empty
  have same : published = after := Option.some.inj (actual.symm.trans completed)
  subst published
  rw [sameRuntime]
  exact unchanged_heap_and_root_multiplicity_preserve_relative_ownership cfg _ _ _ ownership transferred

theorem actual_pop_preserves_relative_ownership {retained : List Nat} (cfg : Config) (before after : State size)
    (ownership : FramedOwnership cfg.child (retained ++ before.context.roots) before.runtime)
    (ready : available before = true) (empty : before.context.releases = [])
    (completed : pop cfg before = some after) :
    FramedOwnership cfg.child (retained ++ after.context.roots) after.runtime := by
  cases removed : removeLast before.context.cells with
  | none =>
      simp only [pop,ready,↓reduceIte,removed] at completed
      cases completed
      exact ownership
  | some pair =>
      obtain ⟨front,last⟩ := pair
      obtain ⟨published,actual,sameRuntime,_shape,_queue,transferred⟩ :=
        pop_moves_the_actual_last_holder_to_its_queue cfg before front last ready empty removed
      have same : published = after := Option.some.inj (actual.symm.trans completed)
      subst published
      rw [sameRuntime]
      exact unchanged_heap_and_root_multiplicity_preserve_relative_ownership cfg _ _ _ ownership transferred

/-- Sparse restoration transfers the saved scalar into the current numeric
position and removes exactly the scalar currently there. Newly exposed holes
contribute no holders, and the two identities may coincide. -/
theorem sparse_restoration_counts_the_actual_displaced_scalar
    (cells : List (Option Nat)) (index previous query : Nat) :
    OwnershipCounters.occurrences query
      ((ArrayLocal.replace
        (cells ++ List.replicate (index + 1 - cells.length) none) index (some previous)).filterMap id) +
      OwnershipCounters.occurrences query ((ArrayLocal.getAt cells index).getD none).toList =
    OwnershipCounters.occurrences query (cells.filterMap id) +
      OwnershipCounters.occurrences query [previous] := by
  induction index generalizing cells with
  | zero =>
      cases cells with
      | nil => simp [ArrayLocal.replace,ArrayLocal.getAt,OwnershipCounters.occurrences]
      | cons head tail =>
          cases head <;> simp [ArrayLocal.replace,ArrayLocal.getAt,OwnershipCounters.occurrences,
            id,Nat.add_comm,Nat.add_left_comm]
  | succ index ih =>
      cases cells with
      | nil =>
          simpa [ArrayLocal.replace,ArrayLocal.getAt,List.replicate_succ,id] using ih []
      | cons head tail =>
          have normalized : index + 1 + 1 - (tail.length + 1) = index + 1 - tail.length := by omega
          cases head <;>
            simp only [List.length_cons,normalized,List.cons_append,ArrayLocal.replace,
              ArrayLocal.getAt,List.filterMap_cons,id,
              OwnershipCounters.occurrences,Nat.add_assoc]
          all_goals
            have counted := ih tail
            simp only [OwnershipCounters.occurrences,Nat.add_zero] at counted
            omega

theorem restoration_moves_the_saved_holder_and_queues_the_current_displaced_cell
    (cfg : Config) (state : State size) (selector : ArrayLocal.Selector)
    (previous index : Nat) (rest : List MixedLifetime.Frame)
    (ready : available state = true) (empty : state.context.releases = [])
    (frames : state.context.pending = .array state.context.object selector previous :: rest)
    (resolved : restorationIndex selector state.context.cells.length = some index) :
    ∃ after, leave cfg state = some after ∧ after.runtime = state.runtime ∧
      after.context.pending = rest ∧
      after.context.releases = ((ArrayLocal.getAt state.context.cells index).getD none).toList ∧
      after.context.cells = ArrayLocal.replace
        (state.context.cells ++ List.replicate (index + 1 - state.context.cells.length) none)
        index (some previous) ∧
      ∀ cell, OwnershipCounters.occurrences cell after.context.roots =
        OwnershipCounters.occurrences cell state.context.roots := by
  let after : State size := { state with context := { state.context with
    cells := ArrayLocal.replace
      (state.context.cells ++ List.replicate (index + 1 - state.context.cells.length) none)
      index (some previous)
    pending := rest
    releases := ((ArrayLocal.getAt state.context.cells index).getD none).toList } }
  refine ⟨after,?_,rfl,rfl,rfl,rfl,?_⟩
  · simp only [leave,ready,↓reduceIte,frames,resolved,Bind.bind,Option.bind_some]
    rfl
  · intro cell
    have transferred := sparse_restoration_counts_the_actual_displaced_scalar state.context.cells index previous cell
    simp only [OwnershipCounters.occurrences,Nat.add_zero] at transferred
    simp only [after,Context.roots,frames,empty,List.map_cons,MixedLifetime.Frame.cell,
      List.append_nil,CounterRelease.occurrences_append,OwnershipCounters.occurrences]
    omega

theorem actual_resolved_restoration_preserves_relative_ownership {retained : List Nat} (cfg : Config)
    (before after : State size) (selector : ArrayLocal.Selector) (previous index : Nat)
    (rest : List MixedLifetime.Frame)
    (ownership : FramedOwnership cfg.child (retained ++ before.context.roots) before.runtime)
    (ready : available before = true) (empty : before.context.releases = [])
    (frames : before.context.pending = .array before.context.object selector previous :: rest)
    (resolved : restorationIndex selector before.context.cells.length = some index)
    (completed : leave cfg before = some after) :
    FramedOwnership cfg.child (retained ++ after.context.roots) after.runtime := by
  obtain ⟨published,actual,sameRuntime,_stack,_queue,_shape,transferred⟩ :=
    restoration_moves_the_saved_holder_and_queues_the_current_displaced_cell
      cfg before selector previous index rest ready empty frames resolved
  have same : published = after := Option.some.inj (actual.symm.trans completed)
  subst published
  rw [sameRuntime]
  exact unchanged_heap_and_root_multiplicity_preserve_relative_ownership cfg _ _ _ ownership transferred

theorem next_scalar_id_is_absent_from_all_retained_structural_and_runtime_roots
    (cfg : Config) (state : State size)
    (ownership : FramedOwnership cfg.child state.context.roots state.runtime) :
    state.runtime.memory.cells.length ∉ state.context.roots ++ MixedLifetimeFinalization.roots state.runtime := by
  have absent : CellOwners.lookup state.runtime.memory.cells state.runtime.memory.cells.length = none := by
    simp only [CellOwners.lookup,List.getElem?_eq_none (Nat.le_refl _),Option.join_none]
  have notPositive : ¬ 0 < OwnershipCounters.get cfg.child.keys state.runtime.memory.holders state.runtime.memory.cells.length :=
    of_decide_eq_false ((ownership.occupied state.runtime.memory.cells.length).symm.trans (by rw [absent]; rfl))
  have zero : OwnershipCounters.occurrences state.runtime.memory.cells.length
      (state.context.roots ++ MixedLifetimeFinalization.roots state.runtime) = 0 := by
    have counted := ownership.counted state.runtime.memory.cells.length
    omega
  exact (OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero

theorem actual_text_push_preserves_relative_ownership {retained : List Nat} (cfg : Config) (before after : State size)
    (text : String) (ownership : FramedOwnership cfg.child (retained ++ before.context.roots) before.runtime)
    (completed : push cfg text before = some after) :
    FramedOwnership cfg.child (retained ++ after.context.roots) after.runtime := by
  unfold push at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨memory,freshened,same⟩ := completed
    cases same
    rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication
      cfg.child before.runtime.memory memory (.text text) freshened]
    refine MixedLifetimeCallbackPreservation.framed_text_cell_publication_preserves_exact_ownership
      cfg.child _ _ before.runtime _ text ownership ?_ ?_ ?_
    all_goals try rfl
    intro query
    simp only [Context.roots,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,id,
      CounterRelease.occurrences_append,OwnershipCounters.occurrences,MixedLifetimeFinalization.roots,
      MixedLifetimeFinalization.continuationRoots,MixedLifetime.roots]
    omega
  · cases completed

theorem actual_text_local_entry_preserves_relative_ownership {retained : List Nat} (cfg : Config) (before after : State size)
    (selector : ArrayLocal.Selector) (text : String)
    (ownership : FramedOwnership cfg.child (retained ++ before.context.roots) before.runtime)
    (completed : enter cfg selector text before = some after) :
    FramedOwnership cfg.child (retained ++ after.context.roots) after.runtime := by
  unfold enter at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨index,resolved,selected,loaded,completed⟩ := completed
    cases selected with
    | none => cases completed
    | some previous =>
        simp only [Option.bind_eq_some_iff] at completed
        obtain ⟨value,_occupied,memory,freshened,same⟩ := completed
        cases same
        rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication
          cfg.child before.runtime.memory memory (.text text) freshened]
        refine MixedLifetimeCallbackPreservation.framed_text_cell_publication_preserves_exact_ownership
          cfg.child _ _ before.runtime _ text ownership ?_ ?_ ?_
        all_goals try rfl
        intro query
        have bound := ArrayLocal.resolved_index_is_in_range selector before.context.cells.length index resolved
        have padding : index + 1 - before.context.cells.length = 0 := by omega
        have replaced := sparse_restoration_counts_the_actual_displaced_scalar
          before.context.cells index before.runtime.memory.cells.length query
        simp only [padding,List.replicate_zero,List.append_nil,loaded,Option.getD_some,
          OwnershipCounters.occurrences,Option.toList_some,Nat.add_zero] at replaced
        simp only [Context.roots,List.map_cons,MixedLifetime.Frame.cell,
          CounterRelease.occurrences_append,OwnershipCounters.occurrences,MixedLifetimeFinalization.roots,
          MixedLifetimeFinalization.continuationRoots,MixedLifetime.roots]
        omega
  · cases completed

theorem starting_a_child_carries_the_published_outer_context (cfg : Config) (context : Context)
    (runtime : MixedLifetimeFinalization.Runtime 1) (after : Execution)
    (completed : enterRuntime cfg context runtime = some after) : contextOf after = context := by
  unfold enterRuntime at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    rcases completed with ⟨cursor,started,same⟩
    cases same; rfl
  · cases completed; rfl

theorem dequeue_transfers_exactly_one_actual_head_holder (context : Context)
    (head : Nat) (tail : List Nat) (queued : context.releases = head :: tail) (cell : Nat) :
    OwnershipCounters.occurrences cell context.roots =
      OwnershipCounters.occurrences cell ({ context with releases := tail } : Context).roots +
        (if cell = head then 1 else 0) := by
  simp only [Context.roots,queued,CounterRelease.occurrences_append,OwnershipCounters.occurrences]
  omega

/-- The actual last-referent branch of dequeue, over the same shared arena.
The remaining structural roots are retained across real callback publication. -/
theorem dispatch_without_callback_keeps_referent_liveness (cfg : MixedLifetime.Config)
    (before after : MixedLifetimeFinalization.Runtime size) (value : WeakSlots.Value)
    (inactive : before.active.isSome = false) (returned : after.active.isSome = false)
    (completed : MixedLifetimeFinalization.dispatch cfg value before = some after) :
    ∃ counter, after = { before with memory := { before.memory with objects := counter } } ∧
      OwnershipCounters.get TargetLifetime.encoding counter () + WeakSlots.owns cfg.target value =
        OwnershipCounters.get TargetLifetime.encoding before.memory.objects () ∧
      (0 < OwnershipCounters.get TargetLifetime.encoding counter () ↔
        0 < OwnershipCounters.get TargetLifetime.encoding before.memory.objects ()) := by
  cases value with
  | undef | text _ | weak _ =>
      cases completed
      exact ⟨before.memory.objects,rfl,rfl,Iff.rfl⟩
  | strong target =>
      simp only [MixedLifetimeFinalization.dispatch] at completed
      split at completed
      · rename_i correct
        simp only [Bind.bind,Option.bind_eq_some_iff] at completed
        obtain ⟨⟨counter,last⟩,released,completed⟩ := completed
        have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
          TargetLifetime.encoding before.memory.objects counter () last released
        cases last with
        | false =>
            simp only [Bool.false_eq_true,↓reduceIte] at completed
            cases completed
            refine ⟨counter,rfl,?_,?_⟩
            · simpa only [WeakSlots.owns,correct,↓reduceIte] using delta.2.1 ()
            · have changed := delta.2.1 ()
              simp only [↓reduceIte] at changed
              have notLast : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () ≠ 1 := by
                intro one
                have impossible := delta.2.2.mpr one
                cases impossible
              constructor <;> intro positive <;> omega
        | true =>
            simp only [↓reduceIte,inactive,Bool.false_eq_true] at completed
            have publication := MixedLifetimeFinalizationOwnership.actual_episode_has_the_concrete_ownership_publication
              cfg _ after completed
            rw [publication] at returned
            cases returned
      · cases completed

theorem actual_dequeue_entering_a_child_preserves_relative_ownership {retained : List Nat} (cfg : Config)
    (before : State size) (after : MixedLifetimeFinalization.Runtime size) (head : Nat) (tail : List Nat)
    (ownership : FramedOwnership cfg.child (retained ++ before.context.roots) before.runtime)
    (queued : before.context.releases = head :: tail)
    (inactive : before.runtime.active.isSome = false)
    (invocation : before.runtime.invocation = none) (arguments : before.runtime.arguments = [])
    (frames : before.runtime.argumentFrames = []) (entered : after.active.isSome = true)
    (completed : MixedLifetimeFinalization.dropCell cfg.child head before.runtime = some after) :
    FramedOwnership cfg.child (retained ++ ({ before.context with releases := tail } : Context).roots) after := by
  unfold MixedLifetimeFinalization.dropCell at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨⟨memory,old⟩,detached,dispatched⟩ := completed
  let staged : MixedLifetimeFinalization.Runtime size := { before.runtime with memory }
  have safe := MixedLifetimePreservation.actual_detachment_keeps_occupancy_and_exact_delta
    cfg.child before.runtime.memory memory head old ownership.occupied detached
  have control := MixedLifetimeLaws.scalar_detachment_keeps_control
    cfg.child head before.runtime.memory memory old detached
  have sameRoots := MixedLifetimeCallbackPreservation.task_and_canonical_inventory_determine_extended_roots
    before.runtime memory control.1 control.2.2.2.1
  have counted : ∀ cell, OwnershipCounters.get cfg.child.keys memory.holders cell =
      OwnershipCounters.occurrences cell
        ((retained ++ ({ before.context with releases := tail } : Context).roots) ++ MixedLifetimeFinalization.roots staged) := by
    intro cell
    have prior := ownership.counted cell
    have delta := safe.2.1 cell
    have transfer := dequeue_transfers_exactly_one_actual_head_holder before.context head tail queued cell
    simp only [CounterRelease.occurrences_append] at prior ⊢
    rw [sameRoots]
    omega
  have ownerGap : MixedLifetime.owners cfg.child before.runtime.memory =
      MixedLifetime.owners cfg.child memory + CellArenaLaws.detachedOwner cfg.child.target old := by
    have delta := safe.2.2 cfg.child.target
    unfold MixedLifetime.owners
    rw [control.1]
    omega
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
          obtain ⟨correct,one,counter,released,began⟩ :=
            MixedLifetimeFinalizationLaws.callback_entry_requires_an_actual_last_owner_decrement
              cfg.child staged after target inactive entered dispatched
          let consumed : MixedLifetimeFinalization.Runtime size :=
            { staged with memory := { memory with objects := counter } }
          have counterDelta := OwnershipCounters.successful_release_decrements_exactly_one_count
            TargetLifetime.encoding memory.objects counter () true released
          have zero : OwnershipCounters.get TargetLifetime.encoding counter () = 0 := by
            change OwnershipCounters.get TargetLifetime.encoding memory.objects () = 1 at one
            have delta := counterDelta.2.1 ()
            simp only [↓reduceIte] at delta
            omega
          have noneLeft : MixedLifetime.owners cfg.child consumed.memory = 0 := by
            have objects := ownership.objects
            have sameCounter := control.2.1
            simp only [CellArenaLaws.detachedOwner,WeakSlots.owns,correct,↓reduceIte] at ownerGap
            change MixedLifetime.owners cfg.child memory = 0
            change OwnershipCounters.get TargetLifetime.encoding memory.objects () = 1 at one
            rw [sameCounter] at one
            omega
          have alive : consumed.memory.registry cfg.child.target = true := by
            change memory.registry cfg.child.target = true
            rw [control.2.2.1,ownership.live]
            apply decide_eq_true
            apply Or.inl
            have objects := ownership.objects
            change OwnershipCounters.get TargetLifetime.encoding memory.objects () = 1 at one
            rw [control.2.1] at one
            omega
          apply MixedLifetimeFinalizationOwnership.framed_final_owner_callback_entry_restores_exact_ownership
            cfg.child (retained ++ ({ before.context with releases := tail } : Context).roots) consumed after
            safe.1 counted noneLeft zero alive _ invocation arguments frames began
          change memory.canonical.isSome = true
          exact control.2.2.2.1 ▸ ownership.canonical.trans (control.2.2.1 ▸ alive)

theorem actual_dequeue_without_child_preserves_relative_ownership {retained : List Nat} (cfg : Config)
    (before : State size) (after : MixedLifetimeFinalization.Runtime size) (head : Nat) (tail : List Nat)
    (ownership : FramedOwnership cfg.child (retained ++ before.context.roots) before.runtime)
    (queued : before.context.releases = head :: tail)
    (inactive : before.runtime.active.isSome = false) (returned : after.active.isSome = false)
    (completed : MixedLifetimeFinalization.dropCell cfg.child head before.runtime = some after) :
    FramedOwnership cfg.child (retained ++ ({ before.context with releases := tail } : Context).roots) after := by
  unfold MixedLifetimeFinalization.dropCell at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨⟨memory,old⟩,detached,dispatched⟩ := completed
  let staged : MixedLifetimeFinalization.Runtime size := { before.runtime with memory }
  have safe := MixedLifetimePreservation.actual_detachment_keeps_occupancy_and_exact_delta
    cfg.child before.runtime.memory memory head old ownership.occupied detached
  have control := MixedLifetimeLaws.scalar_detachment_keeps_control
    cfg.child head before.runtime.memory memory old detached
  have publication : ∃ counter, after = { staged with memory := { memory with objects := counter } } ∧
      OwnershipCounters.get TargetLifetime.encoding counter () + CellArenaLaws.detachedOwner cfg.child.target old =
        OwnershipCounters.get TargetLifetime.encoding memory.objects () ∧
      (0 < OwnershipCounters.get TargetLifetime.encoding counter () ↔
        0 < OwnershipCounters.get TargetLifetime.encoding memory.objects ()) := by
    cases old with
    | none =>
        cases dispatched
        exact ⟨memory.objects,rfl,rfl,Iff.rfl⟩
    | some value =>
        exact dispatch_without_callback_keeps_referent_liveness cfg.child staged after value inactive returned dispatched
  obtain ⟨counter,same,counterDelta,positive⟩ := publication
  subst after
  have sameRoots := MixedLifetimeCallbackPreservation.task_and_canonical_inventory_determine_extended_roots
    before.runtime memory control.1 control.2.2.2.1
  have ownerGap : MixedLifetime.owners cfg.child before.runtime.memory =
      MixedLifetime.owners cfg.child memory + CellArenaLaws.detachedOwner cfg.child.target old := by
    have delta := safe.2.2 cfg.child.target
    unfold MixedLifetime.owners
    rw [control.1]
    omega
  have exactObjects : OwnershipCounters.get TargetLifetime.encoding counter () = MixedLifetime.owners cfg.child memory := by
    rw [control.2.1,ownership.objects] at counterDelta
    omega
  have sameLiveness : (0 < MixedLifetime.owners cfg.child memory) ↔
      0 < MixedLifetime.owners cfg.child before.runtime.memory := by
    rw [← exactObjects,← ownership.objects]
    rw [control.2.1] at positive
    exact positive
  refine ⟨?_,safe.1,exactObjects,?_,?_⟩
  · intro cell
    change OwnershipCounters.get cfg.child.keys memory.holders cell =
      OwnershipCounters.occurrences cell
        ((retained ++ ({ before.context with releases := tail } : Context).roots) ++ MixedLifetimeFinalization.roots staged)
    have prior := ownership.counted cell
    have delta := safe.2.1 cell
    have transfer := dequeue_transfers_exactly_one_actual_head_holder before.context head tail queued cell
    simp only [CounterRelease.occurrences_append] at prior ⊢
    rw [sameRoots]
    omega
  · change memory.registry cfg.child.target = decide (0 < MixedLifetime.owners cfg.child memory ∨ before.runtime.active.isSome = true)
    rw [control.2.2.1,ownership.live,inactive]
    simp only [Bool.false_eq_true,or_false]
    simp only [sameLiveness]
  · change memory.canonical.isSome = memory.registry cfg.child.target
    rw [control.2.2.2.1,control.2.2.1]
    exact ownership.canonical

def Accounted (cfg : Config) (execution : Execution size)
    (retained : List Nat := []) : Prop := match execution with
  | .ready state => FramedOwnership cfg.child (retained ++ state.context.roots) state.runtime
  | .callback context cursor => FramedOwnership cfg.child (retained ++ context.roots) cursor.runtime

theorem actual_dequeue_preserves_relative_ownership {retained : List Nat} (cfg : Config)
    (before : State size) (after : MixedLifetimeFinalization.Runtime size) (head : Nat) (tail : List Nat)
    (ownership : FramedOwnership cfg.child (retained ++ before.context.roots) before.runtime)
    (queued : before.context.releases = head :: tail)
    (inactive : before.runtime.active.isSome = false)
    (invocation : before.runtime.invocation = none) (arguments : before.runtime.arguments = [])
    (frames : before.runtime.argumentFrames = [])
    (completed : MixedLifetimeFinalization.dropCell cfg.child head before.runtime = some after) :
    FramedOwnership cfg.child (retained ++ ({ before.context with releases := tail } : Context).roots) after := by
  cases active : after.active.isSome with
  | false =>
      exact actual_dequeue_without_child_preserves_relative_ownership
        cfg before after head tail ownership queued inactive active completed
  | true =>
      exact actual_dequeue_entering_a_child_preserves_relative_ownership
        cfg before after head tail ownership queued inactive invocation arguments frames active completed

theorem registering_an_actual_child_preserves_relative_ownership {retained : List Nat} (cfg : Config) (context : Context)
    (runtime : MixedLifetimeFinalization.Runtime size) (code : List MixedLifetimeCallbackCursor.Instruction)
    (cursor : MixedLifetimeCallbackCursor.Cursor size)
    (ownership : FramedOwnership cfg.child (retained ++ context.roots) runtime)
    (completed : MixedLifetimeCallbackCursor.start runtime code = some cursor) :
    FramedOwnership cfg.child (retained ++ context.roots) cursor.runtime := by
  unfold MixedLifetimeCallbackCursor.start at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨ticket,_active,completed⟩ := completed
    split at completed
    · cases completed
      exact ⟨ownership.counted,ownership.occupied,ownership.objects,ownership.live,ownership.canonical⟩
    · cases completed
  · cases completed

theorem actual_dispatch_mode_selection_preserves_relative_ownership {retained : List Nat} (cfg : Config) (context : Context)
    (runtime : MixedLifetimeFinalization.Runtime size) (after : Execution size)
    (ownership : FramedOwnership cfg.child (retained ++ context.roots) runtime)
    (completed : enterRuntime cfg context runtime = some after) : Accounted cfg after retained := by
  unfold enterRuntime at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨cursor,started,same⟩ := completed
    cases same
    exact registering_an_actual_child_preserves_relative_ownership cfg context runtime cfg.callback cursor ownership started
  · cases completed
    exact ownership

theorem actual_ready_cleanup_step_preserves_shared_heap_ownership {retained : List Nat} (cfg : Config)
    (before : State size) (after : Execution size)
    (ownership : Accounted cfg (.ready before) retained)
    (inactive : before.runtime.active.isSome = false)
    (invocation : before.runtime.invocation = none) (arguments : before.runtime.arguments = [])
    (frames : before.runtime.argumentFrames = [])
    (completed : StructuralArrayLifetime.step cfg (.ready before) = some after) : Accounted cfg after retained := by
  cases queued : before.context.releases with
  | nil => simp only [StructuralArrayLifetime.step,queued] at completed; cases completed
  | cons head tail =>
      simp only [StructuralArrayLifetime.step,queued,Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨runtime,released,entered⟩ := completed
      have owned := actual_dequeue_preserves_relative_ownership cfg before runtime head tail ownership queued
        inactive invocation arguments frames released
      exact actual_dispatch_mode_selection_preserves_relative_ownership cfg _ runtime after owned entered

theorem actual_dequeue_keeps_the_exact_untouched_tail (cfg : Config) (before : State)
    (head : Nat) (tail : List Nat) (after : Execution)
    (queued : before.context.releases = head :: tail)
    (completed : StructuralArrayLifetime.step cfg (.ready before) = some after) :
    contextOf after = { before.context with releases := tail } := by
  simp only [StructuralArrayLifetime.step,queued,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨runtime,_released,entered⟩ := completed
  exact starting_a_child_carries_the_published_outer_context cfg _ runtime after entered

theorem every_child_tick_or_return_keeps_the_entire_outer_context (cfg : Config)
    (context : Context) (cursor : MixedLifetimeCallbackCursor.Cursor 1) (after : Execution)
    (completed : StructuralArrayLifetime.step cfg (.callback context cursor) = some after) :
    contextOf after = context := by
  cases flag : cursor.done with
  | true =>
      simp only [StructuralArrayLifetime.step,flag,↓reduceIte] at completed
      cases completed
      rfl
  | false =>
      simp only [StructuralArrayLifetime.step,flag,Bool.false_eq_true,↓reduceIte,Option.map_eq_some_iff] at completed
      obtain ⟨next,_ticked,same⟩ := completed
      cases same
      rfl

theorem every_cleanup_step_keeps_the_published_shape_and_restoration_stack (cfg : Config)
    (before after : Execution) (completed : StructuralArrayLifetime.step cfg before = some after) :
    (contextOf after).cells = (contextOf before).cells ∧
      (contextOf after).pending = (contextOf before).pending ∧
      (contextOf after).object = (contextOf before).object ∧
      (contextOf after).aliases = (contextOf before).aliases := by
  cases before with
  | ready state =>
      cases pending : state.context.releases with
      | nil => simp only [StructuralArrayLifetime.step,pending] at completed; cases completed
      | cons cell rest =>
          simp only [StructuralArrayLifetime.step,pending,Bind.bind,Option.bind_eq_some_iff] at completed
          rcases completed with ⟨runtime,released,entered⟩
          have carried := starting_a_child_carries_the_published_outer_context cfg { state.context with releases := rest } runtime after entered
          rw [carried]
          exact ⟨rfl,rfl,rfl,rfl⟩
  | callback context cursor =>
      cases flag : cursor.done with
      | true =>
          simp only [StructuralArrayLifetime.step,flag,↓reduceIte] at completed
          cases completed; exact ⟨rfl,rfl,rfl,rfl⟩
      | false =>
          simp only [StructuralArrayLifetime.step,flag,Bool.false_eq_true,↓reduceIte,Option.map_eq_some_iff] at completed
          rcases completed with ⟨next,ticked,same⟩
          cases same; exact ⟨rfl,rfl,rfl,rfl⟩

theorem every_completed_cleanup_prefix_keeps_the_published_outer_state (cfg : Config)
    (fuel : Nat) (before after : Execution) (completed : drive cfg fuel before = some after) :
    (contextOf after).cells = (contextOf before).cells ∧
      (contextOf after).pending = (contextOf before).pending ∧
      (contextOf after).object = (contextOf before).object ∧
      (contextOf after).aliases = (contextOf before).aliases := by
  induction fuel generalizing before with
  | zero => cases completed; exact ⟨rfl,rfl,rfl,rfl⟩
  | succ fuel ih =>
      simp only [drive] at completed
      split at completed
      · cases completed; exact ⟨rfl,rfl,rfl,rfl⟩
      · simp only [Option.bind_eq_some_iff] at completed
        rcases completed with ⟨next,first,completed⟩
        have initial := every_cleanup_step_keeps_the_published_shape_and_restoration_stack cfg before next first
        have rest := ih next completed
        exact ⟨rest.1.trans initial.1,rest.2.1.trans initial.2.1,
          rest.2.2.1.trans initial.2.2.1,rest.2.2.2.trans initial.2.2.2⟩

end PerlLocal.StructuralArrayLifetimeLaws
