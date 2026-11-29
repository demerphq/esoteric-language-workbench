import PerlLocal.MixedLifetimePreservation

/-! Ownership boundaries for an actual pending target decrement. Public frame
alignment is restored by the calling scope operation after this atomic phase. -/
namespace PerlLocal.MixedLifetimeRelease
open MixedLifetime
open MixedLifetimePreservation

structure Boundary {size : Nat} (cfg : Config) (state : State size) : Prop where
  counted : ∀ cell, OwnershipCounters.get cfg.keys state.holders cell = holders state cell
  occupied : CellArenaLaws.Coherent cfg.keys state.cells state.holders
  objects : OwnershipCounters.get TargetLifetime.encoding state.objects () = owners cfg state
  live : state.registry cfg.target = decide (0 < owners cfg state)
  canonical : state.canonical.isSome = state.registry cfg.target

theorem plain_batch_keeps_target_ownership {size : Nat} (cfg : Config)
    (cells : List Nat) (state after : State size)
    (memory : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (completed : releasePlainMany cfg cells state = some after) : owners cfg after = owners cfg state := by
  have counts := plain_batch_preserves_occupancy_counts_and_owners cfg cells state after memory completed
  have control := MixedLifetimeLaws.plain_batch_keeps_control cfg cells state after completed
  unfold owners
  rw [counts.2.2 cfg.target, control.1]

theorem task_and_canonical_fields_determine_holder_inventory {size : Nat}
    (before after : State size) (tasks : after.tasks = before.tasks)
    (canonical : after.canonical = before.canonical) : ∀ cell, holders after cell = holders before cell := by
  intro cell
  unfold holders roots
  rw [tasks, canonical]

theorem removing_canonical_inventory_has_exact_delta {size : Nat} (state : State size)
    (cells : List Nat) (canonical : state.canonical = some cells) (query : Nat) :
    holders { state with canonical := none } query + OwnershipCounters.occurrences query cells = holders state query := by
  simp only [holders, roots, canonical, Option.getD_none, Option.getD_some,
    List.nil_append, CounterRelease.occurrences_append]
  omega

theorem pending_target_release_restores_ownership_boundary {size : Nat} (cfg : Config)
    (state after : State size)
    (memory : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (cellsCounted : ∀ cell, OwnershipCounters.get cfg.keys state.holders cell = holders state cell)
    (pending : OwnershipCounters.get TargetLifetime.encoding state.objects () = owners cfg state + 1)
    (live : state.registry cfg.target = true) (canonical : state.canonical.isSome = true)
    (completed : releaseValue cfg (.strong cfg.target) state = some after) :
    Boundary cfg after ∧ after.tasks = state.tasks ∧ after.selected = state.selected := by
  unfold releaseValue at completed
  simp only [↓reduceIte, Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨counter, last⟩, released, completed⟩
  have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
    TargetLifetime.encoding state.objects counter () last released
  have count := delta.2.1 ()
  simp only [↓reduceIte, pending] at count
  have targetCount : OwnershipCounters.get TargetLifetime.encoding counter () = owners cfg state := by omega
  cases last with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
      cases completed
      have notLast : owners cfg state ≠ 0 := by
        intro zero
        have lastFlag := delta.2.2.mpr (by rw [pending, zero])
        cases lastFlag
      have positive : 0 < owners cfg state := by omega
      refine ⟨⟨cellsCounted, memory, targetCount, ?_, ?_⟩, rfl, rfl⟩
      · change state.registry cfg.target = decide (0 < owners cfg state)
        exact live.trans (decide_eq_true positive).symm
      · exact canonical.trans live.symm
  | true =>
      simp only [↓reduceIte, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨cells, shape, completed⟩
      have lastCount := delta.2.2.mp rfl
      have noOwners : owners cfg state = 0 := by rw [pending] at lastCount; omega
      let staged : State size := { state with
        objects := counter, canonical := none
        registry := WeakSlots.retire state.registry cfg.target
        events := state.events ++ [.destroy cfg.target
          ((readArray state state.selected cfg.observedIndex).map WeakSlots.Observed.text |>.getD .undef)] }
      have native : releasePlainMany cfg cells staged = some after := completed
      have safe := plain_batch_preserves_occupancy_counts_and_owners cfg cells staged after memory native
      have control := MixedLifetimeLaws.plain_batch_keeps_control cfg cells staged after native
      have ownerSame : owners cfg after = owners cfg state := by
        have kept := plain_batch_keeps_target_ownership cfg cells staged after memory native
        exact kept
      have inventory : ∀ query, holders after query + OwnershipCounters.occurrences query cells = holders state query := by
        intro query
        have removed := removing_canonical_inventory_has_exact_delta state cells shape query
        have same := task_and_canonical_fields_determine_holder_inventory
          { state with canonical := none } after control.1 control.2.2.2.1 query
        rw [same]
        exact removed
      refine ⟨⟨?_, safe.1, ?_, ?_, ?_⟩, control.1, control.2.2.2.2.1⟩
      · intro query
        have nativeCount := safe.2.1 query
        have rootCount := inventory query
        have before := cellsCounted query
        change OwnershipCounters.get cfg.keys after.holders query + OwnershipCounters.occurrences query cells =
          OwnershipCounters.get cfg.keys state.holders query at nativeCount
        omega
      · rw [control.2.1]
        change OwnershipCounters.get TargetLifetime.encoding counter () = owners cfg after
        rw [targetCount, ownerSame]
      · rw [control.2.2.1, ownerSame, noOwners]
        change WeakSlots.retire state.registry cfg.target cfg.target = false
        simp only [WeakSlots.retire, ↓reduceIte]
      · rw [control.2.2.2.1, control.2.2.1]
        change false = WeakSlots.retire state.registry cfg.target cfg.target
        simp only [WeakSlots.retire, ↓reduceIte]

theorem plain_cell_release_is_total_when_held {size : Nat} (cfg : Config)
    (state : State size) (cell : Nat)
    (memory : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (positive : 0 < OwnershipCounters.get cfg.keys state.holders cell)
    (plain : noStrongPayload (CellOwners.lookup state.cells cell) = true) :
    ∃ after, releasePlainCell cfg cell state = some after := by
  rcases CellArenaLaws.positive_holder_release_is_total cfg.keys state.holders state.cells cell memory positive with
    ⟨result, executed⟩
  unfold CellArenaLaws.kernel at executed
  let after : State size := { state with cells := result.storage, holders := result.holders }
  have detached : detach cfg cell state = some (after, result.detached) := by
    unfold detach
    rw [executed]
    rfl
  have storage := HolderDetach.successful_detachment_storage_cases cfg.keys state.holders cell state.cells
    CellOwners.lookup (fun cells location => cells.set location none) result executed
  cases old : result.detached with
  | none => exact ⟨after, by simp only [releasePlainCell, detached, Bind.bind, Option.bind_some, old]⟩
  | some value =>
      cases value with
      | undef | text _ | weak _ =>
          exact ⟨after, by simp only [releasePlainCell, detached, Bind.bind, Option.bind_some, old]⟩
      | strong target =>
          cases storage with
          | inl nonfinal => rw [old] at nonfinal; cases nonfinal.1
          | inr final =>
              rcases final with ⟨actual, same, loaded, _⟩
              have equal := Option.some.inj (same.symm.trans old)
              subst actual
              rw [loaded] at plain
              cases plain

theorem positive_inventory_member_has_a_holder (keys : OwnershipCounters.Encoding Nat)
    (counter : OwnershipCounters.Table) (pending : List Nat) (base : Nat → Nat)
    (counts : ∀ query, OwnershipCounters.get keys counter query = base query + OwnershipCounters.occurrences query pending)
    (cell : Nat) (member : cell ∈ pending) : 0 < OwnershipCounters.get keys counter cell := by
  have nonzero : OwnershipCounters.occurrences cell pending ≠ 0 := by
    intro zero
    exact (OwnershipCounters.occurrences_zero_iff_absent cell pending).mp zero member
  rw [counts]
  omega

theorem plain_batch_is_total_for_its_actual_inventory {size : Nat} (cfg : Config)
    (pending : List Nat) (base : Nat → Nat) (state : State size)
    (memory : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (counts : ∀ query, OwnershipCounters.get cfg.keys state.holders query = base query + OwnershipCounters.occurrences query pending)
    (plain : ∀ cell, cell ∈ pending → noStrongPayload (CellOwners.lookup state.cells cell) = true) :
    ∃ after, releasePlainMany cfg pending state = some after := by
  induction pending generalizing state with
  | nil => exact ⟨state, rfl⟩
  | cons cell rest ih =>
      have positive := positive_inventory_member_has_a_holder cfg.keys state.holders (cell :: rest) base counts cell List.mem_cons_self
      rcases plain_cell_release_is_total_when_held cfg state cell memory positive (plain cell List.mem_cons_self) with
        ⟨next, released⟩
      have safe := plain_release_preserves_occupancy_and_referent_owners cfg state next cell memory released
      have nextCounts : ∀ query, OwnershipCounters.get cfg.keys next.holders query = base query + OwnershipCounters.occurrences query rest := by
        intro query
        have before := counts query
        have delta := safe.2.1 query
        simp only [OwnershipCounters.occurrences] at before
        omega
      have remainingPlain : ∀ query, query ∈ rest → noStrongPayload (CellOwners.lookup next.cells query) = true := by
        intro query member
        have positive := positive_inventory_member_has_a_holder cfg.keys next.holders rest base nextCounts query member
        unfold releasePlainCell at released
        simp only [Bind.bind, Option.bind_eq_some_iff] at released
        rcases released with ⟨⟨detachedState, old⟩, detached, completed⟩
        have sameState : next = detachedState := by
          split at completed <;> first | (cases completed; rfl) | cases completed
        subst next
        unfold detach at detached
        simp only [Option.map_eq_some_iff] at detached
        rcases detached with ⟨result, executed, same⟩
        cases same
        have payload := CellArenaLaws.surviving_cell_keeps_its_actual_payload cfg.keys state.holders state.cells cell query result safe.1 executed positive
        rw [payload]
        exact plain query (List.mem_cons_of_mem _ member)
      rcases ih next safe.1 nextCounts remainingPlain with ⟨after, completed⟩
      exact ⟨after, by simp only [releasePlainMany, released, Option.bind_some, completed]⟩


theorem pending_target_release_is_total {size : Nat} (cfg : Config) (state : State size)
    (cells : List Nat) (shape : state.canonical = some cells)
    (memory : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (counted : ∀ query, OwnershipCounters.get cfg.keys state.holders query = holders state query)
    (pending : OwnershipCounters.get TargetLifetime.encoding state.objects () = owners cfg state + 1)
    (plain : ∀ cell, cell ∈ cells → noStrongPayload (CellOwners.lookup state.cells cell) = true) :
    ∃ after, releaseValue cfg (.strong cfg.target) state = some after := by
  cases released : OwnershipCounters.release TargetLifetime.encoding state.objects () with
  | none =>
      have zero := (OwnershipCounters.release_fails_exactly_at_zero TargetLifetime.encoding state.objects ()).mp released
      rw [pending] at zero
      have impossible : False := by omega
      exact False.elim impossible
  | some pair =>
      rcases pair with ⟨counter, last⟩
      cases last with
      | false =>
          refine ⟨{ state with objects := counter }, ?_⟩
          simp only [releaseValue, ↓reduceIte, Bind.bind, released, Option.bind_some, Bool.false_eq_true]
      | true =>
          let staged : State size := { state with
            objects := counter, canonical := none
            registry := WeakSlots.retire state.registry cfg.target
            events := state.events ++ [.destroy cfg.target
              ((readArray state state.selected cfg.observedIndex).map WeakSlots.Observed.text |>.getD .undef)] }
          have counts : ∀ query, OwnershipCounters.get cfg.keys staged.holders query =
              holders { state with canonical := none } query + OwnershipCounters.occurrences query cells := by
            intro query
            exact (counted query).trans (removing_canonical_inventory_has_exact_delta state cells shape query).symm
          rcases plain_batch_is_total_for_its_actual_inventory cfg cells
            (fun query => holders { state with canonical := none } query) staged memory counts plain with ⟨after, completed⟩
          refine ⟨after, ?_⟩
          simp only [releaseValue, ↓reduceIte, Bind.bind, released, Option.bind_some, shape]
          exact completed

theorem remaining_global_owner_prevents_destruction {size : Nat} (cfg : Config)
    (state after : State size)
    (pending : OwnershipCounters.get TargetLifetime.encoding state.objects () = owners cfg state + 1)
    (remaining : 0 < owners cfg state)
    (completed : releaseValue cfg (.strong cfg.target) state = some after) :
    after.cells = state.cells ∧ after.holders = state.holders ∧ after.tasks = state.tasks ∧
    after.canonical = state.canonical ∧ after.registry = state.registry ∧ after.events = state.events := by
  unfold releaseValue at completed
  simp only [↓reduceIte, Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨counter, last⟩, released, completed⟩
  have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
    TargetLifetime.encoding state.objects counter () last released
  have notLast : last = false := by
    cases last with
    | false => rfl
    | true =>
        have one := delta.2.2.mp rfl
        rw [pending] at one
        omega
  simp only [notLast, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
  cases completed
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem plain_release_keeps_a_remaining_payload {size : Nat} (cfg : Config)
    (state after : State size) (cell query : Nat)
    (memory : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (completed : releasePlainCell cfg cell state = some after)
    (remaining : 0 < OwnershipCounters.get cfg.keys after.holders query) :
    CellOwners.lookup after.cells query = CellOwners.lookup state.cells query := by
  have safe := plain_release_preserves_occupancy_and_referent_owners cfg state after cell memory completed
  unfold releasePlainCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨next, old⟩, detached, completed⟩
  have same : after = next := by
    split at completed <;> first | (cases completed; rfl) | cases completed
  subst after
  unfold detach at detached
  simp only [Option.map_eq_some_iff] at detached
  rcases detached with ⟨result, executed, same⟩
  cases same
  exact CellArenaLaws.surviving_cell_keeps_its_actual_payload cfg.keys state.holders state.cells
    cell query result safe.1 executed remaining

theorem plain_batch_keeps_every_remaining_payload {size : Nat} (cfg : Config)
    (cells : List Nat) (state after : State size) (query : Nat)
    (memory : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (completed : releasePlainMany cfg cells state = some after)
    (remaining : 0 < OwnershipCounters.get cfg.keys after.holders query) :
    CellOwners.lookup after.cells query = CellOwners.lookup state.cells query := by
  induction cells generalizing state with
  | nil => cases completed; rfl
  | cons cell rest ih =>
      simp only [releasePlainMany, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, released, completed⟩
      have safe := plain_release_preserves_occupancy_and_referent_owners cfg state next cell memory released
      have tail := plain_batch_preserves_occupancy_counts_and_owners cfg rest next after safe.1 completed
      have nextPositive : 0 < OwnershipCounters.get cfg.keys next.holders query := by
        have delta := tail.2.1 query
        omega
      have first := plain_release_keeps_a_remaining_payload cfg state next cell query memory released nextPositive
      exact (ih next safe.1 completed).trans first

theorem retiring_selected_inventory_has_exact_root_delta {size : Nat} (state : State size)
    (cells : List Nat) (selected : (state.tasks state.selected).view = some cells) (query : Nat) :
    holders (setTask state { state.tasks state.selected with view := none }) query +
      OwnershipCounters.occurrences query cells = holders state query := by
  let next : MixedLifetime.Task := { state.tasks state.selected with view := none }
  have balance := task_update_holder_balance state next query
  have gap : OwnershipCounters.occurrences query (state.tasks state.selected).roots =
      OwnershipCounters.occurrences query next.roots + OwnershipCounters.occurrences query cells := by
    simp only [MixedLifetime.Task.roots, next, selected, Option.getD_some, Option.getD_none,
      CounterRelease.occurrences_append, OwnershipCounters.occurrences, List.nil_append]
    omega
  rw [gap] at balance
  change holders (setTask state next) query + OwnershipCounters.occurrences query cells = holders state query
  omega

theorem selected_inventory_retirement_restores_boundary {size : Nat} (cfg : Config)
    (state after : State size) (cells : List Nat) (valid : Boundary cfg state)
    (selected : (state.tasks state.selected).view = some cells)
    (completed : releasePlainMany cfg cells
      (setTask state { state.tasks state.selected with view := none }) = some after) :
    Boundary cfg after ∧ after.events = state.events ∧ after.selected = state.selected := by
  let staged := setTask state { state.tasks state.selected with view := none }
  have safe := plain_batch_preserves_occupancy_counts_and_owners cfg cells staged after valid.occupied completed
  have control := MixedLifetimeLaws.plain_batch_keeps_control cfg cells staged after completed
  have inventory : ∀ query, holders after query + OwnershipCounters.occurrences query cells = holders state query := by
    intro query
    have unchanged := task_and_canonical_fields_determine_holder_inventory staged after control.1 control.2.2.2.1 query
    rw [unchanged]
    exact retiring_selected_inventory_has_exact_root_delta state cells selected query
  have ownersSame : owners cfg after = owners cfg state := by
    have unchanged := plain_batch_keeps_target_ownership cfg cells staged after valid.occupied completed
    have balance := task_update_object_balance cfg state { state.tasks state.selected with view := none }
    change owners cfg staged + ((state.tasks state.selected).frameOwners + WeakSlots.count cfg.target (state.tasks state.selected).copies) =
      owners cfg state + ((state.tasks state.selected).frameOwners + WeakSlots.count cfg.target (state.tasks state.selected).copies) at balance
    have same : owners cfg staged = owners cfg state := by omega
    exact unchanged.trans same
  refine ⟨⟨?_, safe.1, ?_, ?_, ?_⟩, control.2.2.2.2.2, control.2.2.2.2.1⟩
  · intro query
    have delta := safe.2.1 query
    change OwnershipCounters.get cfg.keys after.holders query + OwnershipCounters.occurrences query cells =
      OwnershipCounters.get cfg.keys state.holders query at delta
    have roots := inventory query
    have before := valid.counted query
    omega
  · rw [control.2.1, ownersSame]
    exact valid.objects
  · rw [control.2.2.1, ownersSame]
    exact valid.live
  · rw [control.2.2.2.1, control.2.2.1]
    exact valid.canonical


theorem pending_cell_release_restores_boundary {size : Nat} (cfg : Config)
    (state after : State size) (cell : Nat)
    (memory : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (pendingCell : ∀ query, OwnershipCounters.get cfg.keys state.holders query =
      holders state query + if query = cell then 1 else 0)
    (objectsCounted : OwnershipCounters.get TargetLifetime.encoding state.objects () = owners cfg state)
    (live : state.registry cfg.target = decide (0 < owners cfg state))
    (canonical : state.canonical.isSome = state.registry cfg.target)
    (completed : releaseCell cfg cell state = some after) :
    Boundary cfg after ∧ after.tasks = state.tasks ∧ after.selected = state.selected := by
  unfold releaseCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨detachedState, old⟩, detached, completed⟩
  have safe := actual_detachment_keeps_occupancy_and_exact_delta cfg state detachedState cell old memory detached
  have control := MixedLifetimeLaws.scalar_detachment_keeps_control cfg cell state detachedState old detached
  have counted : ∀ query, OwnershipCounters.get cfg.keys detachedState.holders query = holders detachedState query := by
    intro query
    have before := pendingCell query
    have delta := safe.2.1 query
    have inventory := task_and_canonical_fields_determine_holder_inventory state detachedState control.1 control.2.2.2.1 query
    omega
  have ownerBalance : owners cfg state = owners cfg detachedState + CellArenaLaws.detachedOwner cfg.target old := by
    have cells := safe.2.2 cfg.target
    unfold owners
    rw [control.1]
    omega
  have unchangedBoundary : CellArenaLaws.detachedOwner cfg.target old = 0 → Boundary cfg detachedState := by
    intro noOwner
    have same : owners cfg detachedState = owners cfg state := by rw [noOwner, Nat.add_zero] at ownerBalance; exact ownerBalance.symm
    refine ⟨counted, safe.1, ?_, ?_, ?_⟩
    · rw [control.2.1, same]; exact objectsCounted
    · rw [control.2.2.1, same]; exact live
    · rw [control.2.2.2.1, control.2.2.1]; exact canonical
  cases old with
  | none =>
      cases completed
      exact ⟨unchangedBoundary rfl, control.1, control.2.2.2.2.1⟩
  | some value =>
      cases value with
      | undef | text _ | weak _ =>
          cases completed
          exact ⟨unchangedBoundary rfl, control.1, control.2.2.2.2.1⟩
      | strong target =>
          change releaseValue cfg (.strong target) detachedState = some after at completed
          have correctTarget : target = cfg.target := by
            have checked := completed
            simp only [releaseValue] at checked
            split at checked
            · assumption
            · cases checked
          rw [correctTarget] at completed ownerBalance
          simp only [CellArenaLaws.detachedOwner, WeakSlots.owns, ↓reduceIte] at ownerBalance
          have positive : 0 < owners cfg state := by omega
          have pending : OwnershipCounters.get TargetLifetime.encoding detachedState.objects () = owners cfg detachedState + 1 := by
            rw [control.2.1, objectsCounted]
            exact ownerBalance
          have alive : detachedState.registry cfg.target = true := by
            rw [control.2.2.1]
            exact live.trans (decide_eq_true positive)
          have source : detachedState.canonical.isSome = true := by
            rw [control.2.2.2.1]
            exact canonical.trans (live.trans (decide_eq_true positive))
          have restored := pending_target_release_restores_ownership_boundary cfg detachedState after safe.1
            counted pending alive source completed
          exact ⟨restored.1, restored.2.1.trans control.1, restored.2.2.trans control.2.2.2.2.1⟩


theorem native_detachment_is_a_subheap {size : Nat} (cfg : Config)
    (state after : State size) (cell : Nat) (old : Option WeakSlots.Value)
    (completed : detach cfg cell state = some (after, old)) : CellArenaLaws.Subheap state.cells after.cells := by
  unfold detach at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨result, executed, same⟩
  cases same
  exact CellArenaLaws.detachment_erases_without_replacing_payloads cfg.keys state.holders state.cells cell result executed

theorem plain_release_is_a_subheap {size : Nat} (cfg : Config)
    (state after : State size) (cell : Nat)
    (completed : releasePlainCell cfg cell state = some after) : CellArenaLaws.Subheap state.cells after.cells := by
  unfold releasePlainCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨next, old⟩, detached, completed⟩
  have same : after = next := by
    split at completed <;> first | (cases completed; rfl) | cases completed
  subst after
  exact native_detachment_is_a_subheap cfg state next cell old detached

theorem plain_batch_is_a_subheap {size : Nat} (cfg : Config)
    (cells : List Nat) (state after : State size)
    (completed : releasePlainMany cfg cells state = some after) : CellArenaLaws.Subheap state.cells after.cells := by
  induction cells generalizing state with
  | nil => cases completed; exact fun _ _ loaded => loaded
  | cons cell rest ih =>
      simp only [releasePlainMany, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, released, completed⟩
      have first := plain_release_is_a_subheap cfg state next cell released
      have later := ih next completed
      exact fun query value loaded => first query value (later query value loaded)

theorem value_release_is_a_subheap {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : releaseValue cfg value state = some after) : CellArenaLaws.Subheap state.cells after.cells := by
  cases value with
  | undef | text _ | weak _ => cases completed; exact fun _ _ loaded => loaded
  | strong target =>
      simp only [releaseValue] at completed
      split at completed
      · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
        rcases completed with ⟨⟨counter, last⟩, _, completed⟩
        cases last with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
            cases completed; exact fun _ _ loaded => loaded
        | true =>
            simp only [↓reduceIte, Option.bind_eq_some_iff] at completed
            rcases completed with ⟨cells, _, completed⟩
            let staged : State size := { state with
              objects := counter, canonical := none
              registry := WeakSlots.retire state.registry target
              events := state.events ++ [.destroy target
                ((readArray state state.selected cfg.observedIndex).map WeakSlots.Observed.text |>.getD .undef)] }
            exact plain_batch_is_a_subheap cfg cells staged after completed
      · cases completed

theorem cell_release_is_a_subheap {size : Nat} (cfg : Config)
    (state after : State size) (cell : Nat)
    (completed : releaseCell cfg cell state = some after) : CellArenaLaws.Subheap state.cells after.cells := by
  unfold releaseCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨next, old⟩, detached, completed⟩
  have first := native_detachment_is_a_subheap cfg state next cell old detached
  cases old with
  | none => cases completed; exact first
  | some value =>
      have later := value_release_is_a_subheap cfg next after value completed
      exact fun query value loaded => first query value (later query value loaded)


theorem value_release_only_retires_canonical_inventory {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (completed : releaseValue cfg value state = some after) :
    after.canonical = state.canonical ∨ after.canonical = none := by
  cases value with
  | undef | text _ | weak _ => cases completed; exact Or.inl rfl
  | strong target =>
      simp only [releaseValue] at completed
      split at completed
      · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
        rcases completed with ⟨⟨counter, last⟩, _, completed⟩
        cases last with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
            cases completed; exact Or.inl rfl
        | true =>
            simp only [↓reduceIte, Option.bind_eq_some_iff] at completed
            rcases completed with ⟨cells, _, completed⟩
            have control := MixedLifetimeLaws.plain_batch_keeps_control cfg cells _ after completed
            exact Or.inr control.2.2.2.1
      · cases completed

theorem cell_release_only_retires_canonical_inventory {size : Nat} (cfg : Config)
    (state after : State size) (cell : Nat)
    (completed : releaseCell cfg cell state = some after) :
    after.canonical = state.canonical ∨ after.canonical = none := by
  unfold releaseCell at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨next, old⟩, detached, completed⟩
  have control := MixedLifetimeLaws.scalar_detachment_keeps_control cfg cell state next old detached
  cases old with
  | none => cases completed; exact Or.inl control.2.2.2.1
  | some value =>
      rcases value_release_only_retires_canonical_inventory cfg next after value completed with same | retired
      · exact Or.inl (same.trans control.2.2.2.1)
      · exact Or.inr retired


theorem staged_value_release_restores_boundary {size : Nat} (cfg : Config)
    (state after : State size) (value : WeakSlots.Value)
    (memory : CellArenaLaws.Coherent cfg.keys state.cells state.holders)
    (counted : ∀ query, OwnershipCounters.get cfg.keys state.holders query = holders state query)
    (pending : OwnershipCounters.get TargetLifetime.encoding state.objects () =
      owners cfg state + WeakSlots.owns cfg.target value)
    (live : state.registry cfg.target = decide (0 < owners cfg state + WeakSlots.owns cfg.target value))
    (canonical : state.canonical.isSome = state.registry cfg.target)
    (completed : releaseValue cfg value state = some after) :
    Boundary cfg after ∧ after.tasks = state.tasks ∧ after.selected = state.selected := by
  cases value with
  | undef | text _ | weak _ =>
      cases completed
      simp only [WeakSlots.owns, Nat.add_zero] at pending live
      exact ⟨⟨counted, memory, pending, live, canonical⟩, rfl, rfl⟩
  | strong target =>
      have correctTarget : target = cfg.target := by
        have checked := completed
        simp only [releaseValue] at checked
        split at checked
        · assumption
        · cases checked
      subst target
      simp only [WeakSlots.owns, ↓reduceIte] at pending live
      have alive : state.registry cfg.target = true := live.trans (decide_eq_true (by omega))
      exact pending_target_release_restores_ownership_boundary cfg state after memory counted pending alive
        (canonical.trans alive) completed


end PerlLocal.MixedLifetimeRelease
