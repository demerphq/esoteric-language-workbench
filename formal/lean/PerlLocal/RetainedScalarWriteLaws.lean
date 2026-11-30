import PerlLocal.RetainedScalarWrite

namespace PerlLocal.RetainedScalarWriteLaws
open RetainedScalarWrite MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackCursor MixedLifetimeCallbackContext

theorem replacing_an_occupied_scalar_with_undef_preserves_the_supported_domain
    (cfg : MixedLifetime.Config) (runtime : Runtime size) (cell : Nat) (old : WeakSlots.Value)
    (valid : MixedLifetimeCallbackDomain.Domain cfg runtime)
    (loaded : CellOwners.lookup runtime.memory.cells cell = some old) :
    MixedLifetimeCallbackDomain.Domain cfg { runtime with memory := { runtime.memory with cells := runtime.memory.cells.set cell (some .undef) } } := by
  refine ⟨CellArenaLaws.occupied_replacement_preserves_scalar_admission runtime.memory.cells cell old .undef _ loaded rfl valid.admitted rfl,
    ?_,valid.separated,?_⟩
  · apply List.all_eq_true.mpr
    intro child member
    change MixedLifetime.noStrongPayload (CellOwners.lookup (runtime.memory.cells.set cell (some .undef)) child) = true
    by_cases same : child = cell
    · subst child
      rw [CellOwners.lookup_set_here _ _ _ (CellOwners.occupied_location_is_within_table _ cell old loaded)]
      rfl
    · rw [CellOwners.lookup_set_elsewhere _ cell child (some .undef) (Ne.symm same)]
      exact List.all_eq_true.mp valid.children child member
  · change runtime.readonly.all (fun child => decide (child < (runtime.memory.cells.set cell (some .undef)).length)) = true
    rw [List.length_set]
    exact valid.readonlyBounded

theorem dispatch_after_actual_undef_installation_balances_the_outgoing_payload
    (cfg : MixedLifetime.Config) (retained : List Nat) (before after : Runtime size)
    (cell : Nat) (old : WeakSlots.Value) (owned : FramedOwnership cfg retained before)
    (inactive : before.active.isSome = false) (invocation : before.invocation = none)
    (arguments : before.arguments = []) (frames : before.argumentFrames = [])
    (loaded : CellOwners.lookup before.memory.cells cell = some old)
    (completed : dispatch cfg old { before with memory := { before.memory with cells := before.memory.cells.set cell (some .undef) } } = some after) :
    FramedOwnership cfg retained after := by
  let memory : MixedLifetime.State size := { before.memory with cells := before.memory.cells.set cell (some .undef) }
  let staged : Runtime size := { before with memory }
  have balance := CellOwners.replacing_cell_changes_only_its_value_ownership before.memory.cells cell old (some .undef) cfg.target loaded
  change CellOwners.cellCount cfg.target before.memory.cells + 0 =
    CellOwners.cellCount cfg.target memory.cells + WeakSlots.owns cfg.target old at balance
  have gap : MixedLifetime.owners cfg before.memory = MixedLifetime.owners cfg memory + WeakSlots.owns cfg.target old := by
    unfold MixedLifetime.owners
    change CellOwners.cellCount cfg.target before.memory.cells +
      ViewLifetime.total (fun who => (before.memory.tasks who).frameOwners + WeakSlots.count cfg.target (before.memory.tasks who).copies) =
      CellOwners.cellCount cfg.target memory.cells +
        ViewLifetime.total (fun who => (before.memory.tasks who).frameOwners + WeakSlots.count cfg.target (before.memory.tasks who).copies) +
          WeakSlots.owns cfg.target old
    omega
  have roots := MixedLifetimeCallbackPreservation.task_and_canonical_inventory_determine_extended_roots before memory rfl rfl
  apply FramedValueDispatch.actual_inactive_value_dispatch_balances_a_removed_owner cfg retained staged after old ?_ ?_ ?_ ?_
    owned.canonical inactive invocation arguments frames completed
  · intro query
    change OwnershipCounters.get cfg.keys before.memory.holders query = _
    rw [roots]
    exact owned.counted query
  · exact CellArenaLaws.occupied_replacement_keeps_scalar_occupancy cfg.keys before.memory.cells before.memory.holders cell old .undef owned.occupied loaded
  · change OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = _
    rw [owned.objects,gap]
  · change before.memory.registry cfg.target = decide
      (0 < OwnershipCounters.get TargetLifetime.encoding before.memory.objects () ∨ before.active.isSome = true)
    rw [owned.objects]
    exact owned.live

theorem successful_actual_observer_write_establishes_the_native_boundary
    (cfg : StructuralArrayLifetime.Config) (before : NegativeLocalRetention.State) (after : RetainedScalarWrite.Execution)
    (valid : NegativeLocalRetention.Valid cfg before) (completed : publish cfg before = some after) :
    RetainedScalarWrite.Valid cfg after ∧ (shellOf after).retained = before.retained ∧
      (shellOf after).scalarObserver = before.scalarObserver := by
  unfold publish at completed
  split at completed
  · rename_i available
    have guards := (Bool.and_eq_true _ _).mp available
    have outer : before.outer = none := Option.isNone_iff_eq_none.mp guards.1
    have inactive : before.runtime.active.isSome = false := by rw [valid.inactive]; rfl
    have empty := valid.alignment
    simp only [Aligned,valid.inactive] at empty
    have owned : FramedOwnership cfg.child before.retained before.runtime := by
      simpa only [NegativeLocalRetention.roots,outer,Option.toList_none,List.flatMap_nil,List.append_nil] using valid.ownership
    simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨cell,observed,old,loaded,completed⟩ := completed
    split at completed
    · simp only [Option.bind_eq_some_iff] at completed
      obtain ⟨runtime,dispatched,entered⟩ := completed
      let staged : Runtime 1 := { before.runtime with memory := { before.runtime.memory with
        cells := before.runtime.memory.cells.set cell (some .undef) } }
      have ownedAfter := dispatch_after_actual_undef_installation_balances_the_outgoing_payload
        cfg.child before.retained before.runtime runtime cell old owned inactive empty.1 empty.2.1 empty.2.2.1 loaded dispatched
      have domain := replacing_an_occupied_scalar_with_undef_preserves_the_supported_domain
        cfg.child before.runtime cell old valid.domain loaded
      have native : NativeAlignment cfg.child staged := ⟨valid.native.depths,valid.native.targets,valid.native.views⟩
      split at entered
      · rename_i active
        simp only [Option.bind_eq_some_iff] at entered
        obtain ⟨cursor,registered,same⟩ := entered
        cases same
        cases old with
        | undef | text _ | weak _ =>
            cases dispatched
            change before.runtime.active.isSome = true at active
            rw [inactive] at active
            cases active
        | strong target =>
            obtain ⟨_correct,_one,counter,_released,began⟩ := callback_entry_requires_an_actual_last_owner_decrement
              cfg.child staged runtime target inactive active dispatched
            let consumed : Runtime 1 := { staged with memory := { staged.memory with objects := counter } }
            have consumedDomain : MixedLifetimeCallbackDomain.Domain cfg.child consumed :=
              ⟨domain.admitted,domain.children,domain.separated,domain.readonlyBounded⟩
            have consumedNative : NativeAlignment cfg.child consumed := ⟨native.depths,native.targets,native.views⟩
            obtain ⟨postDomain,postNative,aligned,history,publication,noPrivate⟩ :=
              StructuralArrayDequeuePhase.actual_episode_establishes_no_private_callback_capabilities cfg.child
                consumed runtime consumedDomain consumedNative valid.history valid.publication empty.2.2.2 began
            have boundary := actual_start_establishes_the_framed_callback_boundary cfg.child before.retained runtime cfg.callback cursor
              ownedAfter aligned history publication postDomain postNative registered
            obtain ⟨shape,code⟩ := actual_registration_keeps_the_runtime_and_supplied_code runtime cfg.callback cursor registered
            obtain ⟨fresh,started,zero,unpaused,unfinished,argument⟩ :=
              StructuralArrayCleanupTotality.actual_episode_registers_a_fresh_unpaused_cursor_at_zero cfg.child consumed runtime cfg.callback began
            have same : fresh = cursor := Option.some.inj (started.symm.trans registered)
            subst fresh
            have episode := MixedLifetimeFinalizationOwnership.actual_episode_has_the_concrete_ownership_publication cfg.child consumed runtime began
            have length : before.runtime.memory.cells.length ≤ cursor.runtime.memory.cells.length := by
              rw [shape,episode]
              change before.runtime.memory.cells.length ≤
                ((before.runtime.memory.cells.set cell (some WeakSlots.Value.undef)) ++ [some (WeakSlots.Value.strong cfg.child.target)]).length
              simp only [List.length_append,List.length_set,List.length_singleton]
              omega
            refine ⟨⟨boundary,⟨zero,unpaused,unfinished,argument⟩,code,?_,?_⟩,rfl,rfl⟩
            · rw [shape]; exact noPrivate
            · change (match before.scalarObserver with
                | none => true | some cell => decide (cell < cursor.runtime.memory.cells.length)) = true
              rw [observed]
              exact decide_eq_true (Nat.lt_of_lt_of_le (CellOwners.occupied_location_is_within_table _ cell (.strong target) loaded) length)
      · rename_i notActive
        cases entered
        have returned : runtime.active.isSome = false := by
          cases flag : runtime.active.isSome with
          | false => rfl
          | true => exact False.elim (notActive flag)
        obtain ⟨counter,same,_⟩ := StructuralArrayLifetimeLaws.dispatch_without_callback_keeps_referent_liveness
          cfg.child staged runtime old inactive returned dispatched
        subst runtime
        refine ⟨⟨?_,?_,?_,?_,valid.inactive,valid.registered,valid.history,valid.publication,?_,?_⟩,rfl,rfl⟩
        · simpa only [NegativeLocalRetention.roots,Shell.withRuntime,Option.toList_none,List.flatMap_nil,List.append_nil,Shell.fromState] using ownedAfter
        · exact ⟨domain.admitted,domain.children,domain.separated,domain.readonlyBounded⟩
        · exact ⟨native.depths,native.targets,native.views⟩
        · have aligned := valid.alignment
          simp only [Aligned,Shell.withRuntime,staged,valid.inactive] at aligned ⊢
          exact aligned
        · intro _ impossible; cases impossible
        · change (match before.scalarObserver with
            | none => true | some query => decide (query < (before.runtime.memory.cells.set cell (some .undef)).length)) = true
          rw [observed]
          change decide (cell < (before.runtime.memory.cells.set cell (some WeakSlots.Value.undef)).length) = true
          rw [List.length_set]
          exact decide_eq_true (CellOwners.occupied_location_is_within_table _ cell old loaded)
    · cases completed
  · cases completed

theorem admitted_observer_write_entry_has_total_native_completion
    (cfg : StructuralArrayLifetime.Config) (before : RetainedScalarWrite.Execution)
    (valid : RetainedScalarWrite.Valid cfg before) (defaultCode : cfg.callback = [.observe,.clear,.finish]) :
    ∃ after, complete cfg before = some after ∧ NegativeLocalRetention.Valid cfg after ∧
      after.retained = (shellOf before).retained ∧ after.scalarObserver = (shellOf before).scalarObserver := by
  cases before with
  | ready state => exact ⟨state,rfl,valid,rfl,rfl⟩
  | callback shell cursor =>
      have code := valid.code.trans defaultCode
      obtain ⟨first,second,finished,observed,cleared,returned,boundary,_firstDone,_secondDone,done,_code,_waiting⟩ :=
        FramedDefaultCallback.fresh_default_native_callback_returns_in_three_actual_ticks
          cfg.child shell.retained cursor valid.boundary code valid.noPrivate valid.fresh
      obtain ⟨firstValid,firstCode,firstWaiting⟩ := FramedDefaultCallback.actual_default_tick_preserves_the_native_framed_boundary
        cfg.child shell.retained cursor first valid.boundary code valid.noPrivate observed
      obtain ⟨secondValid,secondCode,secondWaiting⟩ := FramedDefaultCallback.actual_default_tick_preserves_the_native_framed_boundary
        cfg.child shell.retained first second firstValid firstCode firstWaiting cleared
      have firstFootprint := FramedDefaultCallback.actual_default_tick_preserves_storage_roles_and_selected_task
        cfg.child shell.retained cursor first valid.boundary code valid.noPrivate observed
      have secondFootprint := FramedDefaultCallback.actual_default_tick_preserves_storage_roles_and_selected_task
        cfg.child shell.retained first second firstValid firstCode firstWaiting cleared
      have finalFootprint := FramedDefaultCallback.actual_default_tick_preserves_storage_roles_and_selected_task
        cfg.child shell.retained second finished secondValid secondCode secondWaiting returned
      have length := finalFootprint.1.trans (secondFootprint.1.trans firstFootprint.1)
      have inactive : finished.runtime.active = none := by simpa only [done,↓reduceIte] using boundary.phase
      let after := shell.withRuntime finished.runtime
      refine ⟨after,?_,?_,rfl,rfl⟩
      · simp only [complete,Bind.bind,MixedLifetimeCallbackCursor.run,MixedLifetimeCallbackCursor.step,
          observed,cleared,returned,Option.bind_some,done,↓reduceIte]
        rfl
      · refine ⟨?_,boundary.domain,boundary.native,boundary.alignment,inactive,boundary.registered,
          boundary.history,boundary.publication,?_,?_⟩
        · simpa only [NegativeLocalRetention.roots,after,Shell.withRuntime,Option.toList_none,List.flatMap_nil,List.append_nil] using boundary.ownership
        · intro _ impossible; cases impossible
        · change (match shell.scalarObserver with
            | none => true | some cell => decide (cell < finished.runtime.memory.cells.length)) = true
          cases observer : shell.scalarObserver with
          | none => rfl
          | some cell =>
              have bounded := valid.observerBounded
              rw [observer] at bounded
              have old : cell < cursor.runtime.memory.cells.length := of_decide_eq_true bounded
              change decide (cell < finished.runtime.memory.cells.length) = true
              rw [length]
              exact decide_eq_true old

theorem supported_actual_weak_scalar_write_has_total_valid_completion
    (cfg : StructuralArrayLifetime.Config) (before : NegativeLocalRetention.State)
    (execution : RetainedScalarWrite.Execution) (valid : NegativeLocalRetention.Valid cfg before)
    (defaultCode : cfg.callback = [.observe,.clear,.finish]) (publication : publish cfg before = some execution) :
    ∃ after, writeAndFinish cfg before = some after ∧ NegativeLocalRetention.Valid cfg after ∧
      after.retained = before.retained ∧ after.scalarObserver = before.scalarObserver := by
  obtain ⟨entry,roots,observer⟩ := successful_actual_observer_write_establishes_the_native_boundary cfg before execution valid publication
  obtain ⟨after,completed,post,sameRoots,sameObserver⟩ := admitted_observer_write_entry_has_total_native_completion cfg execution entry defaultCode
  refine ⟨after,?_,post,sameRoots.trans roots,sameObserver.trans observer⟩
  simp only [writeAndFinish,publication,Option.bind_some,completed]

end PerlLocal.RetainedScalarWriteLaws
