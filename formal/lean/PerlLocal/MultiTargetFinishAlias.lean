import PerlLocal.MultiTargetFinishClosure

/-! Actual PC2 finish when another holder keeps the invocation scalar alive.
Scalar alias multiplicity does not create another strong payload owner. -/
namespace PerlLocal.MultiTargetFinishAlias
open MultiTargetFinalization MultiTargetFinishSource MultiTargetFinishPrefix MultiTargetFinishClosure
set_option autoImplicit false

def consumedAlias (cfg : Config) (who : Fin 2) (cap : Capsule) (cell remaining : Nat) (before : State) : State :=
  let released := { before with holders := Views.put before.holders (cfg.keys.key cell) remaining }
  let unguarded := setRow released cap.target { before.rows cap.target with active := none }
  setTask unguarded who { before.tasks who with callback := none }

theorem surviving_invocation_alias_derives_the_actual_consumed_footprint
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell remaining : Nat) (before : State) :
    Consumed who cap before (consumedAlias cfg who cap cell remaining before) := by
  refine ⟨fun _ _ loaded => loaded,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,Or.inl ?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals first
    | (intro other different; simp only [consumedAlias,setTask,setRow,different,↓reduceIte])
    | simp only [consumedAlias,setTask,setRow,↓reduceIte]

theorem actual_alias_finish_removes_only_the_invocation_root
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell remaining : Nat) (before : State)
    (stored : (before.tasks who).callback = some cap)
    (invocation : cap.control.invocation = some cell)
    (arguments : cap.control.arguments = []) (frames : cap.control.argumentFrames = []) :
    ∀ query, OwnershipCounters.occurrences query (roots before) =
      OwnershipCounters.occurrences query (roots (consumedAlias cfg who cap cell remaining before)) +
        (if query = cell then 1 else 0) := by
  intro query
  let current := consumedAlias cfg who cap cell remaining before
  have taskDelta (task : Fin 2) : OwnershipCounters.occurrences query (before.tasks task).roots =
      OwnershipCounters.occurrences query (current.tasks task).roots + (if task = who ∧ query = cell then 1 else 0) := by
    by_cases same : task = who
    · subst task
      simp only [current,consumedAlias,setTask,↓reduceIte,MultiTargetFinalization.Task.roots,stored,
        Option.toList_some,Option.toList_none,List.flatMap_cons,List.flatMap_nil,TaskFinalizerCapsule.Control.roots,invocation,arguments,frames,
        CounterRelease.occurrences_append,OwnershipCounters.occurrences,List.append_nil,true_and]
      by_cases selected : query = cell <;> simp only [selected,↓reduceIte] <;> omega
    · simp only [current,consumedAlias,setTask,setRow,same,↓reduceIte,false_and,Nat.add_zero]
  have first := taskDelta 0
  have second := taskDelta 1
  have canonical (target : Target) : (current.rows target).canonical = (before.rows target).canonical := by
    by_cases same : target = cap.target <;> simp only [current,consumedAlias,setTask,setRow,same,↓reduceIte]
  change OwnershipCounters.occurrences query (roots before) = OwnershipCounters.occurrences query (roots current) + _
  simp only [roots,canonical,List.flatMap_cons,List.flatMap_nil,List.append_nil,CounterRelease.occurrences_append]
  have choices : who = 0 ∨ who = 1 := by omega
  rcases choices with zero | one
  · simp only [zero,show (1 : Fin 2) ≠ 0 by decide,false_and,true_and,ite_false,Nat.add_zero] at first second
    omega
  · simp only [one,show (0 : Fin 2) ≠ 1 by decide,false_and,true_and,ite_false,Nat.add_zero] at first second
    omega


theorem surviving_invocation_alias_derives_complete_consumed_ownership
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell extra : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (invocation : cap.control.invocation = some cell)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)))
    (count : OwnershipCounters.get cfg.keys before.holders cell = extra+2) :
    MultiTargetInvariant.Ownership cfg (consumedAlias cfg who cap cell (extra+1) before) := by
  have release : OwnershipCounters.release cfg.keys before.holders cell =
      some (Views.put before.holders (cfg.keys.key cell) (extra+1),false) := by
    simp only [OwnershipCounters.release,count]
  have detached := HolderDetach.nonfinal_release_keeps_storage cfg.keys before.holders
    (Views.put before.holders (cfg.keys.key cell) (extra+1)) cell before.cells CellOwners.lookup
    (fun cells location => cells.set location none) release
  have coherent := CellArenaLaws.successful_release_preserves_occupancy cfg.keys before.holders before.cells cell _ valid.ownership.occupied detached
  have delta := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys before.holders _ cell false release).2.1
  have actualRoots := actual_alias_finish_removes_only_the_invocation_root cfg who cap cell (extra+1) before ready.stored invocation ready.arguments ready.frames
  have positive := occupied_strong_scalar_has_a_positive_actual_payload_owner_count before.cells cell (cfg.handles cap.target) loaded
  refine ⟨?_,coherent,valid.ownership.objects,?_,?_⟩
  · intro query
    have source := valid.ownership.counted query
    have counters := delta query
    have roots := actualRoots query
    change OwnershipCounters.get cfg.keys (Views.put before.holders (cfg.keys.key cell) (extra+1)) query = _
    omega
  · intro target
    by_cases same : target = cap.target
    · subst target
      simp only [consumedAlias,setTask,setRow,↓reduceIte]
      rw [valid.ownership.live]
      simp only [decide_eq_true (Or.inl positive),Option.isSome_none,Bool.false_eq_true,or_false,decide_eq_true positive]
    · simpa only [consumedAlias,setTask,setRow,same,↓reduceIte] using valid.ownership.live target
  · intro target
    by_cases same : target = cap.target <;>
      simpa only [consumedAlias,setTask,setRow,same,↓reduceIte] using valid.ownership.canonical target

theorem actual_finish_with_a_surviving_scalar_alias_uses_the_nonfinal_release
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell extra : Nat) (before : State)
    (ready : Ready cfg who cap before) (invocation : cap.control.invocation = some cell)
    (count : OwnershipCounters.get cfg.keys before.holders cell = extra+2)
    (positive : 0 < OwnershipCounters.get targetKeys before.owners cap.target) :
    MultiTargetCallback.finish cfg who before =
      MultiTargetCallback.completeReturn cfg who cap (consumedAlias cfg who cap cell (extra+1) before) := by
  have guard : (MultiTargetCallback.associated cfg before who cap &&
      decide (before.selected = who ∧ cap.control.next = 2 ∧ cap.control.arguments = [] ∧
        cap.control.argumentFrames = [] ∧ cap.control.waiting = none) &&
      !cap.control.awaitingStart && !cap.control.paused) = true := by
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨ready.associated,decide_eq_true
        ⟨ready.selected,ready.position,ready.arguments,ready.frames,ready.waiting⟩⟩,ready.registered⟩,ready.unpaused⟩
  have nonzero : OwnershipCounters.get targetKeys before.owners cap.target ≠ 0 := Nat.ne_of_gt positive
  simp only [MultiTargetCallback.finish,ready.stored,Bind.bind,Option.bind_some,guard,↓reduceIte,ready.running,invocation,
    MultiTargetCallback.setCapsule,setTask,MultiTargetFinalization.dropCell,CellArenaLaws.kernel,HolderDetach.release,
    OwnershipCounters.release,count,Option.bind_some,Option.bind_none,Bool.false_eq_true,nonzero,consumedAlias,setRow]
  congr 2
  funext query
  by_cases same : query = who <;> simp only [same,↓reduceIte]

theorem current_finish_is_total_and_valid_when_an_alias_keeps_invocation_alive
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before)
    (invocation : cap.control.invocation = some cell)
    (shared : 2 ≤ OwnershipCounters.get cfg.keys before.holders cell) :
    ∃ after, MultiTargetCallback.finish cfg who before = some after ∧
      MultiTargetInvariant.Valid cfg after ∧ (after.tasks who).callback = none ∧
      CellOwners.lookup after.cells cell = some (.strong (cfg.handles cap.target)) ∧
      (after.rows cap.target).live = true ∧
      OwnershipCounters.get cfg.keys after.holders cell + 1 = OwnershipCounters.get cfg.keys before.holders cell ∧
      after.owners = before.owners ∧
      (after.rows cap.target).canonical = (before.rows cap.target).canonical ∧
      (after.tasks who).argumentObserver = (before.tasks who).argumentObserver := by
  let extra := OwnershipCounters.get cfg.keys before.holders cell - 2
  have count : OwnershipCounters.get cfg.keys before.holders cell = extra+2 := by dsimp only [extra]; omega
  obtain ⟨ticket,_guard,_task,_identity,actualInvocation,actualLoaded,_readonly⟩ :=
    ready_finish_has_the_actual_guard_and_strong_readonly_invocation cfg who cap before ready
  have same : cell = ticket.argument := Option.some.inj (invocation.symm.trans actualInvocation)
  have loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)) := by rw [same]; exact actualLoaded
  have positive := occupied_strong_scalar_has_a_positive_actual_payload_owner_count before.cells cell (cfg.handles cap.target) loaded
  have cachedPositive : 0 < OwnershipCounters.get targetKeys before.owners cap.target := by rw [valid.ownership.objects]; exact positive
  let current := consumedAlias cfg who cap cell (extra+1) before
  have footprint := surviving_invocation_alias_derives_the_actual_consumed_footprint cfg who cap cell (extra+1) before
  have owned := surviving_invocation_alias_derives_complete_consumed_ownership cfg who cap cell extra before valid ready invocation loaded count
  obtain ⟨returned,closed⟩ := derived_consumed_storage_closes_to_complete_current_validity cfg who cap before current valid ready footprint owned
  have actual := actual_finish_with_a_surviving_scalar_alias_uses_the_nonfinal_release cfg who cap cell extra before ready invocation count cachedPositive
  rw [returned] at actual
  refine ⟨returnedState who cap current,actual,closed,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (MultiTargetCallbackLaws.successful_finish_consumes_the_actual_current_callback_slot cfg who before _ actual).1
  · have cells := (consumed_return_preserves_current_storage_and_every_owning_root who cap current).1
    rw [cells]; exact loaded
  · have cells := (consumed_return_preserves_current_storage_and_every_owning_root who cap current).1
    rw [closed.ownership.live,cells]
    exact decide_eq_true (Or.inl positive)
  · have holders := (consumed_return_preserves_current_storage_and_every_owning_root who cap current).2.1
    rw [holders]
    change OwnershipCounters.get cfg.keys (Views.put before.holders (cfg.keys.key cell) (extra+1)) cell + 1 = _
    rw [count]
    simp only [OwnershipCounters.get,Views.get_put_here,Option.getD_some]
  · exact (consumed_return_preserves_current_storage_and_every_owning_root who cap current).2.2.1
  · have rows := (consumed_return_preserves_current_storage_and_every_owning_root who cap current).2.2.2.1
    rw [rows]
    simp only [current,consumedAlias,setTask,setRow,↓reduceIte]
  · rw [(actual_return_keeps_all_capsule_context_observer_and_selection_fields who cap current).2.2.1]
    exact footprint.observer

end PerlLocal.MultiTargetFinishAlias
