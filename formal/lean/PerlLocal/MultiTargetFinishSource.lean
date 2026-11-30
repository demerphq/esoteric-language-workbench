import PerlLocal.MultiTargetCurrentClear

/-! Current PC-2 admission and the three distinct scalar/target ownership
cases. Readiness does not identify an arbitrary bounded observer with invocation. -/
namespace PerlLocal.MultiTargetFinishSource
open MultiTargetFinalization MultiTargetGuestGuards MultiTargetGuestPeers
set_option autoImplicit false

structure Ready (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State) : Prop where
  stored : (before.tasks who).callback = some cap
  running : cap.mode = .running
  position : cap.control.next = 2
  arguments : cap.control.arguments = []
  frames : cap.control.argumentFrames = []
  waiting : cap.control.waiting = none
  associated : MultiTargetCallback.associated cfg before who cap = true
  selected : before.selected = who
  registered : !cap.control.awaitingStart = true
  unpaused : !cap.control.paused = true

theorem valid_running_two_position_capsule_is_ready_for_actual_finish
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 2) : Ready cfg who cap before := by
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have flags := contract.2
  simp only [running,Bool.and_eq_true] at flags
  have shape := of_decide_eq_true contract.1.2
  have schedule := List.all_eq_true.mp valid.scheduler who (every_task_is_in_the_two_task_inventory who)
  simp only [stored,running] at schedule
  refine ⟨stored,running,position,?_,shape.2.2.1,shape.2.2.2.1,contract.1.1.1,of_decide_eq_true schedule,flags.1,flags.2⟩
  simpa only [position,Nat.lt_irrefl,↓reduceIte] using shape.2.2.2.2

theorem ready_finish_has_the_actual_guard_and_strong_readonly_invocation
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State) (ready : Ready cfg who cap before) :
    ∃ ticket : MixedLifetimeFinalization.Ticket 2,
      (before.rows cap.target).active = some ticket ∧ ticket.task = who ∧ ticket.identity = cap.control.ticket ∧
      cap.control.invocation = some ticket.argument ∧
      CellOwners.lookup before.cells ticket.argument = some (.strong (cfg.handles cap.target)) ∧
      writable before ticket.argument = false := by
  have associated := ready.associated
  unfold MultiTargetCallback.associated at associated
  cases active : (before.rows cap.target).active with
  | none => rw [active] at associated; cases associated
  | some ticket =>
    simp only [active,Bool.and_eq_true] at associated
    have fields := of_decide_eq_true associated.1.1
    refine ⟨ticket,rfl,fields.2.2.1,fields.1,fields.2.2.2.2.1,fields.2.2.2.2.2,?_⟩
    simpa only [Bool.not_eq_true'] using associated.1.2

theorem occupied_strong_scalar_has_a_positive_actual_payload_owner_count
    (cells : CellOwners.Cells) (cell : Nat) (handle : WeakSlots.Handle)
    (loaded : CellOwners.lookup cells cell = some (.strong handle)) :
    0 < CellOwners.cellCount handle cells := by
  have changed := CellOwners.replacing_cell_changes_only_its_value_ownership cells cell (.strong handle) none handle loaded
  simp only [CellOwners.entryOwns,WeakSlots.owns,↓reduceIte,Nat.add_zero] at changed
  omega

theorem actual_invocation_root_supplies_at_least_one_holder
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (stored : (before.tasks who).callback = some cap) (invocation : cap.control.invocation = some cell) :
    1 ≤ OwnershipCounters.get cfg.keys before.holders cell := by
  have task : 1 ≤ OwnershipCounters.occurrences cell (before.tasks who).roots := by
    simp only [MultiTargetFinalization.Task.roots,stored,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      TaskFinalizerCapsule.Control.roots,invocation,CounterRelease.occurrences_append,
      OwnershipCounters.occurrences,↓reduceIte]
    omega
  rw [owned.counted]
  simp only [roots,List.flatMap_cons,List.flatMap_nil,List.append_nil,CounterRelease.occurrences_append]
  have selected : who = 0 ∨ who = 1 := by omega
  rcases selected with zero | one
  · rw [zero] at task; omega
  · rw [one] at task; omega

theorem ready_current_two_position_tick_is_exactly_the_actual_finish_operation
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State) (ready : Ready cfg who cap before) :
    MultiTargetCallback.tick cfg who before = MultiTargetCallback.finish cfg who before := by
  have guard : (MultiTargetCallback.associated cfg before who cap && decide (before.selected = who) &&
      !cap.control.awaitingStart && !cap.control.paused) = true := by
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨ready.associated,decide_eq_true ready.selected⟩,ready.registered⟩,ready.unpaused⟩
  simp only [MultiTargetCallback.tick,ready.stored,Bind.bind,Option.bind_some,ready.running,guard,↓reduceIte,ready.position]

theorem ready_current_finish_has_three_exhaustive_ownership_cases
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before) (ready : Ready cfg who cap before) :
    ∃ cell, cap.control.invocation = some cell ∧
      ((2 ≤ OwnershipCounters.get cfg.keys before.holders cell) ∨
        (OwnershipCounters.get cfg.keys before.holders cell = 1 ∧ 2 ≤ OwnershipCounters.get targetKeys before.owners cap.target) ∨
        (OwnershipCounters.get cfg.keys before.holders cell = 1 ∧ OwnershipCounters.get targetKeys before.owners cap.target = 1)) := by
  obtain ⟨ticket,_guard,_task,_identity,invocation,loaded,_readonly⟩ := ready_finish_has_the_actual_guard_and_strong_readonly_invocation cfg who cap before ready
  have scalar := actual_invocation_root_supplies_at_least_one_holder cfg who cap ticket.argument before valid.ownership ready.stored invocation
  have actualOwners := occupied_strong_scalar_has_a_positive_actual_payload_owner_count before.cells ticket.argument (cfg.handles cap.target) loaded
  have owners : 1 ≤ OwnershipCounters.get targetKeys before.owners cap.target := by rw [valid.ownership.objects]; omega
  refine ⟨ticket.argument,invocation,?_⟩
  by_cases shared : 2 ≤ OwnershipCounters.get cfg.keys before.holders ticket.argument
  · exact Or.inl shared
  · right
    have single : OwnershipCounters.get cfg.keys before.holders ticket.argument = 1 := by omega
    by_cases rescued : 2 ≤ OwnershipCounters.get targetKeys before.owners cap.target
    · exact Or.inl ⟨single,rescued⟩
    · exact Or.inr ⟨single,by omega⟩

end PerlLocal.MultiTargetFinishSource
