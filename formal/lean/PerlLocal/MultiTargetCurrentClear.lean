import PerlLocal.MultiTargetCurrentBody

/-! Current PC-1 argument clearing derives AT LEAST two holders from actual
roots. Additional aliases remain counted and keep the occupied scalar alive. -/
namespace PerlLocal.MultiTargetCurrentClear
open MultiTargetFinalization MultiTargetGuestGuards MultiTargetGuestPeers MultiTargetControlStep
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def clearedCap (cap : Capsule) : Capsule :=
  { cap with mode := .running,control := { cap.control with arguments := [],next := 2 } }
def cleared (cfg : Config) (who : Fin 2) (cap : Capsule) (cell remaining : Nat) (before : State) : State :=
  { stepped who (clearedCap cap) (before.tasks who).argumentObserver before with
    holders := Views.put before.holders (cfg.keys.key cell) remaining }

theorem actual_invocation_and_argument_roots_supply_at_least_two_holders
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (stored : (before.tasks who).callback = some cap)
    (invocation : cap.control.invocation = some cell) (arguments : cap.control.arguments = [cell]) :
    2 ≤ OwnershipCounters.get cfg.keys before.holders cell := by
  have localRoots : 2 ≤ OwnershipCounters.occurrences cell (before.tasks who).roots := by
    simp only [MultiTargetFinalization.Task.roots,stored,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      TaskFinalizerCapsule.Control.roots,invocation,arguments,CounterRelease.occurrences_append,
      OwnershipCounters.occurrences,↓reduceIte]
    omega
  rw [owned.counted]
  simp only [roots,List.flatMap_cons,List.flatMap_nil,List.append_nil,CounterRelease.occurrences_append]
  have selected : who = 0 ∨ who = 1 := by omega
  rcases selected with zero | one
  · rw [zero] at localRoots
    omega
  · rw [one] at localRoots
    omega

theorem valid_one_position_capsule_derives_actual_invocation_argument_shape_and_support
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (position : cap.control.next = 1) :
    ∃ cell, cap.control.invocation = some cell ∧ cap.control.arguments = [cell] ∧
      cap.control.argumentFrames = [] ∧ cap.control.waiting = none ∧
      CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)) ∧
      writable before cell = false ∧ 2 ≤ OwnershipCounters.get cfg.keys before.holders cell := by
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have associated := contract.1.1.1
  unfold MultiTargetCallback.associated at associated
  cases active : (before.rows cap.target).active with
  | none => rw [active] at associated; cases associated
  | some ticket =>
    simp only [active,Bool.and_eq_true] at associated
    have fields := of_decide_eq_true associated.1.1
    have shape := of_decide_eq_true contract.1.2
    have arguments : cap.control.arguments = [ticket.argument] := by
      simpa only [position,show (1 : Nat) < 2 from by decide,↓reduceIte,fields.2.2.2.2.1,Option.toList_some] using shape.2.2.2.2
    refine ⟨ticket.argument,fields.2.2.2.2.1,arguments,shape.2.2.1,shape.2.2.2.1,fields.2.2.2.2.2,?_,?_⟩
    · simpa only [Bool.not_eq_true'] using associated.1.2
    · exact actual_invocation_and_argument_roots_supply_at_least_two_holders cfg who cap ticket.argument before valid.ownership stored fields.2.2.2.2.1 arguments

theorem actual_one_position_tick_clears_one_holder_and_keeps_every_additional_alias
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell extra : Nat) (before : State)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 1) (arguments : cap.control.arguments = [cell])
    (associated : MultiTargetCallback.associated cfg before who cap = true)
    (selected : before.selected = who)
    (registered : !cap.control.awaitingStart = true) (unpaused : !cap.control.paused = true)
    (count : OwnershipCounters.get cfg.keys before.holders cell = extra+2) :
    MultiTargetCallback.tick cfg who before = some (cleared cfg who cap cell (extra+1) before) := by
  simp only [MultiTargetCallback.tick,stored,Bind.bind,Option.bind_some,running,associated,selected,
    decide_true,registered,unpaused,Bool.and_self,↓reduceIte,position,arguments,List.length_cons,List.length_nil,
    MultiTargetCallback.clearArguments,MultiTargetCallback.setCapsule,setTask,MultiTargetFinalization.dropCell,
    CellArenaLaws.kernel,HolderDetach.release,OwnershipCounters.release,count,Option.bind_some,cleared,clearedCap,stepped]
  simp only [registered,unpaused,Bool.true_and,Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind_some]
  have ready : (!cap.control.awaitingStart && !cap.control.paused) = true := (Bool.and_eq_true _ _).mpr ⟨registered,unpaused⟩
  rw [ready]
  simp only [↓reduceIte]
  congr 2
  funext task
  by_cases owner : task = who <;> simp only [owner,↓reduceIte]

/-- Counts come from ORIGINAL current roots; every additional alias appears
in extra. The output keeps the invocation scalar occupied with extra+1 holds. -/
theorem valid_current_one_position_capsule_derives_actual_clear_and_remaining_alias_count
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 1) :
    ∃ cell extra,
      cap.control.invocation = some cell ∧ OwnershipCounters.get cfg.keys before.holders cell = extra+2 ∧
      MultiTargetCallback.tick cfg who before = some (cleared cfg who cap cell (extra+1) before) ∧
      OwnershipCounters.get cfg.keys (cleared cfg who cap cell (extra+1) before).holders cell = extra+1 ∧
      CellOwners.lookup (cleared cfg who cap cell (extra+1) before).cells cell = some (.strong (cfg.handles cap.target)) ∧
      ((cleared cfg who cap cell (extra+1) before).tasks who).argumentObserver = (before.tasks who).argumentObserver := by
  obtain ⟨cell,invocation,arguments,_frames,_waiting,loaded,_readonly,lower⟩ :=
    valid_one_position_capsule_derives_actual_invocation_argument_shape_and_support cfg who cap before valid stored position
  let extra := OwnershipCounters.get cfg.keys before.holders cell - 2
  have count : OwnershipCounters.get cfg.keys before.holders cell = extra+2 := by omega
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have flags := contract.2
  simp only [running,Bool.and_eq_true] at flags
  have schedule := List.all_eq_true.mp valid.scheduler who (every_task_is_in_the_two_task_inventory who)
  simp only [stored,running] at schedule
  have selected := of_decide_eq_true schedule
  have actual := actual_one_position_tick_clears_one_holder_and_keeps_every_additional_alias cfg who cap cell extra before stored running position arguments contract.1.1.1 selected flags.1 flags.2 count
  refine ⟨cell,extra,invocation,count,actual,?_,loaded,?_⟩
  · change OwnershipCounters.get cfg.keys (Views.put before.holders (cfg.keys.key cell) (extra+1)) cell = extra+1
    simp only [OwnershipCounters.get,Views.get_put_here,Option.getD_some]
  · simp only [cleared,stepped,setTask,↓reduceIte]

theorem current_clear_removes_exactly_one_actual_argument_root
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell remaining : Nat) (before : State)
    (stored : (before.tasks who).callback = some cap) (arguments : cap.control.arguments = [cell]) :
    ∀ query,
      OwnershipCounters.occurrences query (roots before) =
        OwnershipCounters.occurrences query (roots (cleared cfg who cap cell remaining before)) + (if query = cell then 1 else 0) ∧
      OwnershipCounters.occurrences query (MultiTargetGuestDomain.parentRoots before) =
        OwnershipCounters.occurrences query (MultiTargetGuestDomain.parentRoots (cleared cfg who cap cell remaining before)) + (if query = cell then 1 else 0) := by
  let after := cleared cfg who cap cell remaining before
  intro query
  have taskDelta (task : Fin 2) : OwnershipCounters.occurrences query (after.tasks task).roots +
      (if task = who ∧ query = cell then 1 else 0) = OwnershipCounters.occurrences query (before.tasks task).roots := by
    by_cases owner : task = who
    · subst task
      simp only [after,cleared,clearedCap,stepped,setTask,↓reduceIte,MultiTargetFinalization.Task.roots,stored,
        Option.toList_some,List.flatMap_cons,List.flatMap_nil,TaskFinalizerCapsule.Control.roots,arguments,
        CounterRelease.occurrences_append,OwnershipCounters.occurrences,true_and,List.append_nil]
      by_cases same : query = cell
      · simp only [ite_eq_left same]; omega
      · simp only [ite_eq_right same]; omega
    · simp only [after,cleared,stepped,setTask,owner,↓reduceIte,false_and,Nat.add_zero]
  have first := taskDelta 0
  have second := taskDelta 1
  have rows : after.rows = before.rows := rfl
  change OwnershipCounters.occurrences query (roots before) = OwnershipCounters.occurrences query (roots after) + _ ∧
    OwnershipCounters.occurrences query (MultiTargetGuestDomain.parentRoots before) = OwnershipCounters.occurrences query (MultiTargetGuestDomain.parentRoots after) + _
  simp only [roots,MultiTargetGuestDomain.parentRoots,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    CounterRelease.occurrences_append,rows]
  have selected : who = 0 ∨ who = 1 := by omega
  rcases selected with zero | one
  · simp only [zero,show (1 : Fin 2) ≠ 0 by decide,false_and,true_and,ite_false,Nat.add_zero] at first second
    constructor <;> omega
  · simp only [one,show (0 : Fin 2) ≠ 1 by decide,false_and,true_and,ite_false,Nat.add_zero] at first second
    constructor <;> omega

theorem current_clear_keeps_complete_storage_ownership_with_additional_aliases
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell extra : Nat) (before : State)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (stored : (before.tasks who).callback = some cap) (arguments : cap.control.arguments = [cell])
    (count : OwnershipCounters.get cfg.keys before.holders cell = extra+2) :
    MultiTargetInvariant.Ownership cfg (cleared cfg who cap cell (extra+1) before) := by
  have release : OwnershipCounters.release cfg.keys before.holders cell =
      some (Views.put before.holders (cfg.keys.key cell) (extra+1),false) := by
    simp only [OwnershipCounters.release,count]
  have detach := HolderDetach.nonfinal_release_keeps_storage cfg.keys before.holders
    (Views.put before.holders (cfg.keys.key cell) (extra+1)) cell before.cells CellOwners.lookup
    (fun cells location => cells.set location none) release
  have coherent := CellArenaLaws.successful_release_preserves_occupancy cfg.keys before.holders before.cells cell _ owned.occupied detach
  have counts := (OwnershipCounters.successful_release_decrements_exactly_one_count cfg.keys before.holders _ cell false release).2.1
  have actualRoots := current_clear_removes_exactly_one_actual_argument_root cfg who cap cell (extra+1) before stored arguments
  refine ⟨?_,coherent,owned.objects,owned.live,owned.canonical⟩
  intro query
  have counted := owned.counted query
  have reduced := counts query
  have rootDelta := (actualRoots query).1
  change OwnershipCounters.get cfg.keys (Views.put before.holders (cfg.keys.key cell) (extra+1)) query = _
  omega

theorem current_clear_preserves_the_complete_domain_without_adding_parent_roles
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell remaining : Nat) (before : State)
    (domain : MultiTargetInvariant.domain cfg before = true)
    (stored : (before.tasks who).callback = some cap) (arguments : cap.control.arguments = [cell]) :
    MultiTargetInvariant.domain cfg (cleared cfg who cap cell remaining before) = true := by
  let after := cleared cfg who cap cell remaining before
  have original := domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original ⊢
  refine ⟨⟨⟨⟨original.1.1.1.1,original.1.1.1.2⟩,original.1.1.2⟩,?_⟩,?_⟩
  · have contexts (task : Fin 2) : (after.tasks task).context = (before.tasks task).context := by
      by_cases owner : task = who <;> simp only [after,cleared,stepped,setTask,owner,↓reduceIte]
    have observers (task : Fin 2) : (after.tasks task).argumentObserver = (before.tasks task).argumentObserver := by
      by_cases owner : task = who <;> simp only [after,cleared,stepped,setTask,owner,↓reduceIte]
    have bounds (observer : Option Nat) : MultiTargetInvariant.observerBound after observer = MultiTargetInvariant.observerBound before observer := by cases observer <;> rfl
    change (([0,1] : List (Fin 2)).all fun task => MultiTargetInvariant.observerBound after (after.tasks task).argumentObserver &&
      decide (0 < (after.tasks task).context.aliases ∧ (after.tasks task).context.releases = []) &&
      MultiTargetInvariant.observerBound after (after.tasks task).context.scalarObserver &&
      (MultiTargetFinalization.resolve cfg (after.tasks task).context.object).isNone &&
      ((after.tasks task).context.pending.all fun frame => match frame with
        | .array target _ _ => decide (target = (after.tasks task).context.object) | .hash _ => false)) = true
    apply List.all_eq_true.mpr
    intro task member
    have oldTask := List.all_eq_true.mp original.1.2 task member
    simp only [Bool.and_eq_true] at oldTask ⊢
    refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
    · rw [observers,bounds]; exact oldTask.1.1.1.1
    · rw [contexts]; exact oldTask.1.1.1.2
    · rw [contexts,bounds]; exact oldTask.1.1.2
    · rw [contexts]; exact oldTask.1.2
    · rw [contexts]; exact oldTask.2
  · change ((MultiTargetGuestDomain.parentRoots after).all fun parent =>
      (MultiTargetGuestDomain.canonicalRoots before).all fun child => decide (parent ≠ child)) = true
    apply List.all_eq_true.mpr
    intro parent member
    have rootsDelta : OwnershipCounters.occurrences parent (MultiTargetGuestDomain.parentRoots before) =
        OwnershipCounters.occurrences parent (MultiTargetGuestDomain.parentRoots after) + (if parent = cell then 1 else 0) :=
      (current_clear_removes_exactly_one_actual_argument_root cfg who cap cell remaining before stored arguments parent).2
    have nonzero : OwnershipCounters.occurrences parent (MultiTargetGuestDomain.parentRoots after) ≠ 0 :=
      fun zero => ((OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero) member
    have positive : 0 < OwnershipCounters.occurrences parent (MultiTargetGuestDomain.parentRoots before) := by omega
    have originalMember := OwnershipCounters.positive_occurrences_witness_membership parent (MultiTargetGuestDomain.parentRoots before) positive
    exact List.all_eq_true.mp original.2 parent originalMember

theorem current_cleared_capsule_has_its_complete_contract
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell remaining : Nat) (before : State)
    (original : capsuleContract cfg before who cap = true) (running : cap.mode = .running) :
    capsuleContract cfg (cleared cfg who cap cell remaining before) who (clearedCap cap) = true := by
  have original := original
  simp only [capsuleContract,Bool.and_eq_true] at original ⊢
  have flags := original.2
  simp only [running] at flags
  refine ⟨⟨⟨original.1.1.1,original.1.1.2⟩,?_⟩,flags⟩
  · have structural := of_decide_eq_true original.1.2
    obtain ⟨observer,_next,frames,waiting,_arguments⟩ := structural
    apply decide_eq_true
    refine ⟨?_,by change (2 : Nat) ≤ 2; decide,frames,waiting,?_⟩
    · simpa only [cleared,clearedCap,stepped,setTask,↓reduceIte] using observer
    · change ([] : List Nat) = if (2 : Nat) < 2 then cap.control.invocation.toList else []
      simp only [Nat.lt_irrefl,↓reduceIte]

theorem current_clear_preserves_complete_validity_with_additional_aliases
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell extra : Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (arguments : cap.control.arguments = [cell])
    (count : OwnershipCounters.get cfg.keys before.holders cell = extra+2) :
    MultiTargetInvariant.Valid cfg (cleared cfg who cap cell (extra+1) before) := by
  have owned := current_clear_keeps_complete_storage_ownership_with_additional_aliases cfg who cap cell extra before valid.ownership stored arguments count
  have domain := current_clear_preserves_the_complete_domain_without_adding_parent_roles cfg who cap cell (extra+1) before valid.domain stored arguments
  have original := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  have contract : capsuleContract cfg (stepped who (clearedCap cap) (before.tasks who).argumentObserver before) who (clearedCap cap) = true :=
    current_cleared_capsule_has_its_complete_contract cfg who cap cell (extra+1) before original running
  have guards := current_control_step_preserves_guard_authorization cfg who cap (clearedCap cap) (before.tasks who).argumentObserver before
    valid stored rfl rfl rfl contract
  have peers := (progressing_a_nonwaiting_capsule_preserves_complete_peer_continuations cfg who cap (clearedCap cap) (before.tasks who).argumentObserver before
    stored (Or.inr running) rfl rfl rfl).trans valid.peers
  have schedule := current_control_progress_preserves_scheduler_from_a_runnable_source who cap (clearedCap cap) (before.tasks who).argumentObserver before stored (Or.inr running) valid.scheduler
  exact ⟨owned,guards,domain,peers,schedule,valid.publication,valid.history⟩

theorem actual_one_position_tick_preserves_complete_current_state_validity
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 1) (actual : MultiTargetCallback.tick cfg who before = some after) :
    MultiTargetInvariant.Valid cfg after := by
  obtain ⟨cell,extra,invocation,count,expected,_remaining,_loaded,_observer⟩ :=
    valid_current_one_position_capsule_derives_actual_clear_and_remaining_alias_count cfg who cap before valid stored running position
  have same := Option.some.inj (actual.symm.trans expected)
  subst after
  obtain ⟨sourceCell,sourceInvocation,arguments,_frames,_waiting,_payload,_readonly,_lower⟩ :=
    valid_one_position_capsule_derives_actual_invocation_argument_shape_and_support cfg who cap before valid stored position
  have sameCell := Option.some.inj (sourceInvocation.symm.trans invocation)
  rw [sameCell] at arguments
  exact current_clear_preserves_complete_validity_with_additional_aliases cfg who cap cell extra before valid stored running arguments count

theorem every_valid_running_one_position_capsule_has_a_successful_valid_actual_clear
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 1) :
    ∃ after, MultiTargetCallback.tick cfg who before = some after ∧ MultiTargetInvariant.Valid cfg after := by
  obtain ⟨cell,extra,_invocation,_count,actual,_remaining,_loaded,_observer⟩ :=
    valid_current_one_position_capsule_derives_actual_clear_and_remaining_alias_count cfg who cap before valid stored running position
  exact ⟨_,actual,actual_one_position_tick_preserves_complete_current_state_validity cfg who cap before _ valid stored running position actual⟩

theorem actual_clear_carries_observed_invocation_identity_and_liveness
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 1) (actual : MultiTargetCallback.tick cfg who before = some after)
    (observedIdentity : (before.tasks who).argumentObserver = cap.control.invocation) :
    ∃ cell, (after.tasks who).argumentObserver = some cell ∧
      ((after.tasks who).callback.bind fun current => current.control.invocation) = some cell ∧
      observedArgumentAlive after who = true := by
  obtain ⟨cell,extra,invocation,_count,expected,_remaining,loaded,observer⟩ :=
    valid_current_one_position_capsule_derives_actual_clear_and_remaining_alias_count cfg who cap before valid stored running position
  have same := Option.some.inj (actual.symm.trans expected)
  subst after
  have observer := observer.trans (observedIdentity.trans invocation)
  refine ⟨cell,observer,?_,?_⟩
  · simp only [cleared,stepped,setTask,↓reduceIte,Option.bind_some,clearedCap,invocation]
  · simp only [observedArgumentAlive,observer,loaded,Option.isSome_some]

end PerlLocal.MultiTargetCurrentClear
