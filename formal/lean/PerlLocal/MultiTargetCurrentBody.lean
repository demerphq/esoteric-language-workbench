import PerlLocal.MultiTargetControlStep

/-! Actual registration and observation on the CURRENT shared state, including
child callbacks returning to peer work. No original entry snapshot is assumed. -/
namespace PerlLocal.MultiTargetCurrentBody
open MultiTargetFinalization MultiTargetGuestGuards MultiTargetGuestPeers MultiTargetControlStep
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def registeredCap (cap : Capsule) : Capsule :=
  { cap with mode := .running,control := { cap.control with awaitingStart := false } }
def registered (who : Fin 2) (cap : Capsule) (before : State) : State :=
  stepped who (registeredCap cap) (before.tasks who).argumentObserver before

theorem actual_registration_is_the_current_stored_capsule_update
    (cfg : Config) (who : Fin 2) (before after : State)
    (actual : MultiTargetCallback.start cfg who before = some after) :
    ∃ cap, (before.tasks who).callback = some cap ∧ cap.mode = .starting ∧ after = registered who cap before := by
  unfold MultiTargetCallback.start at actual
  simp only [Bind.bind,Option.bind_eq_some_iff] at actual
  obtain ⟨cap,stored,actual⟩ := actual
  cases mode : cap.mode <;> simp only [mode] at actual
  all_goals first | cases actual | skip
  split at actual
  · cases actual
    exact ⟨cap,stored,mode,rfl⟩
  · cases actual

theorem actual_registered_capsule_has_its_complete_current_contract
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (original : capsuleContract cfg before who cap = true) (starting : cap.mode = .starting) :
    capsuleContract cfg (registered who cap before) who (registeredCap cap) = true := by
  have original := original
  simp only [capsuleContract,Bool.and_eq_true] at original ⊢
  have flags := original.2
  simp only [starting,Bool.and_eq_true] at flags
  have position := of_decide_eq_true flags.2
  refine ⟨⟨⟨original.1.1.1,original.1.1.2⟩,?_⟩,?_⟩
  · have structural := of_decide_eq_true original.1.2
    obtain ⟨observer,next,frames,waiting,arguments⟩ := structural
    apply decide_eq_true
    refine ⟨?_,next,frames,waiting,?_⟩
    · simpa only [registered,registeredCap,stepped,setTask,↓reduceIte] using observer
    · simpa only [registeredCap,position,show (0 : Nat) < 2 from by decide,↓reduceIte] using arguments
  · exact flags.1.2

theorem actual_registration_preserves_complete_current_state_validity
    (cfg : Config) (who : Fin 2) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (actual : MultiTargetCallback.start cfg who before = some after) :
    MultiTargetInvariant.Valid cfg after := by
  obtain ⟨cap,stored,starting,same⟩ := actual_registration_is_the_current_stored_capsule_update cfg who before after actual
  subst after
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  have domain := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at domain
  have ownDomain := List.all_eq_true.mp domain.1.2 who (every_task_is_in_the_two_task_inventory who)
  simp only [Bool.and_eq_true] at ownDomain
  exact root_preserving_current_control_progress_preserves_complete_validity cfg who cap (registeredCap cap)
    (before.tasks who).argumentObserver before valid stored (Or.inl starting) rfl rfl rfl rfl rfl rfl ownDomain.1.1.1.1
    (actual_registered_capsule_has_its_complete_current_contract cfg who cap before contract starting)

def observedCap (cap : Capsule) (cell : Nat) : Capsule :=
  { cap with mode := .running,control := { cap.control with weakArgument := some cell,next := 1 } }
def observed (who : Fin 2) (cap : Capsule) (cell : Nat) (before : State) : State :=
  stepped who (observedCap cap cell) (some cell) before

theorem actual_zero_position_tick_observes_the_loaded_current_argument
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before after : State)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 0) (actual : MultiTargetCallback.tick cfg who before = some after) :
    ∃ cell value, cap.control.arguments.head? = some cell ∧ CellOwners.lookup before.cells cell = some value ∧
      after = observed who cap cell before := by
  unfold MultiTargetCallback.tick at actual
  simp only [stored,Bind.bind,Option.bind_some,running,position] at actual
  split at actual
  · simp only [Option.bind_eq_some_iff] at actual
    obtain ⟨cell,head,value,loaded,actual⟩ := actual
    cases actual
    exact ⟨cell,value,head,loaded,rfl⟩
  · cases actual

theorem actual_observed_capsule_has_its_complete_current_contract
    (cfg : Config) (who : Fin 2) (cap : Capsule) (cell : Nat) (value : WeakSlots.Value) (before : State)
    (original : capsuleContract cfg before who cap = true) (running : cap.mode = .running)
    (position : cap.control.next = 0) (loaded : CellOwners.lookup before.cells cell = some value) :
    capsuleContract cfg (observed who cap cell before) who (observedCap cap cell) = true := by
  have original := original
  simp only [capsuleContract,Bool.and_eq_true] at original ⊢
  have flags := original.2
  simp only [running] at flags
  have inside := CellOwners.occupied_location_is_within_table before.cells cell value loaded
  refine ⟨⟨⟨original.1.1.1,?_⟩,?_⟩,flags⟩
  · exact decide_eq_true inside
  · have structural := of_decide_eq_true original.1.2
    obtain ⟨_observer,_next,frames,waiting,arguments⟩ := structural
    apply decide_eq_true
    refine ⟨?_,by change (1 : Nat) ≤ 2; decide,frames,waiting,?_⟩
    · simp only [observed,observedCap,stepped,setTask,↓reduceIte]
    · simpa only [observedCap,position,show (0 : Nat) < 2 from by decide,show (1 : Nat) < 2 from by decide,↓reduceIte] using arguments

theorem actual_zero_position_tick_preserves_complete_current_state_validity
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 0) (actual : MultiTargetCallback.tick cfg who before = some after) :
    MultiTargetInvariant.Valid cfg after := by
  obtain ⟨cell,value,_head,loaded,same⟩ := actual_zero_position_tick_observes_the_loaded_current_argument cfg who cap before after stored running position actual
  subst after
  have original := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  have inside := CellOwners.occupied_location_is_within_table before.cells cell value loaded
  exact root_preserving_current_control_progress_preserves_complete_validity cfg who cap (observedCap cap cell) (some cell) before
    valid stored (Or.inr running) rfl rfl rfl rfl rfl rfl (decide_eq_true inside)
    (actual_observed_capsule_has_its_complete_current_contract cfg who cap cell value before original running position loaded)

theorem every_valid_starting_capsule_has_a_successful_valid_actual_registration
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (starting : cap.mode = .starting) :
    ∃ after, MultiTargetCallback.start cfg who before = some after ∧ MultiTargetInvariant.Valid cfg after := by
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have flags := contract.2
  simp only [starting,Bool.and_eq_true] at flags
  have schedule := List.all_eq_true.mp valid.scheduler who (every_task_is_in_the_two_task_inventory who)
  simp only [stored,starting] at schedule
  have selected := of_decide_eq_true schedule
  let after := registered who cap before
  have actual : MultiTargetCallback.start cfg who before = some after := by
    simp only [MultiTargetCallback.start,stored,Bind.bind,Option.bind_some,starting,contract.1.1.1,
      flags.1.1,selected,decide_true,Bool.and_self,↓reduceIte,after,registered,registeredCap,
      stepped,MultiTargetCallback.setCapsule,setTask]
  exact ⟨after,actual,actual_registration_preserves_complete_current_state_validity cfg who before after valid actual⟩

theorem every_valid_running_zero_position_capsule_has_a_successful_valid_actual_observation
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 0) :
    ∃ after, MultiTargetCallback.tick cfg who before = some after ∧ MultiTargetInvariant.Valid cfg after := by
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have flags := contract.2
  simp only [running,Bool.and_eq_true] at flags
  have schedule := List.all_eq_true.mp valid.scheduler who (every_task_is_in_the_two_task_inventory who)
  simp only [stored,running] at schedule
  have selected := of_decide_eq_true schedule
  have associated := contract.1.1.1
  unfold MultiTargetCallback.associated at associated
  cases active : (before.rows cap.target).active with
  | none => rw [active] at associated; cases associated
  | some ticket =>
    simp only [active,Bool.and_eq_true] at associated
    have fields := of_decide_eq_true associated.1.1
    have shape := (of_decide_eq_true contract.1.2).2.2.2.2
    have arguments : cap.control.arguments = [ticket.argument] := by
      simpa only [position,show (0 : Nat) < 2 from by decide,↓reduceIte,fields.2.2.2.2.1,Option.toList_some] using shape
    let after := observed who cap ticket.argument before
    have actual : MultiTargetCallback.tick cfg who before = some after := by
      simp only [MultiTargetCallback.tick,stored,Bind.bind,Option.bind_some,running,contract.1.1.1,
        selected,decide_true,flags.1,flags.2,Bool.and_self,↓reduceIte,position,arguments,List.head?_cons,
        fields.2.2.2.2.2,after,observed,observedCap,stepped]
    exact ⟨after,actual,actual_zero_position_tick_preserves_complete_current_state_validity cfg who cap before after valid stored running position actual⟩

/-- Valid alone bounds observers but need not identify them with invocation.
The ACTUAL PC-0 instruction establishes that identity from its argument load. -/
theorem actual_zero_position_observation_identifies_its_invocation_scalar
    (cfg : Config) (who : Fin 2) (cap : Capsule) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some cap) (running : cap.mode = .running)
    (position : cap.control.next = 0) (actual : MultiTargetCallback.tick cfg who before = some after) :
    ∃ cell, cap.control.invocation = some cell ∧ cap.control.arguments = [cell] ∧
      CellOwners.lookup before.cells cell = some (.strong (cfg.handles cap.target)) ∧
      (after.tasks who).argumentObserver = some cell ∧
      (after.tasks who).callback = some (observedCap cap cell) := by
  obtain ⟨cell,value,head,_loaded,same⟩ := actual_zero_position_tick_observes_the_loaded_current_argument cfg who cap before after stored running position actual
  have contract := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid stored
  simp only [capsuleContract,Bool.and_eq_true] at contract
  have associated := contract.1.1.1
  unfold MultiTargetCallback.associated at associated
  cases active : (before.rows cap.target).active with
  | none => rw [active] at associated; cases associated
  | some ticket =>
    simp only [active,Bool.and_eq_true] at associated
    have fields := of_decide_eq_true associated.1.1
    have shape := (of_decide_eq_true contract.1.2).2.2.2.2
    have arguments : cap.control.arguments = [ticket.argument] := by
      simpa only [position,show (0 : Nat) < 2 from by decide,↓reduceIte,fields.2.2.2.2.1,Option.toList_some] using shape
    rw [arguments] at head
    simp only [List.head?_cons,Option.some.injEq] at head
    subst cell
    subst after
    refine ⟨ticket.argument,fields.2.2.2.2.1,arguments,fields.2.2.2.2.2,?_,?_⟩
    all_goals simp only [observed,stepped,setTask,↓reduceIte]

end PerlLocal.MultiTargetCurrentBody
