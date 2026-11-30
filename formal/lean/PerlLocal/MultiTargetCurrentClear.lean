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

end PerlLocal.MultiTargetCurrentClear
