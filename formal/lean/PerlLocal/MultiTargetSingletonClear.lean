import PerlLocal.MultiTargetSingletonEntry

/-! Argument-array release for the admitted default singleton callback.
Invocation ownership is independent and remains for the later finish step. -/
namespace PerlLocal.MultiTargetSingletonClear
open MultiTargetFinalization MultiTargetSingleton

/-- The default argument starts with two holders (invocation plus @_). Its
actual removal is nonfinal, so it neither loads nor redispatches the payload. -/
theorem default_argument_clear_commutes
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule) (argument : Nat)
    (stored : (before.tasks who).callback = some cap)
    (arguments : cap.control.arguments = [argument])
    (two : OwnershipCounters.get cfg.keys before.holders argument = 2) :
    (MultiTargetCallback.clearArguments cfg who 1 before).map (runtime cfg who) =
      MixedLifetimeFinalization.clearArguments (config cfg) 1 (runtime cfg who before) := by
  have released : OwnershipCounters.release cfg.keys before.holders argument =
      some (Views.put before.holders (cfg.keys.key argument) 1,false) := by
    simp only [OwnershipCounters.release,two]
  simp only [MultiTargetCallback.clearArguments,stored,Bind.bind,Option.bind_some,arguments]
  simp only [MultiTargetCallback.setCapsule,setTask,dropCell,CellArenaLaws.kernel,
    HolderDetach.release,released,Bind.bind,Option.bind_some,Bool.false_eq_true,↓reduceIte]
  simp only [runtime,MixedLifetimeFinalization.clearArguments,stored,Option.map_some,Option.getD_some,arguments,
    MixedLifetimeFinalization.dropCell,MixedLifetime.detach,config,memory,
    HolderDetach.release,released,Option.bind_some,↓reduceIte,Option.map_some]
  congr 3
  funext query
  by_cases same : query = who
  · subst query; simp only [↓reduceIte]; rfl
  · simp only [same,↓reduceIte]

/-- The default clear actually succeeds and leaves the invocation/control
fields in place. This supplies a result witness for opcode correspondence. -/
theorem default_clear_has_an_actual_result
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule) (argument : Nat)
    (stored : (before.tasks who).callback = some cap)
    (arguments : cap.control.arguments = [argument])
    (two : OwnershipCounters.get cfg.keys before.holders argument = 2) :
    MultiTargetCallback.clearArguments cfg who 1 before = some
      { MultiTargetCallback.setCapsule before who { cap with control := { cap.control with arguments := [] } } with
        holders := Views.put before.holders (cfg.keys.key argument) 1 } := by
  simp only [MultiTargetCallback.clearArguments,stored,Bind.bind,Option.bind_some,arguments,
    MultiTargetCallback.setCapsule,setTask,dropCell,CellArenaLaws.kernel,HolderDetach.release,
    OwnershipCounters.release,two,Option.bind_some,Bool.false_eq_true,↓reduceIte]

theorem association_exposes_the_actual_first_ticket
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule)
    (target : cap.target = .first)
    (associated : MultiTargetCallback.associated cfg before who cap = true) :
    ∃ ticket, (before.rows .first).active = some ticket ∧
      ticket.identity = cap.control.ticket ∧ cap.control.code = [.observe,.clear,.finish] ∧
      ticket.task = who ∧ cap.control.task = who ∧ cap.control.invocation = some ticket.argument ∧
      CellOwners.lookup before.cells ticket.argument = some (.strong (cfg.handles .first)) ∧
      cap.control.done = false := by
  unfold MultiTargetCallback.associated at associated
  rw [target] at associated
  cases present : (before.rows .first).active with
  | none => simp only [present] at associated; cases associated
  | some ticket =>
      simp only [present] at associated
      have first := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp associated).1
      have checked := of_decide_eq_true first.1
      refine ⟨ticket,rfl,checked.1,checked.2.1,checked.2.2.1,checked.2.2.2.1,
        checked.2.2.2.2.1,checked.2.2.2.2.2,?_⟩
      simpa only [Bool.not_eq_true'] using ((Bool.and_eq_true _ _).mp associated).2

theorem default_clear_opcode_commutes
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule) (argument : Nat)
    (stored : (before.tasks who).callback = some cap)
    (target : cap.target = .first) (mode : cap.mode = .running)
    (associated : MultiTargetCallback.associated cfg before who cap = true)
    (registered : cap.control.awaitingStart = false) (selected : before.selected = who)
    (position : cap.control.next = 1) (unpaused : cap.control.paused = false)
    (arguments : cap.control.arguments = [argument])
    (two : OwnershipCounters.get cfg.keys before.holders argument = 2) :
    (MultiTargetCallback.tick cfg who before).bind (cursor cfg who) =
      (cursor cfg who before).bind (MixedLifetimeCallbackCursor.tick (config cfg)) := by
  obtain ⟨ticket,active,identity,code,owner,controlTask,invocation,_loaded,unfinished⟩ :=
    association_exposes_the_actual_first_ticket cfg who before cap target associated
  have cleared := default_clear_has_an_actual_result cfg who before cap argument stored arguments two
  have oldCleared := default_argument_clear_commutes cfg who before cap argument stored arguments two
  rw [cleared] at oldCleared
  have projectedSelected : (memory cfg before).selected = who := selected
  simp only [MultiTargetCallback.tick,stored,mode,associated,selected,decide_true,
    registered,unpaused,Bool.not_false,Bool.true_and,↓reduceIte,position,arguments,List.length_cons,List.length_nil,Bind.bind,Option.bind_some]
  rw [cleared]
  simp only [cursor,MultiTargetCallback.setCapsule,setTask,↓reduceIte,Option.map_some,Bind.bind,Option.bind_some]
  simp only [MixedLifetimeCallbackCursor.tick,runtime,stored,Option.map_some,Option.getD_some,
    registered,unpaused,unfinished,Bool.false_eq_true,or_self,↓reduceIte,
    active,Bind.bind,Option.bind_some,identity,controlTask,owner,projectedSelected,
    ↓reduceIte,code,position,ArrayLocal.getAt,MixedLifetimeCallbackCursor.execute,and_self,arguments,List.length_cons,List.length_nil]
  simp only [runtime,stored,Option.map_some,Option.getD_some,active,arguments,registered] at oldCleared
  rw [← oldCleared]
  simp only [Option.map_some,Option.bind_some,runtime,MultiTargetCallback.setCapsule,setTask,
    ↓reduceIte,Option.map_some,Option.getD_some,registered,code,position,controlTask,unpaused,unfinished,memory,weakAlive,active,MixedLifetimeCallbackCursor.Instruction.isFinish]
  congr 4
  funext query
  by_cases same : query = who
  · subst query; simp only [↓reduceIte]; rfl
  · simp only [same,↓reduceIte]

end PerlLocal.MultiTargetSingletonClear
