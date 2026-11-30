import PerlLocal.MultiTargetCallback

/-! Proof-only singleton projection of the new shared representation. Structural
contexts become retained scalar holdings, not native private target views.
No projected heap is used operationally. Callback correspondence is restricted
to the first target and guest returns; a singleton has no second target. -/
namespace PerlLocal.MultiTargetSingleton
open MultiTargetFinalization

/-- Remove the target-key bit without rebuilding counters from a census. -/
def firstOwners : OwnershipCounters.Table → OwnershipCounters.Table
  | .empty => .empty
  | .node _ first _ => first

def config (cfg : Config) : MixedLifetime.Config := {
  keys := cfg.keys,target := cfg.handles .first,observedIndex := 0 }

/-- Outer frames/queues are scalar holders, not native child-object frames. -/
def task (source : MultiTargetFinalization.Task) : MixedLifetime.Task := {
  binding := source.binding,captured := source.context.roots }

def memory (cfg : Config) (before : State) : MixedLifetime.State 2 := {
  cells := before.cells,holders := before.holders,objects := firstOwners before.owners
  registry := weakAlive cfg before,canonical := (before.rows .first).canonical
  tasks := fun who => task (before.tasks who),selected := before.selected,events := before.events }

def runtime (cfg : Config) (who : Fin 2) (before : State) : MixedLifetimeFinalization.Runtime 2 := {
  memory := memory cfg before,active := (before.rows .first).active,nextTicket := before.nextTicket
  readonly := before.readonly,dispatched := before.dispatched
  weakArgument := (before.tasks who).argumentObserver
  invocation := ((before.tasks who).callback.map fun cap => cap.control.invocation).getD none
  arguments := ((before.tasks who).callback.map fun cap => cap.control.arguments).getD []
  argumentFrames := ((before.tasks who).callback.map fun cap => cap.control.argumentFrames).getD []
  awaitingStart := ((before.tasks who).callback.map fun cap => cap.control.awaitingStart).getD false
  waiting := ((before.tasks who).callback.map fun cap => cap.control.waiting).getD none }

def cursor (cfg : Config) (who : Fin 2) (before : State) : Option (MixedLifetimeCallbackCursor.Cursor 2) :=
  (before.tasks who).callback.map fun cap => {
    runtime := runtime cfg who before,code := cap.control.code,next := cap.control.next
    ticket := cap.control.ticket,task := cap.control.task,paused := cap.control.paused,done := cap.control.done }

theorem owner_projection_preserves_the_actual_first_count (owners : OwnershipCounters.Table) :
    OwnershipCounters.get TargetLifetime.encoding (firstOwners owners) () =
      OwnershipCounters.get targetKeys owners .first := by
  cases owners <;> rfl

theorem owner_acquire_commutes_with_singleton_projection (owners : OwnershipCounters.Table) :
    firstOwners (OwnershipCounters.acquire targetKeys owners .first) =
      OwnershipCounters.acquire TargetLifetime.encoding (firstOwners owners) () := by
  cases owners <;> rfl

theorem compact_keeps_the_first_subtree (value : Option Nat) (first second : OwnershipCounters.Table) :
    firstOwners (Views.compact value first second) = first := by
  cases value <;> cases first <;> cases second <;> rfl

theorem owner_release_commutes_with_singleton_projection (owners : OwnershipCounters.Table) :
    (OwnershipCounters.release targetKeys owners .first).map (fun result => (firstOwners result.1,result.2)) =
      OwnershipCounters.release TargetLifetime.encoding (firstOwners owners) () := by
  cases owners with
  | empty => rfl
  | node value first second =>
      simp only [OwnershipCounters.release,← owner_projection_preserves_the_actual_first_count,firstOwners]
      cases count : OwnershipCounters.get TargetLifetime.encoding first () with
      | zero => simp only [count,Option.map_none]
      | succ rest => cases rest with
        | zero =>
            simp only [count,Option.map_some,targetKeys,TargetLifetime.encoding,Views.erase]
            change some (firstOwners (Views.compact value (Views.erase first []) second), true) = _
            rw [compact_keeps_the_first_subtree]
        | succ rest => simp only [count,Option.map_some]; rfl

theorem projected_task_roots_keep_every_actual_outer_holder (source : MultiTargetFinalization.Task) :
    (task source).roots = source.binding :: source.context.roots := rfl

theorem projected_runtime_keeps_current_scalar_storage_and_observer
    (cfg : Config) (who : Fin 2) (before : State) :
    (runtime cfg who before).memory.cells = before.cells ∧
    (runtime cfg who before).memory.holders = before.holders ∧
    (runtime cfg who before).weakArgument = (before.tasks who).argumentObserver ∧
    MixedLifetimeFinalization.weakArgumentAlive (runtime cfg who before) = observedArgumentAlive before who :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem scalar_detach_commutes_including_failures (cfg : Config) (cell : Nat) (before : State) :
    MixedLifetime.detach (config cfg) cell (memory cfg before) =
      (CellArenaLaws.kernel cfg.keys before.holders cell before.cells).map (fun detached =>
        (memory cfg { before with cells := detached.storage,holders := detached.holders },detached.detached)) := rfl

/-- Real plain-child retirement commutes, including zero-holder/missing-cell
failures and rejection of a detached strong value. No endpoint premise. -/
theorem plain_child_release_commutes_including_failures
    (cfg : Config) (children : List Nat) (before : State) :
    (MultiTargetCallback.releasePlainMany cfg children before).map (memory cfg) =
      MixedLifetime.releasePlainMany (config cfg) children (memory cfg before) := by
  induction children generalizing before with
  | nil => rfl
  | cons cell rest ih =>
      simp only [MultiTargetCallback.releasePlainMany,MixedLifetime.releasePlainMany,
        MixedLifetime.releasePlainCell,scalar_detach_commutes_including_failures]
      cases released : CellArenaLaws.kernel cfg.keys before.holders cell before.cells with
      | none => rfl
      | some detached =>
          cases payload : detached.detached with
          | none =>
              simpa only [Bind.bind,Option.bind_some,Option.map_some,payload] using
                (ih { before with cells := detached.storage,holders := detached.holders })
          | some value => cases value <;>
              simp only [Bind.bind,Option.bind_some,Option.map_some,payload,Option.map_none,Option.bind_none] <;>
              first | exact ih _ | rfl

theorem changing_only_the_capsule_preserves_projected_memory
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule) :
    memory cfg (MultiTargetCallback.setCapsule before who cap) = memory cfg before := by
  unfold memory MultiTargetCallback.setCapsule setTask
  congr 1
  funext query
  by_cases same : query = who
  · subst query; simp only [↓reduceIte]; rfl
  · simp only [same,↓reduceIte]

/-- Successful public registration corresponds to actual old cursor start.
The association and starting-mode premises are operational preconditions,
not an assumption about either resulting cursor. -/
theorem callback_registration_commutes
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule)
    (stored : (before.tasks who).callback = some cap)
    (target : cap.target = .first) (mode : cap.mode = .starting)
    (associated : MultiTargetCallback.associated cfg before who cap = true)
    (awaiting : cap.control.awaitingStart = true) (selected : before.selected = who)
    (position : cap.control.next = 0) (unpaused : cap.control.paused = false) (unfinished : cap.control.done = false) :
    (MultiTargetCallback.start cfg who before).bind (cursor cfg who) =
      MixedLifetimeCallbackCursor.start (runtime cfg who before) cap.control.code := by
  have active : ∃ ticket, (before.rows .first).active = some ticket ∧ ticket.task = who ∧ ticket.identity = cap.control.ticket ∧ cap.control.task = who := by
    unfold MultiTargetCallback.associated at associated
    rw [target] at associated
    cases present : (before.rows .first).active with
    | none => simp only [present] at associated; cases associated
    | some ticket =>
        simp only [present] at associated
        have first := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp associated).1
        have checked := of_decide_eq_true first.1
        exact ⟨ticket,rfl,checked.2.2.1,checked.1,checked.2.2.2.1⟩
  obtain ⟨ticket,active,owner,identity,controlTask⟩ := active
  simp only [MultiTargetCallback.start,stored,mode,associated,awaiting,selected,
    decide_true,Bool.true_and,↓reduceIte,Bind.bind,Option.bind_some]
  have projected := changing_only_the_capsule_preserves_projected_memory cfg who before
    { cap with mode := .running,control := { cap.control with awaitingStart := false } }
  simp only [cursor,MultiTargetCallback.setCapsule,setTask,↓reduceIte,Option.map_some]
  change some ({
    runtime := runtime cfg who (MultiTargetCallback.setCapsule before who
      { cap with mode := .running,control := { cap.control with awaitingStart := false } }),
    code := cap.control.code,next := cap.control.next,ticket := cap.control.ticket,
    task := cap.control.task,paused := cap.control.paused,done := cap.control.done } : MixedLifetimeCallbackCursor.Cursor 2) = _
  have projectedSelected : (memory cfg before).selected = who := selected
  simp only [runtime]
  rw [projected]
  simp only [projectedSelected,MixedLifetimeCallbackCursor.start,stored,Option.map_some,
    Option.getD_some,awaiting,↓reduceIte,active,Bind.bind,Option.bind_some,selected,owner,
    MultiTargetCallback.setCapsule,setTask,↓reduceIte,position,unpaused,unfinished,identity,controlTask]

/-- The fixed entry tape records a text label, not generic object display.
This equation includes live weak heads, which also yield undef in Native. -/
theorem entry_observation_agrees_for_every_canonical_payload
    (cfg : Config) (before : State) (who : Fin 2) :
    ((((before.rows .first).canonical.bind (fun children => children.head?.bind (CellOwners.lookup before.cells))).bind
      (fun value => match value with | .text text => some text | _ => none)).map WeakSlots.Observed.text).getD .undef =
    ((MixedLifetime.readArray (memory cfg before) who 0).map WeakSlots.Observed.text).getD .undef := by
  cases shape : (before.rows .first).canonical with
  | none => simp only [Bind.bind,shape,MixedLifetime.readArray,MixedLifetime.shape,memory,task,Option.bind_none,Option.map_none,Option.getD_none]
  | some children => cases children with
    | nil => simp only [shape,MixedLifetime.readArray,MixedLifetime.shape,memory,task,ArrayLocal.getAt,List.head?,Bind.bind,Option.bind_some,Option.bind_none,Option.map_none,Option.getD_none]
    | cons cell rest =>
        cases loaded : CellOwners.lookup before.cells cell with
        | none => simp only [shape,loaded,MixedLifetime.readArray,MixedLifetime.shape,memory,task,ArrayLocal.getAt,List.head?,Bind.bind,Option.bind_some,Option.bind_none,Option.map_none,Option.getD_none]
        | some value => cases value <;> simp only [shape,loaded,MixedLifetime.readArray,MixedLifetime.shape,memory,task,ArrayLocal.getAt,List.head?,Bind.bind,Option.bind_some,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some]

theorem updating_capsule_and_nonowning_observer_preserves_projected_memory
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule) (observer : Option Nat) :
    memory cfg (setTask before who { before.tasks who with callback := some cap,argumentObserver := observer }) = memory cfg before := by
  unfold memory setTask
  congr 1
  funext query
  by_cases same : query = who
  · subst query; simp only [↓reduceIte]; rfl
  · simp only [same,↓reduceIte]

theorem callback_observe_commutes_including_missing_argument_failure
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule)
    (stored : (before.tasks who).callback = some cap)
    (target : cap.target = .first) (mode : cap.mode = .running)
    (associated : MultiTargetCallback.associated cfg before who cap = true)
    (registered : cap.control.awaitingStart = false) (selected : before.selected = who)
    (position : cap.control.next = 0) (unpaused : cap.control.paused = false)
    (code : cap.control.code = [.observe,.clear,.finish]) :
    (MultiTargetCallback.tick cfg who before).bind (cursor cfg who) =
      (cursor cfg who before).bind (MixedLifetimeCallbackCursor.tick (config cfg)) := by
  have active : ∃ ticket, (before.rows .first).active = some ticket ∧ ticket.task = who ∧
      ticket.identity = cap.control.ticket ∧ cap.control.task = who ∧ cap.control.done = false := by
    unfold MultiTargetCallback.associated at associated
    rw [target] at associated
    cases present : (before.rows .first).active with
    | none => simp only [present] at associated; cases associated
    | some ticket =>
        simp only [present] at associated
        have first := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp associated).1
        have checked := of_decide_eq_true first.1
        exact ⟨ticket,rfl,checked.2.2.1,checked.1,checked.2.2.2.1,
          by simpa only [Bool.not_eq_true'] using ((Bool.and_eq_true _ _).mp associated).2⟩
  obtain ⟨ticket,active,owner,identity,controlTask,unfinished⟩ := active
  have projectedSelected : (memory cfg before).selected = who := selected
  have projectedCells : (memory cfg before).cells = before.cells := rfl
  simp only [MultiTargetCallback.tick,stored,mode,associated,selected,decide_true,
    registered,unpaused,Bool.not_false,Bool.true_and,↓reduceIte,position,
    cursor,Option.map_some,Bind.bind,Option.bind_some]
  simp only [MixedLifetimeCallbackCursor.tick,runtime,stored,Option.map_some,Option.getD_some,
    registered,unpaused,unfinished,Bool.false_eq_true,or_self,↓reduceIte,
    active,Bind.bind,Option.bind_some,identity,controlTask,owner,projectedSelected,
    ↓reduceIte,code,position,ArrayLocal.getAt,MixedLifetimeCallbackCursor.execute,
    MixedLifetimeFinalization.observeArgument,and_self,projectedCells]
  cases arguments : cap.control.arguments with
  | nil => simp only [arguments,List.head?,Bind.bind,Option.bind_none]; rfl
  | cons cell rest =>
      simp only [arguments,List.head?,Bind.bind,Option.bind_some,ArrayLocal.getAt]
      cases loaded : CellOwners.lookup before.cells cell with
      | none => simp only [loaded,Option.bind_none]
      | some value =>
          simp only [loaded,Option.bind_some]
          simp only [cursor,runtime,setTask,↓reduceIte,Option.map_some,Option.getD_some,
            registered,arguments,code,position,controlTask,unpaused,unfinished,config,memory,
            MixedLifetimeCallbackCursor.Instruction.isFinish,active,weakAlive]
          congr 4
          funext query
          by_cases same : query = who
          · subst query; simp only [↓reduceIte]; rfl
          · simp only [same,↓reduceIte]

/-- Actual incoming target ownership and fresh scalar allocation commute with
the projection, including a dead-target refusal. -/
theorem fresh_first_target_commutes_including_dead_target_failure (cfg : Config) (before : State) :
    (fresh cfg (.strong (cfg.handles .first)) before).map (memory cfg) =
      MixedLifetime.fresh (config cfg) (.strong (cfg.handles .first)) (memory cfg before) := by
  simp only [fresh,acquireValue,admitted_full_handles_resolve_to_their_own_target_rows,
    Bind.bind,Option.bind_some,MixedLifetime.fresh,MixedLifetime.acquireValue,config]
  have registry : (memory cfg before).registry (cfg.handles .first) = (before.rows .first).live := by
    simp only [memory,weakAlive,admitted_full_handles_resolve_to_their_own_target_rows]
  simp only [registry,eq_self,true_and]
  cases alive : (before.rows .first).live with
  | false => simp only [Bool.false_eq_true,↓reduceIte,Option.bind_none,Option.map_none]
  | true =>
      simp only [↓reduceIte,Option.map_some,Option.bind_some,memory,
        owner_acquire_commutes_with_singleton_projection]
      rfl

end PerlLocal.MultiTargetSingleton
