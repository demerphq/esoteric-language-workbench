import PerlLocal.MultiTargetSingletonClear

/-! Terminal return correspondence for the default singleton fragment.
The new capsule is consumed; the old runtime keeps a terminal cursor shell. -/
namespace PerlLocal.MultiTargetSingletonFinish
open MultiTargetFinalization MultiTargetSingleton MultiTargetSingletonClear

theorem first_owner_update_commutes (owners : OwnershipCounters.Table) (count : Nat) :
    firstOwners (Views.put owners (targetKeys.key .first) count) =
      Views.put (firstOwners owners) (TargetLifetime.encoding.key ()) count := by
  cases owners <;> rfl

/-- A surviving owner is tested AFTER the actual invocation release. No private
retirement, argument locals or peer continuation is silently discarded. -/
theorem surviving_owner_finish_commutes
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule) (survivors : Nat)
    (stored : (before.tasks who).callback = some cap)
    (target : cap.target = .first) (mode : cap.mode = .running)
    (associated : MultiTargetCallback.associated cfg before who cap = true)
    (registered : cap.control.awaitingStart = false) (selected : before.selected = who)
    (position : cap.control.next = 2) (unpaused : cap.control.paused = false)
    (arguments : cap.control.arguments = []) (frames : cap.control.argumentFrames = [])
    (waiting : cap.control.waiting = none) (site : cap.returnTo = .guest)
    (peer : (before.tasks who).peerWork = none)
    (one : ∀ cell, cap.control.invocation = some cell → OwnershipCounters.get cfg.keys before.holders cell = 1)
    (owners : OwnershipCounters.get targetKeys before.owners .first = survivors+2)
    (noPrivate : ∀ ticket, (before.rows .first).active = some ticket → ticket.continuation = none) :
    (MultiTargetCallback.finish cfg who before).map (fun after =>
      (runtime cfg who after,after.returned,(after.tasks who).callback.isNone,(after.tasks who).argumentObserver)) =
      (MixedLifetimeFinalization.returnWithArgumentUnwind (config cfg) (runtime cfg who before)).map (fun after =>
        (after,before.returned ++ [(.first,cap.control.ticket,who)],true,(before.tasks who).argumentObserver)) := by
  obtain ⟨ticket,active,identity,code,owner,controlTask,invocation,loaded,unfinished⟩ :=
    association_exposes_the_actual_first_ticket cfg who before cap target associated
  have argumentCount := one ticket.argument invocation
  have scalarRelease : OwnershipCounters.release cfg.keys before.holders ticket.argument =
      some (Views.erase before.holders (cfg.keys.key ticket.argument),true) := by
    simp only [OwnershipCounters.release,argumentCount]
  have objectRelease : OwnershipCounters.release targetKeys before.owners .first =
      some (Views.put before.owners (targetKeys.key .first) (survivors+1),false) := by
    simp only [OwnershipCounters.release,owners]
  have nativeRelease := owner_release_commutes_with_singleton_projection before.owners
  simp only [objectRelease,Option.map_some,first_owner_update_commutes] at nativeRelease
  have continuation := noPrivate ticket active
  simp only [MultiTargetCallback.finish,stored,associated,selected,position,arguments,
    frames,waiting,registered,unpaused,mode,invocation,site,target,decide_true,
    Bool.not_false,Bool.true_and,↓reduceIte,and_self,Bind.bind,Option.bind_some]
  simp only [MultiTargetCallback.setCapsule,setTask,dropCell,CellArenaLaws.kernel,
    HolderDetach.release,scalarRelease,loaded,↓reduceIte,Option.map_some,Option.bind_some,
    dispatch,ReferentDispatch.release,admitted_full_handles_resolve_to_their_own_target_rows,
    objectRelease,active,Option.isSome_some,Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind_some]
  simp only [OwnershipCounters.get,Views.get_put_here,Option.getD_some,Nat.add_eq_zero_iff,
    Nat.one_ne_zero,and_false,↓reduceIte,MultiTargetCallback.completeReturn,setRow,setTask,
    target,peer,Option.isSome_none,Bool.false_or,Option.isNone_none,↓reduceIte,Option.map_some,
    runtime,Option.map_none,Option.getD_none]
  simp only [MixedLifetimeFinalization.returnWithArgumentUnwind,MixedLifetimeFinalization.unwindArgumentLocals,
    runtime,stored,Option.map_some,Option.getD_some,frames,↓reduceIte,Option.bind_some,
    MixedLifetimeFinalization.returnFromCallback,active,arguments,MixedLifetimeFinalization.clearArguments,
    invocation,↓reduceIte,MixedLifetimeFinalization.dropCell,MixedLifetime.detach,config,memory,
    HolderDetach.release,scalarRelease,loaded,Option.map_some,Option.bind_some,
    MixedLifetimeFinalization.dispatch,↓reduceIte,← nativeRelease,Option.bind_some,Option.isSome_some,
    MixedLifetimeFinalization.completeEpisode,OwnershipCounters.get,Views.get_put_here,Option.getD_some,
    Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte,MixedLifetimeFinalization.finishPrivate,
    continuation,↓reduceIte,Bind.bind,Option.bind_some,registered,waiting,List.length_nil,
    ne_eq,eq_self,not_true_eq_false,false_or,and_self]
  simp only [Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind_some,Option.map_some,
    OwnershipCounters.get,Views.get_put_here,Option.getD_some,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
    MultiTargetCallback.completeReturn,setRow,setTask,Option.isSome_none,Bool.false_or,
    peer,site,target,Option.isNone_none,runtime,Option.map_none,Option.getD_none,
    active,registered,waiting,continuation,MixedLifetimeFinalization.finishPrivate]
  simp only [memory,first_owner_update_commutes,↓reduceIte]
  congr 4
  · funext handle
    unfold weakAlive
    cases resolved : MultiTargetFinalization.resolve cfg handle with
    | none => rfl
    | some target => cases target <;> simp only [reduceCtorEq,↓reduceIte]
  · funext query
    by_cases same : query = who
    · subst query; simp only [↓reduceIte]; rfl
    · simp only [same,↓reduceIte]

/-- Plain retirement can change only scalar storage and holder counts. This
frames actual task capsules, pending work, observers and episode history. -/
theorem plain_release_preserves_all_nonstorage_state
    (cfg : Config) (children : List Nat) (before after : State)
    (completed : MultiTargetCallback.releasePlainMany cfg children before = some after) :
    ∃ cells holders, after = { before with cells,holders } := by
  induction children generalizing before with
  | nil => cases completed; exact ⟨_,_,rfl⟩
  | cons cell rest ih =>
      simp only [MultiTargetCallback.releasePlainMany,Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨detached,_detached,completed⟩ := completed
      cases outgoing : detached.detached with
      | none =>
          simp only [outgoing] at completed
          obtain ⟨cells,holders,same⟩ := ih _ completed
          exact ⟨cells,holders,same⟩
      | some value =>
          cases value <;> simp only [outgoing] at completed
          all_goals first | cases completed | skip
          all_goals
            obtain ⟨cells,holders,same⟩ := ih _ completed
            exact ⟨cells,holders,same⟩

/-- Plain cleanup does not read or write weak liveness. Retiring a registry
before or after that cleanup therefore gives the same actual result/failure. -/
theorem reference_plain_release_commutes_with_registry_update
    (cfg : MixedLifetime.Config) (children : List Nat) (before : MixedLifetime.State size)
    (registry : WeakSlots.Registry) :
    (MixedLifetime.releasePlainMany cfg children before).map (fun after => { after with registry }) =
      MixedLifetime.releasePlainMany cfg children { before with registry } := by
  induction children generalizing before with
  | nil => rfl
  | cons cell rest ih =>
      simp only [MixedLifetime.releasePlainMany,MixedLifetime.releasePlainCell,MixedLifetime.detach]
      cases detached : HolderDetach.release cfg.keys before.holders cell before.cells CellOwners.lookup
          (fun cells location => cells.set location none) with
      | none => rfl
      | some result =>
          cases outgoing : result.detached with
          | none => simpa only [Option.map_some,Bind.bind,Option.bind_some,outgoing] using
              (ih { before with cells := result.storage,holders := result.holders })
          | some value => cases value <;>
              simp only [Option.map_some,Bind.bind,Option.bind_some,outgoing,Option.bind_none,Option.map_none] <;>
              first | exact ih _ | rfl

theorem retiring_first_row_is_exact_registry_retirement (cfg : Config) (before : State) :
    weakAlive cfg (setRow before .first { live := false,canonical := none }) =
      WeakSlots.retire (weakAlive cfg before) (cfg.handles .first) := by
  funext handle
  unfold weakAlive WeakSlots.retire setRow MultiTargetFinalization.resolve
  by_cases first : handle = cfg.handles .first
  · simp only [first,↓reduceIte]
  · simp only [first,↓reduceIte]
    by_cases second : handle = cfg.handles .second
    · simp only [second,reduceCtorEq,↓reduceIte]
    · simp only [second,↓reduceIte]

theorem projected_task_control_update_keeps_all_outer_holdings
    (tasks : Fin 2 → MultiTargetFinalization.Task) (who : Fin 2)
    (observer : Option Nat) (callback : Option Capsule) (peer : Option PeerWork) :
    (fun query => task (if query = who then
      { tasks who with argumentObserver := observer,callback,peerWork := peer } else tasks query)) =
      (fun query => task (tasks query)) := by
  funext query
  by_cases same : query = who
  · subst query; simp only [↓reduceIte]; rfl
  · simp only [same,↓reduceIte]

/-- A zero owner count is tested AFTER the actual invocation release. No private
retirement, argument locals or peer continuation is silently discarded. -/
theorem zero_owner_finish_commutes
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule)
    (stored : (before.tasks who).callback = some cap)
    (target : cap.target = .first) (mode : cap.mode = .running)
    (associated : MultiTargetCallback.associated cfg before who cap = true)
    (registered : cap.control.awaitingStart = false) (selected : before.selected = who)
    (position : cap.control.next = 2) (unpaused : cap.control.paused = false)
    (arguments : cap.control.arguments = []) (frames : cap.control.argumentFrames = [])
    (waiting : cap.control.waiting = none) (site : cap.returnTo = .guest)
    (peer : (before.tasks who).peerWork = none)
    (one : ∀ cell, cap.control.invocation = some cell → OwnershipCounters.get cfg.keys before.holders cell = 1)
    (owners : OwnershipCounters.get targetKeys before.owners .first = 1)
    (noPrivate : ∀ ticket, (before.rows .first).active = some ticket → ticket.continuation = none) :
    (MultiTargetCallback.finish cfg who before).map (fun after =>
      (runtime cfg who after,after.returned,(after.tasks who).callback.isNone,(after.tasks who).argumentObserver)) =
      (MixedLifetimeFinalization.returnWithArgumentUnwind (config cfg) (runtime cfg who before)).map (fun after =>
        (after,before.returned ++ [(.first,cap.control.ticket,who)],true,(before.tasks who).argumentObserver)) := by
  obtain ⟨ticket,active,identity,code,owner,controlTask,invocation,loaded,unfinished⟩ :=
    association_exposes_the_actual_first_ticket cfg who before cap target associated
  have argumentCount := one ticket.argument invocation
  have scalarRelease : OwnershipCounters.release cfg.keys before.holders ticket.argument =
      some (Views.erase before.holders (cfg.keys.key ticket.argument),true) := by
    simp only [OwnershipCounters.release,argumentCount]
  have objectRelease : OwnershipCounters.release targetKeys before.owners .first =
      some (Views.erase before.owners (targetKeys.key .first),true) := by
    simp only [OwnershipCounters.release,owners]
  have nativeRelease := owner_release_commutes_with_singleton_projection before.owners
  simp only [objectRelease,Option.map_some] at nativeRelease
  have continuation := noPrivate ticket active
  simp only [MultiTargetCallback.finish,stored,associated,selected,position,arguments,
    frames,waiting,registered,unpaused,mode,invocation,site,target,decide_true,
    Bool.not_false,Bool.true_and,↓reduceIte,and_self,Bind.bind,Option.bind_some]
  simp only [MultiTargetCallback.setCapsule,setTask,dropCell,CellArenaLaws.kernel,
    HolderDetach.release,scalarRelease,loaded,↓reduceIte,Option.map_some,Option.bind_some,
    dispatch,ReferentDispatch.release,admitted_full_handles_resolve_to_their_own_target_rows,
    objectRelease,active,Option.isSome_some,Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind_some]
  simp only [OwnershipCounters.get,Views.get_put_here,Views.erased_key_falls_through,Option.getD_none,Option.getD_some,Nat.add_eq_zero_iff,
    Nat.one_ne_zero,and_false,↓reduceIte,MultiTargetCallback.completeReturn,setRow,setTask,
    target,peer,Option.isSome_none,Bool.false_or,Option.isNone_none,↓reduceIte,Option.map_some,
    runtime,Option.map_none,Option.getD_none]
  simp only [MixedLifetimeFinalization.returnWithArgumentUnwind,MixedLifetimeFinalization.unwindArgumentLocals,
    runtime,stored,Option.map_some,Option.getD_some,frames,↓reduceIte,Option.bind_some,
    MixedLifetimeFinalization.returnFromCallback,active,arguments,MixedLifetimeFinalization.clearArguments,
    invocation,↓reduceIte,MixedLifetimeFinalization.dropCell,MixedLifetime.detach,config,memory,
    HolderDetach.release,scalarRelease,loaded,Option.map_some,Option.bind_some,
    MixedLifetimeFinalization.dispatch,↓reduceIte,← nativeRelease,Option.bind_some,Option.isSome_some,
    MixedLifetimeFinalization.completeEpisode,OwnershipCounters.get,Views.get_put_here,Views.erased_key_falls_through,Option.getD_none,Option.getD_some,
    Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte,MixedLifetimeFinalization.finishPrivate,
    continuation,↓reduceIte,Bind.bind,Option.bind_some,registered,waiting,List.length_nil,
    ne_eq,eq_self,not_true_eq_false,false_or,and_self]
  simp only [Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind_some,Option.map_some,
    OwnershipCounters.get,Views.get_put_here,Views.erased_key_falls_through,Option.getD_none,Option.getD_some,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
    MultiTargetCallback.completeReturn,setRow,setTask,Option.isSome_none,Bool.false_or,
    peer,site,target,Option.isNone_none,runtime,Option.map_none,Option.getD_none,
    active,registered,waiting,continuation,MixedLifetimeFinalization.finishPrivate]
  have nativeZero : (Views.get (firstOwners (Views.erase before.owners (targetKeys.key .first)))
      (TargetLifetime.encoding.key ())).getD 0 = 0 := by
    change OwnershipCounters.get TargetLifetime.encoding (firstOwners (Views.erase before.owners (targetKeys.key .first))) () = 0
    rw [owner_projection_preserves_the_actual_first_count]
    simp only [OwnershipCounters.get,Views.erased_key_falls_through,Option.getD_none]
  simp only [nativeZero,↓reduceIte]
  cases canonical : (before.rows .first).canonical with
  | none => rfl
  | some children =>
      simp only [Option.bind_some]
      generalize cleanup : MultiTargetCallback.releasePlainMany cfg children _ = pending
      have projected := congrArg (fun result => result.map (memory cfg)) cleanup
      rw [plain_child_release_commutes_including_failures] at projected
      have retiredProjection := congrArg
        (fun result => result.map (fun mem => { mem with registry := WeakSlots.retire (weakAlive cfg before) (cfg.handles .first) })) projected
      rw [reference_plain_release_commutes_with_registry_update] at retiredProjection
      simp only [config,memory,↓reduceIte,projected_task_control_update_keeps_all_outer_holdings] at retiredProjection
      rw [retiredProjection]
      cases result : pending with
      | none => rfl
      | some after =>
          have actual := cleanup
          rw [result] at actual
          obtain ⟨cells,holders,same⟩ := plain_release_preserves_all_nonstorage_state cfg children _ after actual
          subst after
          simp only [setTask,runtime,memory,Option.map_some,Option.bind_some,↓reduceIte,
            peer,Option.isNone_none,Option.map_none,Option.getD_none]
          congr 4
          · funext handle
            unfold weakAlive WeakSlots.retire MultiTargetFinalization.resolve
            by_cases first : handle = cfg.handles .first
            · simp only [first,↓reduceIte]
            · simp only [first,↓reduceIte]
              by_cases second : handle = cfg.handles .second
              · simp only [second,reduceCtorEq,↓reduceIte]
              · simp only [second,↓reduceIte]
          · funext query
            by_cases same : query = who
            · subst query; simp only [↓reduceIte]; rfl
            · simp only [same,↓reduceIte]


/-- The complete admitted finish relation includes the actual return record,
consumed capsule and durable observer, not just projected heap equality. -/
theorem default_finish_correspondence
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule)
    (stored : (before.tasks who).callback = some cap)
    (target : cap.target = .first) (mode : cap.mode = .running)
    (associated : MultiTargetCallback.associated cfg before who cap = true)
    (registered : cap.control.awaitingStart = false) (selected : before.selected = who)
    (position : cap.control.next = 2) (unpaused : cap.control.paused = false)
    (arguments : cap.control.arguments = []) (frames : cap.control.argumentFrames = [])
    (waiting : cap.control.waiting = none) (site : cap.returnTo = .guest)
    (peer : (before.tasks who).peerWork = none)
    (one : ∀ cell, cap.control.invocation = some cell → OwnershipCounters.get cfg.keys before.holders cell = 1)
    (positive : 0 < OwnershipCounters.get targetKeys before.owners .first)
    (noPrivate : ∀ ticket, (before.rows .first).active = some ticket → ticket.continuation = none) :
    (MultiTargetCallback.finish cfg who before).map (fun after =>
      (runtime cfg who after,after.returned,(after.tasks who).callback.isNone,(after.tasks who).argumentObserver)) =
      (MixedLifetimeFinalization.returnWithArgumentUnwind (config cfg) (runtime cfg who before)).map (fun after =>
        (after,before.returned ++ [(.first,cap.control.ticket,who)],true,(before.tasks who).argumentObserver)) := by
  cases count : OwnershipCounters.get targetKeys before.owners .first with
  | zero => rw [count] at positive; cases positive
  | succ rest => cases rest with
    | zero =>
        exact zero_owner_finish_commutes cfg who before cap stored target mode associated registered selected
          position unpaused arguments frames waiting site peer one count noPrivate
    | succ survivors =>
        exact surviving_owner_finish_commutes cfg who before cap survivors stored target mode associated
          registered selected position unpaused arguments frames waiting site peer one count noPrivate

/-- A proof-only terminal shell relates the old retained cursor to the new
consumed slot. The returned-state relation independently checks that slot empty. -/
def terminalCursor (cfg : Config) (who : Fin 2) (cap : Capsule) (after : State) : MixedLifetimeCallbackCursor.Cursor 2 := {
  runtime := { runtime cfg who after with awaitingStart := false }
  code := cap.control.code
  next := cap.control.next+1
  ticket := cap.control.ticket
  task := cap.control.task
  paused := cap.control.paused
  done := true }

theorem default_finish_opcode_commutes_and_records_actual_return
    (cfg : Config) (who : Fin 2) (before : State) (cap : Capsule)
    (stored : (before.tasks who).callback = some cap)
    (target : cap.target = .first) (mode : cap.mode = .running)
    (associated : MultiTargetCallback.associated cfg before who cap = true)
    (registered : cap.control.awaitingStart = false) (selected : before.selected = who)
    (position : cap.control.next = 2) (unpaused : cap.control.paused = false)
    (arguments : cap.control.arguments = []) (frames : cap.control.argumentFrames = [])
    (waiting : cap.control.waiting = none) (site : cap.returnTo = .guest)
    (peer : (before.tasks who).peerWork = none)
    (one : ∀ cell, cap.control.invocation = some cell → OwnershipCounters.get cfg.keys before.holders cell = 1)
    (positive : 0 < OwnershipCounters.get targetKeys before.owners .first)
    (noPrivate : ∀ ticket, (before.rows .first).active = some ticket → ticket.continuation = none) :
    (MultiTargetCallback.tick cfg who before).map (fun after =>
      (terminalCursor cfg who cap after,after.returned,(after.tasks who).callback.isNone,(after.tasks who).argumentObserver)) =
      ((cursor cfg who before).bind (MixedLifetimeCallbackCursor.tick (config cfg))).map (fun after =>
        (after,before.returned ++ [(.first,cap.control.ticket,who)],true,(before.tasks who).argumentObserver)) := by
  obtain ⟨ticket,active,identity,code,owner,controlTask,_invocation,_loaded,unfinished⟩ :=
    association_exposes_the_actual_first_ticket cfg who before cap target associated
  have helper := default_finish_correspondence cfg who before cap stored target mode associated registered selected
    position unpaused arguments frames waiting site peer one positive noPrivate
  let wrap (result : MixedLifetimeFinalization.Runtime 2 × List (Target × Nat × Fin 2) × Bool × Option Nat) :=
    (({ runtime := { result.1 with awaitingStart := false },code := cap.control.code,next := cap.control.next+1,
        ticket := cap.control.ticket,task := cap.control.task,paused := cap.control.paused,done := true } :
        MixedLifetimeCallbackCursor.Cursor 2),result.2)
  have lifted := congrArg (fun result => result.map wrap) helper
  simp only [Option.map_map,Function.comp_apply,wrap] at lifted
  have projectedSelected : (memory cfg before).selected = who := selected
  simp only [MultiTargetCallback.tick,stored,mode,associated,selected,decide_true,
    registered,unpaused,Bool.not_false,Bool.true_and,↓reduceIte,position,Bind.bind,Option.bind_some]
  simp only [cursor,stored,Option.map_some,Bind.bind,Option.bind_some,MixedLifetimeCallbackCursor.tick,
    runtime,stored,Option.map_some,Option.getD_some,registered,unpaused,unfinished,
    Bool.false_eq_true,or_self,↓reduceIte,active,Bind.bind,Option.bind_some,identity,controlTask,owner,
    projectedSelected,↓reduceIte,code,position,ArrayLocal.getAt,MixedLifetimeCallbackCursor.execute,and_self]
  simp only [runtime,stored,Option.map_some,Option.getD_some,registered,active] at lifted
  simp only [position,code,unpaused,controlTask] at lifted
  simp only [terminalCursor,position,code,unpaused,controlTask]
  cases returned : MixedLifetimeFinalization.returnWithArgumentUnwind (config cfg)
      { runtime cfg who before with awaitingStart := false } with
  | none =>
      simp only [runtime,stored,Option.map_some,Option.getD_some,registered,active] at returned
      rw [returned] at lifted ⊢
      exact lifted
  | some after =>
      simp only [runtime,stored,Option.map_some,Option.getD_some,registered,active] at returned
      rw [returned] at lifted ⊢
      simpa only [Option.map_some,Option.bind_some,MixedLifetimeCallbackCursor.Instruction.isFinish,Function.comp_def,runtime] using lifted

end PerlLocal.MultiTargetSingletonFinish
