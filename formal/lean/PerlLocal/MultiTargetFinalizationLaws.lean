import PerlLocal.MultiTargetFinalization

namespace PerlLocal.MultiTargetFinalizationLaws
open MultiTargetFinalization

theorem a_busy_task_cannot_lose_a_scalar_to_an_unsupported_second_episode
    (cfg : Config) (site : ReturnSite) (cell : Nat) (before : State) (target : Target)
    (scalarOne : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (objectOne : OwnershipCounters.get targetKeys before.owners target = 1)
    (inactive : (before.rows target).active.isSome = false)
    (busy : (before.tasks before.selected).callback.isSome = true) :
    dropCell cfg site cell before = none ∧ commitDrop cfg site cell before = before := by
  have resolved := admitted_full_handles_resolve_to_their_own_target_rows cfg target
  have rejected : dropCell cfg site cell before = none := by
    simp only [dropCell,CellArenaLaws.kernel,HolderDetach.release,OwnershipCounters.release,scalarOne,
      Bind.bind,Option.bind_some,↓reduceIte,loaded,Option.map_some,dispatch,ReferentDispatch.release,resolved,
      objectOne,inactive,Bool.false_eq_true,beginEpisode,busy,Bool.or_true]
  exact ⟨rejected,a_rejected_drop_publishes_no_partial_state_or_release_debt cfg site cell before rejected⟩


theorem a_successful_strong_allocation_has_one_current_arena_and_keyed_owner_delta
    (cfg : Config) (target : Target) (before after : State)
    (completed : fresh cfg (.strong (cfg.handles target)) before = some after) :
    after = { before with
      cells := before.cells ++ [some (.strong (cfg.handles target))]
      holders := OwnershipCounters.acquire cfg.keys before.holders before.cells.length
      owners := OwnershipCounters.acquire targetKeys before.owners target } := by
  simp only [fresh,acquireValue,admitted_full_handles_resolve_to_their_own_target_rows,Bind.bind,Option.bind_some] at completed
  split at completed
  · cases completed
    rfl
  · cases completed

structure EntryFootprint (cfg : Config) (target : Target) (site : ReturnSite) (before after : State) : Prop where
  arena : after.cells = before.cells ++ [some (.strong (cfg.handles target))]
  holders : ∀ cell, OwnershipCounters.get cfg.keys after.holders cell =
    OwnershipCounters.get cfg.keys before.holders cell + if cell = before.cells.length then 2 else 0
  owners : ∀ query, OwnershipCounters.get targetKeys after.owners query =
    OwnershipCounters.get targetKeys before.owners query + if query = target then 1 else 0
  otherRows : ∀ query, query ≠ target → after.rows query = before.rows query
  otherTasks : ∀ who, who ≠ before.selected → after.tasks who = before.tasks who
  selected : after.selected = before.selected
  frontier : after.nextTicket = before.nextTicket+1
  history : after.dispatched = before.dispatched ++ [before.nextTicket]
  selectedBinding : (after.tasks before.selected).binding = (before.tasks before.selected).binding
  selectedContext : (after.tasks before.selected).context = (before.tasks before.selected).context
  selectedObserver : (after.tasks before.selected).argumentObserver = (before.tasks before.selected).argumentObserver
  selectedPeerWork : (after.tasks before.selected).peerWork = (before.tasks before.selected).peerWork
  actualGuardAndCapsule : ∃ ticket cap,
    (after.rows target).active = some ticket ∧ (after.tasks before.selected).callback = some cap ∧
      ticket.identity = before.nextTicket ∧ ticket.task = before.selected ∧ ticket.argument = before.cells.length ∧
      cap.target = target ∧ cap.control.ticket = ticket.identity ∧ cap.control.task = before.selected ∧
      cap.control.invocation = some ticket.argument ∧ cap.control.arguments = [ticket.argument] ∧
      cap.control.argumentFrames = [] ∧ cap.control.awaitingStart = true ∧ cap.returnTo = site

theorem successful_episode_entry_preserves_other_targets_and_task_capsules
    (cfg : Config) (target : Target) (site : ReturnSite) (before after : State)
    (completed : beginEpisode cfg target site before = some after) : EntryFootprint cfg target site before after := by
  unfold beginEpisode at completed
  split at completed
  · cases completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨allocated,published,completed⟩ := completed
    have allocation := a_successful_strong_allocation_has_one_current_arena_and_keyed_owner_delta cfg target before allocated published
    subst allocated
    cases completed
    refine ⟨rfl,?_,?_,?_,?_,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
    · intro cell
      simp only [OwnershipCounters.acquiring_updates_exactly_one_count]
      by_cases same : cell = before.cells.length <;> simp only [same,↓reduceIte] <;> omega
    · intro query
      exact OwnershipCounters.acquiring_updates_exactly_one_count targetKeys before.owners target query
    · intro query different
      simp only [setRow,setTask,different,↓reduceIte]
    · intro who different
      simp only [setRow,setTask,different,↓reduceIte]
    · simp only [setTask,setRow,↓reduceIte]
    · simp only [setTask,setRow,↓reduceIte]
    · simp only [setTask,setRow,↓reduceIte]
    · simp only [setTask,setRow,↓reduceIte]
    · refine ⟨entryTicket before,entryCapsule target site before,?_,?_,?_⟩
      · simp only [setTask,setRow,↓reduceIte] <;> rfl
      · simp only [setTask,setRow,↓reduceIte] <;> rfl
      · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem a_wrong_generation_cannot_reuse_an_admitted_target_index
    (cfg : Config) (target : Target) (generation : Nat)
    (different : generation ≠ (cfg.handles target).generation) :
    MultiTargetFinalization.resolve cfg { index := (cfg.handles target).index,generation } = none := by
  apply unknown_or_wrong_generation_handles_cannot_select_an_admitted_row
  · cases target with
    | first => intro same; exact different (congrArg WeakSlots.Handle.generation same)
    | second => intro same; have index := congrArg WeakSlots.Handle.index same; exact cfg.distinctIndex index.symm
  · cases target with
    | first => intro same; have index := congrArg WeakSlots.Handle.index same; exact cfg.distinctIndex index
    | second => intro same; exact different (congrArg WeakSlots.Handle.generation same)


theorem dispatch_retains_the_existing_capsule_or_installs_the_supplied_return_site
    (cfg : Config) (site : ReturnSite) (value : WeakSlots.Value) (before after : State)
    (completed : dispatch cfg site value before = some after) :
    (after.tasks before.selected).callback = (before.tasks before.selected).callback ∨
      ∃ cap, (after.tasks before.selected).callback = some cap ∧ cap.returnTo = site := by
  unfold dispatch at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨released,_released,completed⟩ := completed
  cases action : released.action with
  | keep | suppressed target => simp only [action] at completed; cases completed; exact Or.inl rfl
  | begin target =>
      simp only [action] at completed
      have entry := successful_episode_entry_preserves_other_targets_and_task_capsules cfg target site
        { before with owners := released.objects } after completed
      obtain ⟨ticket,cap,_guard,stored,_identity,_task,_argument,_target,_capTicket,_capTask,_invocation,_arguments,_frames,_registered,returned⟩ := entry.actualGuardAndCapsule
      exact Or.inr ⟨cap,stored,returned⟩

theorem drop_retains_the_existing_capsule_or_installs_the_supplied_return_site
    (cfg : Config) (site : ReturnSite) (cell : Nat) (before after : State)
    (completed : dropCell cfg site cell before = some after) :
    (after.tasks before.selected).callback = (before.tasks before.selected).callback ∨
      ∃ cap, (after.tasks before.selected).callback = some cap ∧ cap.returnTo = site := by
  unfold dropCell at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨detached,_detached,completed⟩ := completed
  cases payload : detached.detached with
  | none => simp only [payload] at completed; cases completed; exact Or.inl rfl
  | some value =>
      simp only [payload] at completed
      exact dispatch_retains_the_existing_capsule_or_installs_the_supplied_return_site cfg site value
        { before with cells := detached.storage,holders := detached.holders } after completed

end PerlLocal.MultiTargetFinalizationLaws
