import PerlLocal.MixedLifetimeCallbackCompletion

/-! Retirement preserves the actual post-callback guest state, rather than a
snapshot from before guest effects. This is a suffix law, not contextual
equivalence of arbitrary guest bodies to passive atomic destruction. -/
namespace PerlLocal.MixedLifetimeCallbackRetirement
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackReturn MixedLifetimeCallbackCompletion

def retirementTasks (memory : State size) (pending : Option (PrivateRetirement size)) : Fin size → MixedLifetime.Task :=
  match pending with
  | none => memory.tasks
  | some retirement => fun who => if who = retirement.task then
      { memory.tasks who with view := none } else memory.tasks who

theorem actual_private_retirement_only_releases_its_selected_inventory (cfg : Config)
    (before after : Runtime size) (completed : finishPrivate cfg before = some after) :
    after.memory.tasks = retirementTasks before.memory before.waiting ∧
    after.memory.objects = before.memory.objects ∧ after.memory.registry = before.memory.registry ∧
    after.memory.canonical = before.memory.canonical ∧ after.memory.events = before.memory.events ∧
    CellArenaLaws.Subheap before.memory.cells after.memory.cells ∧
    after.memory.cells.length = before.memory.cells.length := by
  cases waiting : before.waiting with
  | none =>
      simp only [finishPrivate,waiting] at completed
      cases completed
      exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ loaded => loaded,rfl⟩
  | some pending =>
      simp only [finishPrivate,waiting,Bind.bind,Option.bind_eq_some_iff] at completed
      rcases completed with ⟨memory,released,same⟩
      cases same
      let staged := setTask (MixedLifetime.select pending.task before.memory)
        { (MixedLifetime.select pending.task before.memory).tasks pending.task with view := none }
      have control := MixedLifetimeLaws.plain_batch_keeps_control cfg pending.cells staged memory released
      have subheap := MixedLifetimeRelease.plain_batch_is_a_subheap cfg pending.cells staged memory released
      have length := plain_batch_release_keeps_arena_length cfg pending.cells staged memory released
      refine ⟨?_,control.2.1,control.2.2.1,control.2.2.2.1,control.2.2.2.2.2,subheap,length⟩
      rw [control.1]
      funext who
      simp only [staged,setTask,MixedLifetime.select,retirementTasks]
      by_cases selected : who = pending.task
      · subst who; simp only [↓reduceIte]
      · simp only [selected,↓reduceIte]

def privateInventory (pending : Option (PrivateRetirement size)) : List Nat :=
  match pending with | none => [] | some retirement => retirement.cells

theorem actual_private_retirement_decrements_exactly_its_inventory (cfg : Config)
    (before after : Runtime size) (coherent : CellArenaLaws.Coherent cfg.keys before.memory.cells before.memory.holders)
    (completed : finishPrivate cfg before = some after) :
    ∀ cell, OwnershipCounters.get cfg.keys after.memory.holders cell +
      OwnershipCounters.occurrences cell (privateInventory before.waiting) =
      OwnershipCounters.get cfg.keys before.memory.holders cell := by
  cases waiting : before.waiting with
  | none =>
      simp only [finishPrivate,waiting] at completed
      cases completed
      exact fun _ => Nat.add_zero _
  | some pending =>
      simp only [finishPrivate,waiting,Bind.bind,Option.bind_eq_some_iff] at completed
      rcases completed with ⟨memory,released,same⟩
      cases same
      exact (MixedLifetimePreservation.plain_batch_preserves_occupancy_counts_and_owners cfg pending.cells
        (setTask (MixedLifetime.select pending.task before.memory)
          { (MixedLifetime.select pending.task before.memory).tasks pending.task with view := none })
        memory coherent released).2.1

def retiredInventory (before : Runtime size) (ticket : Ticket size) : List Nat :=
  before.memory.canonical.getD [] ++ privateInventory ticket.continuation

structure NoRescueSuffix (cfg : Config) (before after : Runtime size) (ticket : Ticket size) : Prop where
  completed : Completed cfg after
  tasks : after.memory.tasks = retirementTasks before.memory ticket.continuation
  objects : after.memory.objects = before.memory.objects
  registry : after.memory.registry = WeakSlots.retire before.memory.registry cfg.target
  canonical : after.memory.canonical = none
  events : after.memory.events = before.memory.events
  cells : CellArenaLaws.Subheap before.memory.cells after.memory.cells
  length : after.memory.cells.length = before.memory.cells.length
  selected : after.memory.selected = before.memory.selected
  holders : ∀ cell, OwnershipCounters.get cfg.keys after.memory.holders cell +
    OwnershipCounters.occurrences cell (retiredInventory before ticket) =
    OwnershipCounters.get cfg.keys before.memory.holders cell

theorem actual_zero_owner_completion_preserves_post_callback_guest_effects (cfg : Config)
    (before after : Runtime size) (ticket : Ticket size) (ready : ReturnReady cfg before ticket)
    (zero : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = 0)
    (completed : completeEpisode cfg ticket before = some after) : NoRescueSuffix cfg before after ticket := by
  have post := actual_ready_completion_preserves_the_completed_boundary cfg before after ticket ready completed
  have executed := completed
  simp only [completeEpisode,zero,↓reduceIte,Bind.bind,Option.bind_eq_some_iff] at executed
  rcases executed with ⟨children,canonical,memory,released,finished⟩
  have control := MixedLifetimeLaws.plain_batch_keeps_control cfg children
    (retiredCanonical cfg before.memory) memory released
  have subheap := MixedLifetimeRelease.plain_batch_is_a_subheap cfg children
    (retiredCanonical cfg before.memory) memory released
  have length := plain_batch_release_keeps_arena_length cfg children
    (retiredCanonical cfg before.memory) memory released
  have counted := MixedLifetimePreservation.plain_batch_preserves_occupancy_counts_and_owners cfg children
    (retiredCanonical cfg before.memory) memory ready.ownership.occupied released
  let staged : Runtime size := { before with
    memory, active := none, awaitingStart := false, waiting := ticket.continuation }
  have suffix := actual_private_retirement_only_releases_its_selected_inventory cfg staged after finished
  have privateCount := actual_private_retirement_decrements_exactly_its_inventory cfg staged after counted.1 finished
  refine ⟨post.1,?_,suffix.2.1.trans control.2.1,suffix.2.2.1.trans control.2.2.1,
    suffix.2.2.2.1.trans control.2.2.2.1,suffix.2.2.2.2.1.trans control.2.2.2.2.2,
    fun cell value loaded => subheap cell value (suffix.2.2.2.2.2.1 cell value loaded),
    suffix.2.2.2.2.2.2.trans length,post.2.2,?_⟩
  · rw [suffix.1]
    unfold retirementTasks
    rw [control.1]
    rfl
  · intro cell
    have first := counted.2.1 cell
    have second := privateCount cell
    change OwnershipCounters.get cfg.keys after.memory.holders cell +
      OwnershipCounters.occurrences cell (privateInventory ticket.continuation) =
      OwnershipCounters.get cfg.keys memory.holders cell at second
    simp only [retiredInventory,canonical,Option.getD_some,CounterRelease.occurrences_append]
    change OwnershipCounters.get cfg.keys memory.holders cell + OwnershipCounters.occurrences cell children =
      OwnershipCounters.get cfg.keys before.memory.holders cell at first
    omega

theorem no_rescue_retirement_expires_the_actual_target_and_retains_surviving_values (cfg : Config)
    (before after : Runtime size) (ticket : Ticket size) (suffix : NoRescueSuffix cfg before after ticket)
    (zero : OwnershipCounters.get TargetLifetime.encoding before.memory.objects () = 0) :
    after.memory.registry cfg.target = false ∧ MixedLifetime.owners cfg after.memory = 0 ∧
    (∀ cell value, CellOwners.lookup after.memory.cells cell = some value →
      CellOwners.lookup before.memory.cells cell = some value) := by
  refine ⟨?_,?_,suffix.cells⟩
  · rw [suffix.registry]; simp only [WeakSlots.retire,↓reduceIte]
  · rw [← suffix.completed.boundary.objects,suffix.objects]; exact zero

theorem a_cell_survives_exactly_when_retirement_leaves_a_holder (cfg : Config)
    (before after : Runtime size) (ticket : Ticket size) (suffix : NoRescueSuffix cfg before after ticket) (cell : Nat) :
    (CellOwners.lookup after.memory.cells cell).isSome = true ↔
      OwnershipCounters.occurrences cell (retiredInventory before ticket) <
        OwnershipCounters.get cfg.keys before.memory.holders cell := by
  rw [suffix.completed.boundary.occupied cell,decide_eq_true_eq]
  have delta := suffix.holders cell
  constructor <;> intro positive <;> omega

end PerlLocal.MixedLifetimeCallbackRetirement
