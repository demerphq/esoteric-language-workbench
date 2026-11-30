import PerlLocal.MixedLifetimeFinalizationLaws

/-! Generic ownership across callback entry, independently of the concrete
rescue controls. The triggering owner was consumed before this boundary. -/
namespace PerlLocal.MixedLifetimeFinalizationOwnership
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimePreservation

def opened (cfg : Config) (runtime : Runtime size) : Runtime size :=
  let memory := runtime.memory
  let argument := memory.cells.length
  let ticket : Ticket size := {
    identity := runtime.nextTicket, task := memory.selected
    argument, continuation := runtime.waiting }
  { runtime with
    memory := { memory with
      cells := memory.cells ++ [some (.strong cfg.target)]
      holders := OwnershipCounters.acquire cfg.keys
        (OwnershipCounters.acquire cfg.keys memory.holders argument) argument
      objects := OwnershipCounters.acquire TargetLifetime.encoding memory.objects ()
      events := memory.events ++ [.destroy cfg.target
        ((readArray memory memory.selected cfg.observedIndex).map WeakSlots.Observed.text |>.getD .undef)] }
    active := some ticket, nextTicket := runtime.nextTicket + 1, awaitingStart := true
    invocation := some argument, arguments := [argument]
    readonly := argument :: runtime.readonly
    dispatched := runtime.dispatched ++ [runtime.nextTicket] }

theorem available_live_episode_entry_is_total (cfg : Config) (runtime : Runtime size)
    (inactive : runtime.active = none) (invocation : runtime.invocation = none)
    (arguments : runtime.arguments = []) (frames : runtime.argumentFrames = [])
    (alive : runtime.memory.registry cfg.target = true) :
    beginEpisode cfg runtime = some (opened cfg runtime) := by
  simp only [beginEpisode,inactive,invocation,arguments,frames,Option.isSome_none,Bool.false_eq_true,
    ne_eq,not_true_eq_false,or_self,↓reduceIte,fresh,acquireValue,alive,and_self,Bind.bind,Option.bind_some,opened]

theorem actual_episode_has_the_concrete_ownership_publication (cfg : Config)
    (runtime after : Runtime size) (completed : beginEpisode cfg runtime = some after) : after = opened cfg runtime := by
  unfold beginEpisode at completed
  split at completed
  · cases completed
  · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
    rcases completed with ⟨allocated, freshened, same⟩
    cases same
    rw [fresh_cell_is_the_only_storage_publication cfg runtime.memory allocated (.strong cfg.target) freshened]
    rfl

theorem callback_entry_owns_two_cell_holders_but_one_payload (cfg : Config)
    (runtime : Runtime size) (invocation : runtime.invocation = none)
    (arguments : runtime.arguments = []) (frames : runtime.argumentFrames = []) :
    ∀ query, OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots (opened cfg runtime)) =
      OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots runtime) +
        (if query = runtime.memory.cells.length then 1 else 0) +
        (if query = runtime.memory.cells.length then 1 else 0) := by
  intro query
  simp only [MixedLifetimeFinalization.roots, continuationRoots, opened, MixedLifetime.roots,
    invocation, arguments, frames, Option.toList_none, Option.toList_some, List.nil_append,
    List.append_nil, List.cons_append, CounterRelease.occurrences_append, OwnershipCounters.occurrences]
  omega

theorem callback_entry_adds_one_actual_object_owner (cfg : Config) (runtime : Runtime size) :
    MixedLifetime.owners cfg (opened cfg runtime).memory = MixedLifetime.owners cfg runtime.memory + 1 := by
  unfold MixedLifetime.owners
  change CellOwners.cellCount cfg.target (runtime.memory.cells ++ [some (.strong cfg.target)]) +
    ViewLifetime.total (fun who => (runtime.memory.tasks who).frameOwners + WeakSlots.count cfg.target (runtime.memory.tasks who).copies) = _
  rw [CellOwners.table_count_append]
  simp only [CellOwners.cellCount, WeakSlots.owns, ↓reduceIte]
  omega

theorem framed_final_owner_callback_entry_restores_exact_ownership (cfg : Config) (ancestors : List Nat)
    (runtime after : Runtime size)
    (memory : CellArenaLaws.Coherent cfg.keys runtime.memory.cells runtime.memory.holders)
    (counted : ∀ query, OwnershipCounters.get cfg.keys runtime.memory.holders query =
      OwnershipCounters.occurrences query (ancestors ++ MixedLifetimeFinalization.roots runtime))
    (noOwners : MixedLifetime.owners cfg runtime.memory = 0)
    (noCount : OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = 0)
    (alive : runtime.memory.registry cfg.target = true)
    (canonical : runtime.memory.canonical.isSome = true)
    (invocation : runtime.invocation = none) (arguments : runtime.arguments = [])
    (frames : runtime.argumentFrames = [])
    (completed : beginEpisode cfg runtime = some after) : FramedOwnership cfg ancestors after := by
  rw [actual_episode_has_the_concrete_ownership_publication cfg runtime after completed]
  have inventory := callback_entry_owns_two_cell_holders_but_one_payload cfg runtime invocation arguments frames
  have ownDelta := callback_entry_adds_one_actual_object_owner cfg runtime
  have absent : CellOwners.lookup runtime.memory.cells runtime.memory.cells.length = none := by
    simp only [CellOwners.lookup, List.getElem?_eq_none (Nat.le_refl _), Option.join_none]
  have zero : OwnershipCounters.get cfg.keys runtime.memory.holders runtime.memory.cells.length = 0 := by
    have notPositive : ¬ 0 < OwnershipCounters.get cfg.keys runtime.memory.holders runtime.memory.cells.length :=
      of_decide_eq_false ((memory runtime.memory.cells.length).symm.trans (by rw [absent]; rfl))
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro query
    have rootDelta : OwnershipCounters.occurrences query (ancestors ++ MixedLifetimeFinalization.roots (opened cfg runtime)) =
        OwnershipCounters.occurrences query (ancestors ++ MixedLifetimeFinalization.roots runtime) +
          (if query = runtime.memory.cells.length then 1 else 0) +
          (if query = runtime.memory.cells.length then 1 else 0) := by
      simp only [CounterRelease.occurrences_append,inventory]
      omega
    change OwnershipCounters.get cfg.keys (OwnershipCounters.acquire cfg.keys
      (OwnershipCounters.acquire cfg.keys runtime.memory.holders runtime.memory.cells.length) runtime.memory.cells.length) query = _
    rw [OwnershipCounters.acquiring_updates_exactly_one_count, OwnershipCounters.acquiring_updates_exactly_one_count, counted, rootDelta]
  · intro query
    change (CellOwners.lookup (runtime.memory.cells ++ [some (.strong cfg.target)]) query).isSome =
      decide (0 < OwnershipCounters.get cfg.keys (OwnershipCounters.acquire cfg.keys
        (OwnershipCounters.acquire cfg.keys runtime.memory.holders runtime.memory.cells.length) runtime.memory.cells.length) query)
    rw [CellOwners.lookup_append_new_cell, OwnershipCounters.acquiring_updates_exactly_one_count,
      OwnershipCounters.acquiring_updates_exactly_one_count]
    by_cases same : query = runtime.memory.cells.length
    · subst query; rw [ite_eq_left rfl, ite_eq_left rfl, zero]; rfl
    · simp only [ite_eq_right same, Nat.add_zero]
      exact memory query
  · change OwnershipCounters.get TargetLifetime.encoding (OwnershipCounters.acquire TargetLifetime.encoding runtime.memory.objects ()) () = _
    rw [OwnershipCounters.acquiring_updates_exactly_one_count, noCount, ownDelta, noOwners]
    rfl
  · change runtime.memory.registry cfg.target = decide (_ ∨ (some _).isSome = true)
    rw [alive]
    exact (decide_eq_true (Or.inr rfl)).symm
  · change runtime.memory.canonical.isSome = runtime.memory.registry cfg.target
    exact canonical.trans alive.symm

theorem final_owner_callback_entry_restores_exact_ownership (cfg : Config)
    (runtime after : Runtime size)
    (memory : CellArenaLaws.Coherent cfg.keys runtime.memory.cells runtime.memory.holders)
    (counted : ∀ query, OwnershipCounters.get cfg.keys runtime.memory.holders query =
      OwnershipCounters.occurrences query (MixedLifetimeFinalization.roots runtime))
    (noOwners : MixedLifetime.owners cfg runtime.memory = 0)
    (noCount : OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = 0)
    (alive : runtime.memory.registry cfg.target = true)
    (canonical : runtime.memory.canonical.isSome = true)
    (invocation : runtime.invocation = none) (arguments : runtime.arguments = [])
    (frames : runtime.argumentFrames = [])
    (completed : beginEpisode cfg runtime = some after) : Ownership cfg after :=
  framed_final_owner_callback_entry_restores_exact_ownership cfg [] runtime after memory counted noOwners noCount
    alive canonical invocation arguments frames completed

end PerlLocal.MixedLifetimeFinalizationOwnership
