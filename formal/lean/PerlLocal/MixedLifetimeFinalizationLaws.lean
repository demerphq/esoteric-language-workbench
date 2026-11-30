import PerlLocal.MixedLifetimeFinalization
import PerlLocal.MixedLifetimePreservation

namespace PerlLocal.MixedLifetimeFinalizationLaws
open MixedLifetime MixedLifetimeFinalization

/-- The callback phase counts actual additional invocation/argument holders,
not an extra object owner per root or a copied payload in ticket metadata. -/
structure FramedOwnership {size : Nat} (cfg : Config) (ancestors : List Nat) (runtime : Runtime size) : Prop where
  counted : ∀ cell, OwnershipCounters.get cfg.keys runtime.memory.holders cell =
    OwnershipCounters.occurrences cell (ancestors ++ MixedLifetimeFinalization.roots runtime)
  occupied : CellArenaLaws.Coherent cfg.keys runtime.memory.cells runtime.memory.holders
  objects : OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = MixedLifetime.owners cfg runtime.memory
  live : runtime.memory.registry cfg.target = decide
    (0 < MixedLifetime.owners cfg runtime.memory ∨ runtime.active.isSome = true)
  canonical : runtime.memory.canonical.isSome = runtime.memory.registry cfg.target

/-- The original public API is the empty suspended-parent specialization.
Ancestor inventories are projected from stored frames by the outer executor. -/
abbrev Ownership {size : Nat} (cfg : Config) (runtime : Runtime size) : Prop :=
  FramedOwnership cfg [] runtime

def FreshHistory (runtime : Runtime size) : Prop :=
  ∀ identity, identity ∈ runtime.dispatched → identity < runtime.nextTicket

theorem suspension_preserves_the_exact_continuation {size : Nat} (runtime : Runtime size) :
    MixedLifetimeFinalization.suspend runtime = runtime ∧ (MixedLifetimeFinalization.suspend runtime).active = runtime.active ∧
      MixedLifetimeFinalization.roots (MixedLifetimeFinalization.suspend runtime) = MixedLifetimeFinalization.roots runtime := ⟨rfl, rfl, rfl⟩

theorem active_ticket_prevents_automatic_redispatch {size : Nat} (cfg : Config)
    (runtime after : Runtime size) (value : WeakSlots.Value)
    (active : runtime.active.isSome = true) (completed : dispatch cfg value runtime = some after) :
    after.active = runtime.active ∧ after.nextTicket = runtime.nextTicket ∧
      after.dispatched = runtime.dispatched ∧ after.invocation = runtime.invocation ∧
      after.arguments = runtime.arguments ∧ after.memory.events = runtime.memory.events := by
  cases value with
  | undef | text _ | weak _ => cases completed; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | strong target =>
      simp only [dispatch] at completed
      split at completed
      · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
        rcases completed with ⟨⟨counter, last⟩, _, completed⟩
        cases last <;> simp only [Bool.false_eq_true, ↓reduceIte, active] at completed
        all_goals cases completed; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases completed

theorem successful_episode_publishes_one_fresh_readonly_argument {size : Nat} (cfg : Config)
    (runtime after : Runtime size) (completed : beginEpisode cfg runtime = some after) :
    let cell := runtime.memory.cells.length
    after.invocation = some cell ∧ after.arguments = [cell] ∧
    CellOwners.lookup after.memory.cells cell = some (.strong cfg.target) ∧
    writable after cell = false ∧
    OwnershipCounters.get cfg.keys after.memory.holders cell =
      OwnershipCounters.get cfg.keys runtime.memory.holders cell + 2 ∧
    OwnershipCounters.get TargetLifetime.encoding after.memory.objects () =
      OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () + 1 ∧
    after.memory.registry = runtime.memory.registry ∧ after.memory.canonical = runtime.memory.canonical ∧
    after.memory.tasks = runtime.memory.tasks ∧ after.nextTicket = runtime.nextTicket + 1 ∧
    after.dispatched = runtime.dispatched ++ [runtime.nextTicket] := by
  unfold beginEpisode at completed
  split at completed
  · cases completed
  · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
    rcases completed with ⟨allocated, freshened, same⟩
    cases same
    rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication cfg runtime.memory allocated (.strong cfg.target) freshened]
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · rw [CellOwners.lookup_append_new_cell, ite_eq_left rfl]
    · simp only [writable, List.contains_cons]
      have same : (runtime.memory.cells.length == runtime.memory.cells.length) = true :=
        (Nat.beq_eq_true_eq _ _).mpr rfl
      rw [same]; rfl
    · simp only [OwnershipCounters.acquiring_updates_exactly_one_count, ↓reduceIte]
    · simp only [MixedLifetimePreservation.acquiredObjects, OwnershipCounters.acquiring_updates_exactly_one_count, ↓reduceIte]

theorem fresh_episode_does_not_reuse_a_prior_ticket {size : Nat} (cfg : Config)
    (runtime after : Runtime size) (history : FreshHistory runtime)
    (completed : beginEpisode cfg runtime = some after) :
    runtime.nextTicket ∉ runtime.dispatched ∧ FreshHistory after := by
  have facts := successful_episode_publishes_one_fresh_readonly_argument cfg runtime after completed
  have next := facts.2.2.2.2.2.2.2.2.2.1
  have dispatched := facts.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · intro member
    have less := history _ member
    exact Nat.lt_irrefl _ less
  · intro identity member
    rw [dispatched] at member
    rw [next]
    rcases List.mem_append.mp member with old | new
    · have less := history identity old; omega
    · have same := List.mem_singleton.mp new
      subst identity; omega

theorem actual_argument_assignment_checks_scalar_identity {size : Nat} (cfg : Config)
    (runtime : Runtime size) (slot cell : Nat) (value : WeakSlots.Value)
    (loaded : ArrayLocal.getAt runtime.arguments slot = some cell) (readonly : writable runtime cell = false) :
    writeArgument cfg slot value runtime = none := by
  simp only [writeArgument, loaded, Bind.bind, Option.bind_some, readonly, Bool.false_eq_true, ↓reduceIte]

theorem escaped_argument_assignment_checks_the_same_scalar_identity {size : Nat} (cfg : Config)
    (runtime : Runtime size) (slot cell : Nat) (value : WeakSlots.Value)
    (loaded : ArrayLocal.getAt (runtime.memory.tasks runtime.memory.selected).captured slot = some cell)
    (readonly : writable runtime cell = false) :
    MixedLifetimeFinalization.writeCaptured cfg slot value runtime = none := by
  simp only [MixedLifetimeFinalization.writeCaptured, loaded, Bind.bind, Option.bind_some, readonly, Bool.false_eq_true, ↓reduceIte]


theorem callback_entry_requires_an_actual_last_owner_decrement {size : Nat} (cfg : Config)
    (runtime after : Runtime size) (target : WeakSlots.Handle)
    (inactive : runtime.active.isSome = false)
    (entered : after.active.isSome = true)
    (completed : dispatch cfg (.strong target) runtime = some after) :
    target = cfg.target ∧ OwnershipCounters.get TargetLifetime.encoding runtime.memory.objects () = 1 ∧
    ∃ counter, OwnershipCounters.release TargetLifetime.encoding runtime.memory.objects () = some (counter, true) ∧
      beginEpisode cfg { runtime with memory := { runtime.memory with objects := counter } } = some after := by
  simp only [dispatch] at completed
  split at completed
  · rename_i correct
    simp only [Bind.bind, Option.bind_eq_some_iff] at completed
    rcases completed with ⟨⟨counter, last⟩, released, completed⟩
    cases last with
    | false =>
        cases completed
        rw [inactive] at entered
        cases entered
    | true =>
        simp only [↓reduceIte, inactive, Bool.false_eq_true] at completed
        have last := OwnershipCounters.successful_release_decrements_exactly_one_count
          TargetLifetime.encoding runtime.memory.objects counter () true released
        exact ⟨correct, last.2.2.mp rfl, counter, released, completed⟩
  · cases completed

theorem inactive_cell_release_entering_a_callback_has_an_actual_episode {size : Nat} (cfg : Config)
    (before after : Runtime size) (cell : Nat) (inactive : before.active.isSome = false)
    (entered : after.active.isSome = true) (completed : dropCell cfg cell before = some after) :
    ∃ staged, beginEpisode cfg staged = some after := by
  unfold dropCell at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨⟨memory,old⟩,_detached,completed⟩ := completed
  cases old with
  | none =>
      cases completed
      rw [inactive] at entered
      cases entered
  | some value =>
      cases value with
      | undef | text _ | weak _ =>
          cases completed
          rw [inactive] at entered
          cases entered
      | strong target =>
          obtain ⟨_correct,_one,counter,_released,began⟩ :=
            callback_entry_requires_an_actual_last_owner_decrement cfg { before with memory } after target inactive entered completed
          exact ⟨_,began⟩

theorem actual_final_dispatch_keeps_releasing_view_and_weak_identity {size : Nat} (cfg : Config)
    (runtime after : Runtime size) (target : WeakSlots.Handle)
    (inactive : runtime.active.isSome = false) (entered : after.active.isSome = true)
    (completed : dispatch cfg (.strong target) runtime = some after) :
    after.memory.tasks = runtime.memory.tasks ∧ after.memory.selected = runtime.memory.selected ∧
    after.memory.registry = runtime.memory.registry ∧ after.memory.canonical = runtime.memory.canonical := by
  rcases callback_entry_requires_an_actual_last_owner_decrement cfg runtime after target inactive entered completed with
    ⟨_, _, counter, _, native⟩
  have facts := successful_episode_publishes_one_fresh_readonly_argument cfg _ after native
  refine ⟨facts.2.2.2.2.2.2.2.2.1, ?_, facts.2.2.2.2.2.2.1, facts.2.2.2.2.2.2.2.1⟩
  unfold beginEpisode at native
  split at native
  · cases native
  · simp only [Bind.bind, Option.bind_eq_some_iff] at native
    rcases native with ⟨allocated, freshened, same⟩
    cases same
    rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication cfg _ allocated (.strong cfg.target) freshened]


theorem restoring_a_missing_argument_transfers_its_existing_saved_holder {size : Nat}
    (cfg : Config) (runtime : Runtime size) (previous : Nat) (rest : List Nat)
    (arguments : runtime.arguments = []) (saved : runtime.argumentFrames = previous :: rest) :
    let after := { runtime with arguments := [previous], argumentFrames := rest }
    leaveArgument cfg runtime = some after ∧
      MixedLifetimeFinalization.roots after = MixedLifetimeFinalization.roots runtime ∧
      after.memory = runtime.memory := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [leaveArgument, arguments, saved]
  · simp only [MixedLifetimeFinalization.roots, continuationRoots, arguments, saved,
      List.append_assoc, List.cons_append, List.nil_append]

end PerlLocal.MixedLifetimeFinalizationLaws
