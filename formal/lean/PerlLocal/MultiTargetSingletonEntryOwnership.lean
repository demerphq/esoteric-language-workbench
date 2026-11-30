import PerlLocal.MultiTargetSingletonPop
import PerlLocal.MultiTargetInvariant

/-! Arena-independent entry counts, derived from coherent source ownership.
The final scalar holder and final strong payload owner are distinct premises. -/
namespace PerlLocal.MultiTargetSingletonEntryOwnership
open MultiTargetFinalization MultiTargetSingletonPop
set_option autoImplicit false

/-- No allocated scalar exists at the append frontier, hence a coherent cache
cannot already contain a holder there. No fresh-counter premise is required. -/
theorem coherent_arena_has_zero_holders_at_its_append_frontier
    (keys : OwnershipCounters.Encoding Nat) (cells : CellOwners.Cells) (holders : OwnershipCounters.Table)
    (coherent : CellArenaLaws.Coherent keys cells holders) :
    OwnershipCounters.get keys holders cells.length = 0 := by
  have absent : CellOwners.lookup cells cells.length = none := by
    simp only [CellOwners.lookup,List.getElem?_eq_none (Nat.le_refl _),Option.join_none]
  have occupied := coherent cells.length
  rw [absent] at occupied
  cases count : OwnershipCounters.get keys holders cells.length with
  | zero => rfl
  | succ rest => simp only [count,Option.isSome_none,Nat.zero_lt_succ,decide_true] at occupied; cases occupied

/-- A real entry stores the constructor's actual invocation and argument array,
not merely some historical control satisfying an abstract boundary. -/
theorem actual_entry_stores_its_exact_ticket_and_capsule
    (cfg : Config) (target : Target) (site : ReturnSite) (before after : State)
    (completed : beginEpisode cfg target site before = some after) :
    (after.rows target).active = some (entryTicket before) ∧
    (after.tasks before.selected).callback = some (entryCapsule target site before) := by
  unfold beginEpisode at completed
  split at completed
  · cases completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨allocated,_allocated,completed⟩ := completed
    cases completed
    simp only [setTask,setRow,↓reduceIte,and_self]

/-- Both owning occurrences name the same fresh scalar; its payload owns the
referent once. This derives two holders at any coherent arena frontier. -/
theorem actual_entry_derives_two_holders_for_its_fresh_invocation
    (cfg : Config) (target : Target) (site : ReturnSite) (before after : State)
    (coherent : CellArenaLaws.Coherent cfg.keys before.cells before.holders)
    (completed : beginEpisode cfg target site before = some after) :
    OwnershipCounters.get cfg.keys after.holders before.cells.length = 2 ∧
    CellOwners.lookup after.cells before.cells.length = some (.strong (cfg.handles target)) ∧
    (after.tasks before.selected).callback = some (entryCapsule target site before) := by
  have zero := coherent_arena_has_zero_holders_at_its_append_frontier cfg.keys before.cells before.holders coherent
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules
    cfg target site before after completed
  refine ⟨?_,?_,(actual_entry_stores_its_exact_ticket_and_capsule cfg target site before after completed).2⟩
  · rw [footprint.holders,zero]
    simp only [↓reduceIte]
  · rw [footprint.arena,CellOwners.lookup_append_new_cell]
    simp only [↓reduceIte]

/-- Actual canonical access stays live until the new episode is installed.
The selected callback slot and this target's guard must both be available. -/
theorem idle_live_first_target_entry_is_total
    (cfg : Config) (before : State)
    (idle : (before.tasks before.selected).callback = none)
    (inactive : (before.rows .first).active = none)
    (alive : (before.rows .first).live = true) :
    ∃ after, beginEpisode cfg .first .guest before = some after := by
  simp only [beginEpisode,idle,inactive,Option.isSome_none,Bool.false_or,Bool.false_eq_true,↓reduceIte,
    fresh,acquireValue,admitted_full_handles_resolve_to_their_own_target_rows,
    Bind.bind,Option.bind_some,alive,↓reduceIte]
  exact ⟨_,rfl⟩

/-- Pure post-detachment/pre-entry state. The whole public pop publishes only
a complete result, not this intermediate scalar/object release debt. -/
def releasePrefix (cfg : Config) (who : Fin 2) (remaining : List (Option Nat)) (cell : Nat) (before : State) : State := {
  debtInput who remaining before with
  cells := before.cells.set cell none
  holders := Views.erase before.holders (cfg.keys.key cell)
  owners := Views.erase before.owners (targetKeys.key .first) }

/-- Separate actual scalar-holder and target-owner last releases produce the
real pre-entry sourcePhase. No arbitrary detached scalar or chosen endpoint. -/
theorem public_final_holder_and_owner_pop_is_actual_entry
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (cell : Nat)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles .first)))
    (scalarOne : OwnershipCounters.get cfg.keys before.holders cell = 1)
    (objectOne : OwnershipCounters.get targetKeys before.owners .first = 1)
    (inactive : (before.rows .first).active = none) :
    MultiTargetGuest.pop cfg who before = beginEpisode cfg .first .guest (releasePrefix cfg who remaining cell before) := by
  rw [actual_public_pop_decomposes_at_its_release_input cfg who before remaining cell available removed]
  simp only [dropCell,debtInput,setTask,CellArenaLaws.kernel,HolderDetach.release,OwnershipCounters.release,
    scalarOne,loaded,Bind.bind,Option.bind_some,Option.map_some,↓reduceIte,dispatch,ReferentDispatch.release,
    admitted_full_handles_resolve_to_their_own_target_rows,objectOne,inactive,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,releasePrefix]

/-- Scalar detachment preserves occupancy/coherence and the append frontier.
The source may have arbitrary other roots and an arbitrary arena length. -/
theorem real_last_holder_release_prefix_keeps_a_coherent_arena
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (cell : Nat)
    (coherent : CellArenaLaws.Coherent cfg.keys before.cells before.holders)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles .first)))
    (scalarOne : OwnershipCounters.get cfg.keys before.holders cell = 1) :
    CellArenaLaws.Coherent cfg.keys (releasePrefix cfg who remaining cell before).cells
      (releasePrefix cfg who remaining cell before).holders ∧
    (releasePrefix cfg who remaining cell before).cells.length = before.cells.length ∧ cell < before.cells.length := by
  have scalarRelease : OwnershipCounters.release cfg.keys before.holders cell = some (Views.erase before.holders (cfg.keys.key cell),true) := by
    simp only [OwnershipCounters.release,scalarOne]
  have detached := HolderDetach.final_release_returns_actual_contents_after_tombstoning cfg.keys before.holders
    (Views.erase before.holders (cfg.keys.key cell)) cell before.cells CellOwners.lookup
    (fun cells location => cells.set location none) (.strong (cfg.handles .first)) scalarRelease loaded
  have preserved := CellArenaLaws.successful_release_preserves_occupancy cfg.keys before.holders before.cells cell _ coherent detached
  exact ⟨preserved,List.length_set,CellOwners.occupied_location_is_within_table _ _ _ loaded⟩

/-- Successful fresh entry also preserves the whole scalar arena/cache
coherence predicate, not only the fresh index's count. -/
theorem actual_entry_keeps_scalar_arena_coherence
    (cfg : Config) (target : Target) (site : ReturnSite) (before after : State)
    (coherent : CellArenaLaws.Coherent cfg.keys before.cells before.holders)
    (completed : beginEpisode cfg target site before = some after) :
    CellArenaLaws.Coherent cfg.keys after.cells after.holders := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules
    cfg target site before after completed
  have fresh := actual_entry_derives_two_holders_for_its_fresh_invocation cfg target site before after coherent completed
  intro query
  by_cases same : query = before.cells.length
  · subst query
    rw [fresh.2.1,fresh.1]
    rfl
  · rw [footprint.arena,CellOwners.lookup_append_new_cell,ite_eq_right same,footprint.holders,ite_eq_right same,Nat.add_zero]
    exact coherent query

structure FreshPublicEntry (cfg : Config) (who : Fin 2) (before : State)
    (remaining : List (Option Nat)) (cell : Nat) (after : State) : Prop where
  actual : MultiTargetGuest.pop cfg who before = some after
  footprint : MultiTargetFinalizationLaws.EntryFootprint cfg .first .guest (releasePrefix cfg who remaining cell before) after
  arenaLength : after.cells.length = before.cells.length+1
  scalarCoherence : CellArenaLaws.Coherent cfg.keys after.cells after.holders
  freshHolders : OwnershipCounters.get cfg.keys after.holders before.cells.length = 2
  actualPayload : CellOwners.lookup after.cells before.cells.length = some (.strong (cfg.handles .first))
  targetOwners : OwnershipCounters.get targetKeys after.owners .first = 1
  actualPayloadOwners : CellOwners.cellCount (cfg.handles .first) after.cells = 1
  exactCapsule : (after.tasks who).callback = some (entryCapsule .first .guest (releasePrefix cfg who remaining cell before))

/-- The only count premises describe the ORIGINAL source heap: one holder of
the popped scalar and one actual strong payload owner. Fresh counts follow
from source coherence and real detachment/allocation, at any arena frontier. -/
theorem owned_public_last_release_derives_the_fresh_entry
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (cell : Nat)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences cell (roots before) = 1)
    (lastOwner : CellOwners.cellCount (cfg.handles .first) before.cells = 1)
    (inactive : (before.rows .first).active = none) :
    ∃ after, FreshPublicEntry cfg who before remaining cell after := by
  have scalarOne := (owned.counted cell).trans lastHolder
  have objectOne := (owned.objects .first).trans lastOwner
  have alive : (before.rows .first).live = true := by
    simpa only [lastOwner,Nat.zero_lt_succ,true_or,decide_true] using owned.live .first
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨⟨⟨selected,idle⟩,_peer⟩,_queue⟩,_aliases⟩,_outer⟩ := accepted
  have selected := of_decide_eq_true selected
  have idle := Option.isNone_iff_eq_none.mp idle
  have sourcePhase := real_last_holder_release_prefix_keeps_a_coherent_arena cfg who before remaining cell owned.occupied loaded scalarOne
  have prefixSelected : (releasePrefix cfg who remaining cell before).selected = who := selected
  have prefixAlive : ((releasePrefix cfg who remaining cell before).rows .first).live = true := alive
  have prefixInactive : ((releasePrefix cfg who remaining cell before).rows .first).active = none := inactive
  have prefixIdle : ((releasePrefix cfg who remaining cell before).tasks (releasePrefix cfg who remaining cell before).selected).callback = none := by
    simpa only [releasePrefix,debtInput,setTask,selected,↓reduceIte] using idle
  obtain ⟨after,entered⟩ := idle_live_first_target_entry_is_total cfg _ prefixIdle prefixInactive prefixAlive
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest _ after entered
  have fresh := actual_entry_derives_two_holders_for_its_fresh_invocation cfg .first .guest _ after sourcePhase.1 entered
  have stored := (actual_entry_stores_its_exact_ticket_and_capsule cfg .first .guest _ after entered).2
  rw [prefixSelected] at stored
  have counterZero : OwnershipCounters.get targetKeys (releasePrefix cfg who remaining cell before).owners .first = 0 := by
    simp only [releasePrefix,OwnershipCounters.get,Views.erased_key_falls_through,Option.getD_none]
  have actualZero : CellOwners.cellCount (cfg.handles .first) (releasePrefix cfg who remaining cell before).cells = 0 := by
    have balance := CellOwners.replacing_cell_changes_only_its_value_ownership before.cells cell
      (.strong (cfg.handles .first)) none (cfg.handles .first) loaded
    simp only [lastOwner,CellOwners.entryOwns,WeakSlots.owns,↓reduceIte] at balance
    change CellOwners.cellCount (cfg.handles .first) (before.cells.set cell none) = 0
    omega
  refine ⟨after,?_,footprint,?_,actual_entry_keeps_scalar_arena_coherence cfg .first .guest _ after sourcePhase.1 entered,
    ?_,?_,?_,?_,stored⟩
  · rw [public_final_holder_and_owner_pop_is_actual_entry cfg who before remaining cell available removed loaded scalarOne objectOne inactive]
    exact entered
  · rw [footprint.arena,List.length_append,List.length_cons,List.length_nil,sourcePhase.2.1]
  · simpa only [sourcePhase.2.1] using fresh.1
  · simpa only [sourcePhase.2.1] using fresh.2.1
  · rw [footprint.owners,counterZero]
    rfl
  · rw [footprint.arena,CellOwners.table_count_append,actualZero]
    simp only [CellOwners.cellCount,WeakSlots.owns,↓reduceIte,Nat.add_zero,Nat.zero_add]

end PerlLocal.MultiTargetSingletonEntryOwnership
