import PerlLocal.MultiTargetGuest
import PerlLocal.MultiTargetSingletonEntry

/-! Generic public final-position removal and its actual transient release debt.
Cell IDs, selected task, arena size/frontier and unrelated roots are arbitrary. -/
namespace PerlLocal.MultiTargetSingletonPop
open MultiTargetFinalization MultiTargetSingleton
set_option autoImplicit false

/-- The real removed holder is about to be consumed by dropCell. Its counter
has not decremented yet. This state is a release prefix, not guest quiescence. -/
def debtInput (who : Fin 2) (remaining : List (Option Nat)) (before : State) : State :=
  setTask before who { before.tasks who with context := { (before.tasks who).context with
    cells := remaining,releases := [] } }

theorem actual_public_pop_decomposes_at_its_release_input
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (cell : Nat)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some cell)) :
    MultiTargetGuest.pop cfg who before = dropCell cfg .guest cell (debtInput who remaining before) := by
  simp only [MultiTargetGuest.pop,available,↓reduceIte,removed,Bind.bind,Option.bind_some,
    MultiTargetGuest.drainOne,setTask,↓reduceIte,Option.toList_some,debtInput]
  congr 1
  congr 1
  funext query
  by_cases same : query = who
  · subst query; simp only [↓reduceIte]
  · simp only [same,↓reduceIte]

theorem public_pop_has_the_reference_scalar_release_result
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (cell : Nat)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles .first))) :
    (MultiTargetGuest.pop cfg who before).map (runtime cfg who) =
      MixedLifetimeFinalization.dropCell (config cfg) cell (runtime cfg who (debtInput who remaining before)) := by
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨⟨⟨selected,idle⟩,_peer⟩,_queue⟩,_aliases⟩,_outer⟩ := accepted
  have selected := of_decide_eq_true selected
  have idle := Option.isNone_iff_eq_none.mp idle
  rw [actual_public_pop_decomposes_at_its_release_input cfg who before remaining cell available removed]
  have bridge := MultiTargetSingletonEntry.scalar_drop_commutes_including_failures cfg cell (debtInput who remaining before)
    (by
      intro _inactive
      simpa only [debtInput,setTask,selected,↓reduceIte] using idle)
    (by
      intro handle actual
      change CellOwners.lookup before.cells cell = some (.strong handle) at actual
      rw [loaded] at actual
      cases actual
      rfl)
  simpa only [debtInput,setTask,selected] using bridge

/-- Removing one actual position creates one scalar-holder release debt. Saved
frames, duplicate positions, canonical children and peer roots remain counted. -/
theorem final_position_removal_has_exactly_one_actual_holder_debt
    (who : Fin 2) (before : State) (remaining : List (Option Nat)) (cell : Nat)
    (empty : (before.tasks who).context.releases = [])
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some cell)) :
    ∀ query, OwnershipCounters.occurrences query (roots before) =
      OwnershipCounters.occurrences query (roots (debtInput who remaining before)) + if query = cell then 1 else 0 := by
  have sequence := StructuralArrayLifetimeLaws.removeLast_returns_the_actual_front_and_last _ _ _ removed
  have localDelta (query : Nat) :
      OwnershipCounters.occurrences query (before.tasks who).roots =
        OwnershipCounters.occurrences query
          ({ before.tasks who with context := { (before.tasks who).context with cells := remaining,releases := [] } } :
            MultiTargetFinalization.Task).roots + if query = cell then 1 else 0 := by
    simp only [MultiTargetFinalization.Task.roots,StructuralArrayLifetime.Context.roots,sequence,empty,
      List.filterMap_append,List.filterMap_cons,List.filterMap_nil,id,CounterRelease.occurrences_append,
      OwnershipCounters.occurrences,List.append_nil]
    omega
  have alternatives : who = 0 ∨ who = 1 := by
    rcases who with ⟨value,bounded⟩
    rcases value with _ | (_ | remaining)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have impossible : False := by omega
      exact False.elim impossible
  rcases alternatives with rfl | rfl
  all_goals
    intro query
    have actual := localDelta query
    simp only [roots,debtInput,setTask,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      CounterRelease.occurrences_append,show (0 : Fin 2) ≠ 1 by decide,show (1 : Fin 2) ≠ 0 by decide,↓reduceIte]
    dsimp only at actual
    omega

/-- The cache still includes exactly that real outgoing holder at this prefix.
The equation comes from source ownership, not from an endpoint assumption. -/
theorem source_counted_ownership_supplies_the_release_debt_equation
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (cell : Nat)
    (counted : ∀ query, OwnershipCounters.get cfg.keys before.holders query = OwnershipCounters.occurrences query (roots before))
    (empty : (before.tasks who).context.releases = [])
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some cell)) :
    ∀ query, OwnershipCounters.get cfg.keys (debtInput who remaining before).holders query =
      OwnershipCounters.occurrences query (roots (debtInput who remaining before)) + if query = cell then 1 else 0 := by
  intro query
  change OwnershipCounters.get cfg.keys before.holders query = _
  rw [counted]
  exact final_position_removal_has_exactly_one_actual_holder_debt who before remaining cell empty removed query

end PerlLocal.MultiTargetSingletonPop
