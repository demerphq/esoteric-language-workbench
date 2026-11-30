import PerlLocal.MultiTargetSingleton

/-! First-target entry and release correspondence. These compare actual
operations, not a reconstructed endpoint or independent per-target heap. -/
namespace PerlLocal.MultiTargetSingletonEntry
open MultiTargetFinalization MultiTargetSingleton

/-- Installing a guard changes control, not the live weak registry. -/
theorem guard_installation_keeps_the_projected_registry
    (cfg : Config) (before : State) (ticket : MixedLifetimeFinalization.Ticket 2) :
    weakAlive cfg (setRow before .first { before.rows .first with active := some ticket }) =
      weakAlive cfg before := by
  funext handle
  unfold weakAlive setRow
  cases resolved : MultiTargetFinalization.resolve cfg handle with
  | none => rfl
  | some target => cases target <;> simp only [reduceCtorEq,↓reduceIte]

/-- Entry is compared from the selected idle task. Unsupported active-target
entry and dead-target allocation agree as well as a successful fresh episode. -/
theorem first_target_entry_commutes
    (cfg : Config) (before : State)
    (idle : (before.tasks before.selected).callback = none) :
    (beginEpisode cfg .first .guest before).map (runtime cfg before.selected) =
      MixedLifetimeFinalization.beginEpisode (config cfg) (runtime cfg before.selected before) := by
  have registry : (memory cfg before).registry (cfg.handles .first) = (before.rows .first).live := by
    simp only [memory,weakAlive,admitted_full_handles_resolve_to_their_own_target_rows]
  simp only [beginEpisode,MixedLifetimeFinalization.beginEpisode,runtime,idle,
    Option.map_none,Option.getD_none,Option.isSome_none,Bool.or_false,
    or_false,not_false_eq_true,ne_eq,eq_self,not_true_eq_false,false_or]
  cases active : (before.rows .first).active with
  | some ticket => simp only [active,Option.isSome_some,↓reduceIte,true_or,Option.map_none]
  | none =>
      simp only [active,Option.isSome_none,Bool.false_eq_true,false_or,↓reduceIte]
      simp only [fresh,acquireValue,admitted_full_handles_resolve_to_their_own_target_rows,
        MixedLifetime.fresh,MixedLifetime.acquireValue,config,registry,eq_self,true_and,
        Bind.bind,Option.bind_some]
      cases alive : (before.rows .first).live with
      | false => simp only [Bool.false_eq_true,↓reduceIte,Option.map_none,Option.bind_none]
      | true =>
          simp only [↓reduceIte,Option.bind_some,Option.map_some]
          simp only [runtime,setTask,setRow,entryCapsule,entryTicket,↓reduceIte,
            Option.map_some,Option.getD_some,memory,owner_acquire_commutes_with_singleton_projection]
          -- Remaining equalities concern pure registry/task projections and
          -- the already checked canonical text-label observation.
          have eventAgreement := entry_observation_agrees_for_every_canonical_payload cfg before before.selected
          simp only [memory] at eventAgreement
          rw [← eventAgreement]
          congr 3
          · funext handle
            unfold weakAlive
            cases resolved : MultiTargetFinalization.resolve cfg handle with
            | none => rfl
            | some target => cases target <;> simp only [reduceCtorEq,↓reduceIte,alive]
          · funext query
            by_cases same : query = before.selected
            · subst query; simp only [↓reduceIte]; rfl
            · simp only [same,↓reduceIte]

/-- An active first episode can release its own invocation without requiring
an idle callback slot. Only a genuinely new entry needs that slot available. -/
theorem first_target_dispatch_commutes
    (cfg : Config) (before : State)
    (entryAvailable : (before.rows .first).active = none → (before.tasks before.selected).callback = none) :
    (dispatch cfg .guest (.strong (cfg.handles .first)) before).map (runtime cfg before.selected) =
      MixedLifetimeFinalization.dispatch (config cfg) (.strong (cfg.handles .first))
        (runtime cfg before.selected before) := by
  have projection := owner_release_commutes_with_singleton_projection before.owners
  cases released : OwnershipCounters.release targetKeys before.owners .first with
  | none =>
      simp only [released,Option.map_none] at projection
      simp only [dispatch,ReferentDispatch.release,admitted_full_handles_resolve_to_their_own_target_rows,
        released,Bind.bind,Option.bind_some,Option.bind_none,Option.map_none,
        MixedLifetimeFinalization.dispatch,config,↓reduceIte,runtime,memory,← projection]
  | some pair =>
      rcases pair with ⟨counter,last⟩
      simp only [released,Option.map_some] at projection
      simp only [dispatch,ReferentDispatch.release,admitted_full_handles_resolve_to_their_own_target_rows,
        released,Bind.bind,Option.bind_some,MixedLifetimeFinalization.dispatch,config,↓reduceIte]
      change _ = ((OwnershipCounters.release TargetLifetime.encoding (firstOwners before.owners) ()).bind fun (objects,last) =>
        if last then
          if (before.rows .first).active.isSome then some { runtime cfg before.selected before with memory := { memory cfg before with objects } }
          else MixedLifetimeFinalization.beginEpisode (config cfg) { runtime cfg before.selected before with memory := { memory cfg before with objects } }
        else some { runtime cfg before.selected before with memory := { memory cfg before with objects } })
      rw [← projection]
      simp only [Option.bind_some]
      cases last with
      | false => rfl
      | true =>
          by_cases inactive : (before.rows .first).active = none
          · simp only [inactive,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
            exact first_target_entry_commutes cfg { before with owners := counter } (entryAvailable inactive)
          · have active : (before.rows .first).active.isSome = true := by
              cases present : (before.rows .first).active with
              | none => exact False.elim (inactive present)
              | some ticket => rfl
            simp only [active,↓reduceIte,Option.map_some]
            rfl

/-- The actual scalar drop agrees, including holder underflow, a missing final
payload, nonfinal aliases, own-active suppression and real episode entry.
The selected scalar may contain only plain values or the singleton target. -/
theorem scalar_drop_commutes_including_failures
    (cfg : Config) (cell : Nat) (before : State)
    (entryAvailable : (before.rows .first).active = none → (before.tasks before.selected).callback = none)
    (admitted : ∀ handle, CellOwners.lookup before.cells cell = some (.strong handle) → handle = cfg.handles .first) :
    (dropCell cfg .guest cell before).map (runtime cfg before.selected) =
      MixedLifetimeFinalization.dropCell (config cfg) cell (runtime cfg before.selected before) := by
  simp only [dropCell,MixedLifetimeFinalization.dropCell]
  change ((CellArenaLaws.kernel cfg.keys before.holders cell before.cells).bind fun detached =>
    match detached.detached with
    | none => some { before with cells := detached.storage,holders := detached.holders }
    | some value => dispatch cfg .guest value { before with cells := detached.storage,holders := detached.holders }).map
      (runtime cfg before.selected) = _
  have detached := scalar_detach_commutes_including_failures cfg cell before
  change _ = ((MixedLifetime.detach (config cfg) cell (memory cfg before)).bind fun (updated,old) =>
    match old with
    | none => some { runtime cfg before.selected before with memory := updated }
    | some value => MixedLifetimeFinalization.dispatch (config cfg) value { runtime cfg before.selected before with memory := updated })
  rw [detached]
  cases released : CellArenaLaws.kernel cfg.keys before.holders cell before.cells with
  | none => rfl
  | some result =>
      simp only [Option.map_some,Bind.bind,Option.bind_some]
      cases outgoing : result.detached with
      | none => rfl
      | some value =>
          cases value with
          | undef | text _ | weak _ => rfl
          | strong handle =>
              have loaded : CellOwners.lookup before.cells cell = some (.strong handle) := by
                have actual := HolderDetach.successful_detachment_storage_cases cfg.keys before.holders cell before.cells
                  CellOwners.lookup (fun cells location => cells.set location none) result released
                rcases actual with nonfinal | ⟨value,detached,loaded,_⟩
                · rw [outgoing] at nonfinal; cases nonfinal.1
                · rw [outgoing] at detached
                  cases detached
                  exact loaded
              have same := admitted handle loaded
              subst handle
              exact first_target_dispatch_commutes cfg { before with cells := result.storage,holders := result.holders } entryAvailable

end PerlLocal.MultiTargetSingletonEntry
