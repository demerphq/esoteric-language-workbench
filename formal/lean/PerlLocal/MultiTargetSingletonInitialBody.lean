import PerlLocal.MultiTargetSingletonEntryOwnership
import PerlLocal.MultiTargetSingletonClear

/-! Register and execute the default body from an ACTUAL coherent entry.
Only metadata/control is described here; no task owns a heap snapshot. -/
namespace PerlLocal.MultiTargetSingletonInitialBody
open MultiTargetFinalization MultiTargetSingletonEntryOwnership
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def registeredCap (source : State) : Capsule :=
  { entryCapsule .first .guest source with
    mode := .running
    control := { (entryCapsule .first .guest source).control with awaitingStart := false } }
def observedCap (source : State) : Capsule :=
  { registeredCap source with control := { (registeredCap source).control with weakArgument := some source.cells.length,next := 1 } }
def clearedCap (source : State) : Capsule :=
  { observedCap source with control := { (observedCap source).control with arguments := [],next := 2 } }

def registered (source entered : State) : State :=
  MultiTargetCallback.setCapsule entered source.selected (registeredCap source)
def observed (source entered : State) : State :=
  let current := registered source entered
  setTask current source.selected { current.tasks source.selected with
    callback := some (observedCap source),argumentObserver := some source.cells.length }

theorem actual_entry_supplies_the_readonly_argument_and_association
    (cfg : Config) (source entered : State)
    (completed : beginEpisode cfg .first .guest source = some entered) :
    writable entered source.cells.length = false ∧
    MultiTargetCallback.associated cfg entered source.selected (entryCapsule .first .guest source) = true ∧
    entered.selected = source.selected := by
  have exactControl := actual_entry_stores_its_exact_ticket_and_capsule cfg .first .guest source entered completed
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules
    cfg .first .guest source entered completed
  have readonly : entered.readonly = source.cells.length :: source.readonly := by
    unfold beginEpisode at completed
    split at completed
    · cases completed
    · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
      obtain ⟨allocated,_allocated,completed⟩ := completed
      cases completed
      rfl
  have isReadonly : writable entered source.cells.length = false := by
    simp only [writable,readonly,List.contains_cons,show (source.cells.length == source.cells.length) = true from ReflBEq.rfl,
      Bool.true_or,Bool.not_true]
  have loaded : CellOwners.lookup entered.cells source.cells.length = some (.strong (cfg.handles .first)) := by
    rw [footprint.arena,CellOwners.lookup_append_new_cell]
    simp only [↓reduceIte]
  refine ⟨isReadonly,?_,footprint.selected⟩
  simp only [MultiTargetCallback.associated,exactControl.1,entryCapsule,entryTicket,loaded,isReadonly,
    Bool.not_false,decide_true,Bool.and_self,and_self]

theorem actual_entry_registers_the_default_callback
    (cfg : Config) (source entered : State)
    (completed : beginEpisode cfg .first .guest source = some entered) :
    MultiTargetCallback.start cfg source.selected entered = some (registered source entered) := by
  have stored := (actual_entry_stores_its_exact_ticket_and_capsule cfg .first .guest source entered completed).2
  have facts := actual_entry_supplies_the_readonly_argument_and_association cfg source entered completed
  simp only [MultiTargetCallback.start,stored,facts.2.1,facts.2.2,
    ↓reduceIte,decide_true,Bool.true_and,Bind.bind,Option.bind_some,registered,registeredCap]
  rfl

theorem actual_registered_callback_observes_its_fresh_argument
    (cfg : Config) (source entered : State)
    (completed : beginEpisode cfg .first .guest source = some entered) :
    MultiTargetCallback.tick cfg source.selected (registered source entered) = some (observed source entered) := by
  have facts := actual_entry_supplies_the_readonly_argument_and_association cfg source entered completed
  have associated : MultiTargetCallback.associated cfg (registered source entered) source.selected (registeredCap source) = true := by
    change MultiTargetCallback.associated cfg entered source.selected (entryCapsule .first .guest source) = true
    exact facts.2.1
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules
    cfg .first .guest source entered completed
  have loaded : CellOwners.lookup entered.cells source.cells.length = some (.strong (cfg.handles .first)) := by
    rw [footprint.arena,CellOwners.lookup_append_new_cell]
    simp only [↓reduceIte]
  have stored : ((registered source entered).tasks source.selected).callback = some (registeredCap source) := by
    simp only [registered,MultiTargetCallback.setCapsule,setTask,↓reduceIte]
  have selected : (registered source entered).selected = source.selected := facts.2.2
  have currentLoaded : CellOwners.lookup (registered source entered).cells source.cells.length = some (.strong (cfg.handles .first)) := loaded
  simp only [MultiTargetCallback.tick,stored,associated,selected,decide_true,Bool.not_false,Bool.true_and,
    List.head?,currentLoaded,Bind.bind,Option.bind_some]
  simp only [registeredCap,entryCapsule,Bool.not_false,Bool.true_and,↓reduceIte,currentLoaded,Option.bind_some]
  rfl

def clearStage (cfg : Config) (source entered : State) : State :=
  { MultiTargetCallback.setCapsule (observed source entered) source.selected
      { observedCap source with control := { (observedCap source).control with arguments := [] } } with
    holders := Views.put (observed source entered).holders (cfg.keys.key source.cells.length) 1 }

def cleared (cfg : Config) (source entered : State) : State :=
  MultiTargetCallback.setCapsule (clearStage cfg source entered) source.selected (clearedCap source)

/-- The observed argument still has the two holders derived at entry. The
actual clear removes @_ without acquiring another copy of its payload. -/
theorem actual_default_clear_derives_its_single_remaining_holder
    (cfg : Config) (source entered : State)
    (coherent : CellArenaLaws.Coherent cfg.keys source.cells source.holders)
    (completed : beginEpisode cfg .first .guest source = some entered) :
    MultiTargetCallback.tick cfg source.selected (observed source entered) = some (cleared cfg source entered) ∧
    OwnershipCounters.get cfg.keys (cleared cfg source entered).holders source.cells.length = 1 := by
  have facts := actual_entry_supplies_the_readonly_argument_and_association cfg source entered completed
  have associated : MultiTargetCallback.associated cfg (observed source entered) source.selected (observedCap source) = true := by
    change MultiTargetCallback.associated cfg entered source.selected (entryCapsule .first .guest source) = true
    exact facts.2.1
  have selected : (observed source entered).selected = source.selected := facts.2.2
  have stored : ((observed source entered).tasks source.selected).callback = some (observedCap source) := by
    simp only [observed,setTask,↓reduceIte]
  have fresh := actual_entry_derives_two_holders_for_its_fresh_invocation cfg .first .guest source entered coherent completed
  have two : OwnershipCounters.get cfg.keys (observed source entered).holders source.cells.length = 2 := fresh.1
  have rawClear : MultiTargetCallback.clearArguments cfg source.selected 1 (observed source entered) = some (clearStage cfg source entered) :=
    MultiTargetSingletonClear.default_clear_has_an_actual_result cfg source.selected (observed source entered)
      (observedCap source) source.cells.length stored (by rfl) two
  refine ⟨?_,?_⟩
  · simp only [MultiTargetCallback.tick,stored,associated,selected,decide_true,Bool.true_and,
      Bind.bind,Option.bind_some]
    simp only [observedCap,registeredCap,entryCapsule,Bool.not_false,Bool.true_and,↓reduceIte,List.length_cons,List.length_nil]
    rw [rawClear]
    simp only [Option.bind_some,cleared,clearStage,MultiTargetCallback.setCapsule,setTask,↓reduceIte]
    rfl
  · change OwnershipCounters.get cfg.keys (Views.put (observed source entered).holders (cfg.keys.key source.cells.length) 1) source.cells.length = 1
    simp only [OwnershipCounters.get,Views.get_put_here,Option.getD_some]

/-- Read-only argument, ticket/guard and actual payload survive these body
instructions. The counts below follow actual entry and actual body effects. -/
theorem uninterrupted_default_body_keeps_argument_identity_and_roots
    (cfg : Config) (source entered : State)
    (coherent : CellArenaLaws.Coherent cfg.keys source.cells source.holders)
    (completed : beginEpisode cfg .first .guest source = some entered) :
    OwnershipCounters.get cfg.keys (registered source entered).holders source.cells.length = 2 ∧
    OwnershipCounters.get cfg.keys (observed source entered).holders source.cells.length = 2 ∧
    CellOwners.lookup (cleared cfg source entered).cells source.cells.length = some (.strong (cfg.handles .first)) ∧
    writable (cleared cfg source entered) source.cells.length = false ∧
    ((cleared cfg source entered).rows .first).active = some (entryTicket source) ∧
    ((cleared cfg source entered).tasks source.selected).callback = some (clearedCap source) ∧
    ((cleared cfg source entered).tasks source.selected).argumentObserver = some source.cells.length := by
  have fresh := actual_entry_derives_two_holders_for_its_fresh_invocation cfg .first .guest source entered coherent completed
  have facts := actual_entry_supplies_the_readonly_argument_and_association cfg source entered completed
  have guard := (actual_entry_stores_its_exact_ticket_and_capsule cfg .first .guest source entered completed).1
  refine ⟨fresh.1,fresh.1,fresh.2.1,facts.1,guard,?_,?_⟩
  · simp only [cleared,MultiTargetCallback.setCapsule,setTask,↓reduceIte]
  · simp only [cleared,clearStage,observed,MultiTargetCallback.setCapsule,setTask,↓reduceIte]

theorem actual_default_clear_keeps_complete_scalar_coherence
    (cfg : Config) (source entered : State)
    (coherent : CellArenaLaws.Coherent cfg.keys source.cells source.holders)
    (completed : beginEpisode cfg .first .guest source = some entered) :
    CellArenaLaws.Coherent cfg.keys (cleared cfg source entered).cells (cleared cfg source entered).holders := by
  have valid := actual_entry_keeps_scalar_arena_coherence cfg .first .guest source entered coherent completed
  have two := (actual_entry_derives_two_holders_for_its_fresh_invocation cfg .first .guest source entered coherent completed).1
  have release : OwnershipCounters.release cfg.keys entered.holders source.cells.length =
      some (Views.put entered.holders (cfg.keys.key source.cells.length) 1,false) := by
    simp only [OwnershipCounters.release,two]
  have detached := HolderDetach.nonfinal_release_keeps_storage cfg.keys entered.holders
    (Views.put entered.holders (cfg.keys.key source.cells.length) 1) source.cells.length entered.cells CellOwners.lookup
    (fun cells location => cells.set location none) release
  exact CellArenaLaws.successful_release_preserves_occupancy cfg.keys entered.holders entered.cells source.cells.length _ valid detached

/-- Compose original public-source ownership through real entry, registration,
observation and clear. No intermediate holder count is an admission premise. -/
theorem owned_public_release_runs_the_default_body_without_losing_invocation
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (cell : Nat)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (removed : StructuralArrayLifetime.removeLast (before.tasks who).context.cells = some (remaining,some cell))
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences cell (roots before) = 1)
    (lastOwner : CellOwners.cellCount (cfg.handles .first) before.cells = 1)
    (inactive : (before.rows .first).active = none) :
    ∃ entered, FreshPublicEntry cfg who before remaining cell entered ∧
      MultiTargetCallback.start cfg who entered = some (registered (releasePrefix cfg who remaining cell before) entered) ∧
      MultiTargetCallback.tick cfg who (registered (releasePrefix cfg who remaining cell before) entered) =
        some (observed (releasePrefix cfg who remaining cell before) entered) ∧
      MultiTargetCallback.tick cfg who (observed (releasePrefix cfg who remaining cell before) entered) =
        some (cleared cfg (releasePrefix cfg who remaining cell before) entered) ∧
      OwnershipCounters.get cfg.keys (cleared cfg (releasePrefix cfg who remaining cell before) entered).holders before.cells.length = 1 ∧
      observedArgumentAlive (cleared cfg (releasePrefix cfg who remaining cell before) entered) who = true ∧
      OwnershipCounters.get targetKeys (cleared cfg (releasePrefix cfg who remaining cell before) entered).owners .first = 1 ∧
      CellOwners.cellCount (cfg.handles .first) (cleared cfg (releasePrefix cfg who remaining cell before) entered).cells = 1 ∧
      CellArenaLaws.Coherent cfg.keys (cleared cfg (releasePrefix cfg who remaining cell before) entered).cells
        (cleared cfg (releasePrefix cfg who remaining cell before) entered).holders := by
  obtain ⟨entered,published⟩ := owned_public_last_release_derives_the_fresh_entry cfg who before remaining cell
    owned available removed loaded lastHolder lastOwner inactive
  have scalarOne := (owned.counted cell).trans lastHolder
  have objectOne := (owned.objects .first).trans lastOwner
  have decomposition := public_final_holder_and_owner_pop_is_actual_entry cfg who before remaining cell available removed loaded scalarOne objectOne inactive
  have actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining cell before) = some entered :=
    decomposition.symm.trans published.actual
  have sourcePhase := real_last_holder_release_prefix_keeps_a_coherent_arena cfg who before remaining cell owned.occupied loaded scalarOne
  have selected : (releasePrefix cfg who remaining cell before).selected = who := by
    have accepted := available
    simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
    exact of_decide_eq_true accepted.1.1.1.1.1
  have registeredStep := actual_entry_registers_the_default_callback cfg _ entered actual
  have observedStep := actual_registered_callback_observes_its_fresh_argument cfg _ entered actual
  have clearStep := actual_default_clear_derives_its_single_remaining_holder cfg _ entered sourcePhase.1 actual
  have stateFacts := uninterrupted_default_body_keeps_argument_identity_and_roots cfg _ entered sourcePhase.1 actual
  have completeCoherence := actual_default_clear_keeps_complete_scalar_coherence cfg _ entered sourcePhase.1 actual
  rw [selected] at registeredStep observedStep clearStep stateFacts
  refine ⟨entered,published,registeredStep,observedStep,clearStep.1,?_,?_,published.targetOwners,published.actualPayloadOwners,completeCoherence⟩
  · simpa only [sourcePhase.2.1] using clearStep.2
  · simp only [observedArgumentAlive,stateFacts.2.2.2.2.2.2]
    have payload := stateFacts.2.2.1
    simp only [sourcePhase.2.1] at payload ⊢
    rw [payload]
    rfl

end PerlLocal.MultiTargetSingletonInitialBody
