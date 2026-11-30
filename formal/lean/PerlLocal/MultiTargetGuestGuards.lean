import PerlLocal.MultiTargetGuestPeers

/-! Guard/capsule contracts at actual guest boundaries. These are proof
predicates over the current shared arena, not extra runtime validation scans. -/
namespace PerlLocal.MultiTargetGuestGuards
open MultiTargetFinalization MultiTargetSingletonPop MultiTargetSingletonEntryOwnership
open MultiTargetSingletonInitialBody MultiTargetSingletonRetirement
open MultiTargetGuestControl MultiTargetGuestPeers
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def capsuleAt (source : State) : MultiTargetGuestControl.Phase → Option Capsule
  | .entered => some (entryCapsule .first .guest source)
  | .registered => some (registeredCap source)
  | .observed => some (observedCap source)
  | .cleared => some (clearedCap source)
  | .returned => none

theorem every_actual_phase_has_its_exact_selected_capsule_and_guard
    (cfg : Config) (source entered drained : State) (phase : MultiTargetGuestControl.Phase)
    (actual : beginEpisode cfg .first .guest source = some entered) :
    ((stateAt cfg source entered drained phase).tasks source.selected).callback = capsuleAt source phase ∧
      ((stateAt cfg source entered drained phase).rows .first).active =
        if phase.isReturned then none else some (entryTicket source) := by
  have stored := actual_entry_stores_its_exact_ticket_and_capsule cfg .first .guest source entered actual
  cases phase with
  | entered => exact ⟨stored.2,stored.1⟩
  | registered | observed | cleared =>
    refine ⟨?_,stored.1⟩
    simp only [stateAt,capsuleAt,registered,observed,cleared,MultiTargetCallback.setCapsule,setTask,↓reduceIte]
  | returned =>
    simp only [stateAt,capsuleAt,retireAndReturn,setTask,setRow,MultiTargetGuestControl.Phase.isReturned,↓reduceIte,and_self]

def capsuleContract (cfg : Config) (state : State) (who : Fin 2) (cap : Capsule) : Bool :=
  MultiTargetCallback.associated cfg state who cap && MultiTargetInvariant.observerBound state cap.control.weakArgument &&
    decide (cap.control.weakArgument = (state.tasks who).argumentObserver ∧ cap.control.next ≤ 2 ∧ cap.control.argumentFrames = [] ∧ cap.control.waiting = none ∧
      cap.control.arguments = if cap.control.next < 2 then cap.control.invocation.toList else []) &&
    match cap.mode with
    | .starting => cap.control.awaitingStart && !cap.control.paused && decide (cap.control.next = 0)
    | .running => !cap.control.awaitingStart && !cap.control.paused
    | .waiting request | .answered request =>
      !cap.control.awaitingStart && cap.control.paused && decide (cap.control.next = 1) && MultiTargetInvariant.requestAligned cfg state who cap request

theorem valid_source_supplies_each_actual_capsule_contract
    (cfg : Config) (before : State) (who : Fin 2) (cap : Capsule)
    (valid : MultiTargetInvariant.Valid cfg before)
    (callback : (before.tasks who).callback = some cap) :
    capsuleContract cfg before who cap = true := by
  have all := ((Bool.and_eq_true _ _).mp valid.guards).2
  have contract := List.all_eq_true.mp all who (every_task_is_in_the_two_task_inventory who)
  simp only [callback] at contract
  exact contract

theorem allocated_observer_bounds_survive_arena_growth
    (before after : State) (observer : Option Nat)
    (growth : before.cells.length ≤ after.cells.length)
    (bounded : MultiTargetInvariant.observerBound before observer = true) :
    MultiTargetInvariant.observerBound after observer = true := by
  cases observer with
  | none => rfl
  | some cell =>
    have inside := of_decide_eq_true bounded
    exact decide_eq_true (by omega)

theorem unchanged_capsule_contract_survives_with_current_association
    (cfg : Config) (before after : State) (who : Fin 2) (cap : Capsule)
    (original : capsuleContract cfg before who cap = true)
    (associated : MultiTargetCallback.associated cfg after who cap = true)
    (growth : before.cells.length ≤ after.cells.length)
    (sameObserver : (after.tasks who).argumentObserver = (before.tasks who).argumentObserver)
    (sameRequests : after.nextRequest = before.nextRequest) :
    capsuleContract cfg after who cap = true := by
  have original := original
  simp only [capsuleContract,Bool.and_eq_true] at original ⊢
  refine ⟨⟨⟨associated,allocated_observer_bounds_survive_arena_growth before after cap.control.weakArgument growth original.1.1.2⟩,?_⟩,?_⟩
  · simpa only [sameObserver] using original.1.2
  · cases mode : cap.mode <;>
      simpa only [mode,MultiTargetInvariant.requestAligned,sameRequests] using original.2

theorem each_actual_phase_preserves_the_entire_foreign_capsule_contract
    (cfg : Config) (who peer : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase) (cap : Capsule)
    (valid : MultiTargetInvariant.Valid cfg before)
    (selected : before.selected = who) (different : peer ≠ who)
    (inactive : (before.rows .first).active = none)
    (callback : (before.tasks peer).callback = some cap)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    capsuleContract cfg (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) peer cap = true := by
  have original := valid_source_supplies_each_actual_capsule_contract cfg before peer cap valid callback
  have preserved := each_guest_phase_preserves_the_foreign_capsule_and_actual_association cfg who peer before remaining outgoing entered children drained phase cap valid selected different inactive callback loaded lastHolder plain actual cleanup
  have metadata := each_actual_guest_phase_has_the_original_frontier_and_history_effects cfg who before remaining outgoing entered children drained phase selected actual cleanup
  exact unchanged_capsule_contract_survives_with_current_association cfg before _ peer cap original preserved.2.1
    (by rw [metadata.arenaLength]; omega) (congrArg Task.argumentObserver preserved.1) metadata.nextRequest

theorem actual_entry_supplies_its_complete_capsule_contract
    (cfg : Config) (source entered : State)
    (bounded : MultiTargetInvariant.observerBound source (source.tasks source.selected).argumentObserver = true)
    (actual : beginEpisode cfg .first .guest source = some entered) :
    capsuleContract cfg entered source.selected (entryCapsule .first .guest source) = true := by
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest source entered actual
  have associated := (actual_entry_supplies_the_readonly_argument_and_association cfg source entered actual).2.1
  have growth : source.cells.length ≤ entered.cells.length := by
    rw [footprint.arena,List.length_append,List.length_cons,List.length_nil]
    omega
  have observer := allocated_observer_bounds_survive_arena_growth source entered _ growth bounded
  unfold capsuleContract
  rw [associated]
  simp only [Bool.true_and,entryCapsule,footprint.selectedObserver,
    observer,decide_true,and_self,Option.toList_some,List.append_nil,Bool.not_false,Bool.and_self]
  simp

theorem every_actual_body_capsule_has_its_complete_current_contract
    (cfg : Config) (source entered : State) (phase : MultiTargetGuestControl.Phase) (cap : Capsule)
    (body : phase ≠ .returned)
    (bounded : MultiTargetInvariant.observerBound source (source.tasks source.selected).argumentObserver = true)
    (actual : beginEpisode cfg .first .guest source = some entered)
    (capsule : capsuleAt source phase = some cap) :
    capsuleContract cfg (stateAt cfg source entered entered phase) source.selected cap = true := by
  have original := actual_entry_supplies_its_complete_capsule_contract cfg source entered bounded actual
  have associated := (actual_entry_supplies_the_readonly_argument_and_association cfg source entered actual).2.1
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest source entered actual
  have freshBound : MultiTargetInvariant.observerBound entered (some source.cells.length) = true := by
    apply decide_eq_true
    rw [footprint.arena,List.length_append,List.length_cons,List.length_nil]
    omega
  have currentAssociation : MultiTargetCallback.associated cfg (stateAt cfg source entered entered phase) source.selected cap = true := by
    cases phase with
    | returned => exact False.elim (body rfl)
    | entered | registered | observed | cleared =>
      simp only [capsuleAt,Option.some.injEq] at capsule
      subst cap
      exact associated
  cases phase with
  | returned => exact False.elim (body rfl)
  | entered =>
    have same := Option.some.inj capsule
    subst cap
    exact original
  | registered | observed | cleared =>
    simp only [capsuleAt,Option.some.injEq] at capsule
    subst cap
    have oldBound := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp original).1).1).2
    unfold capsuleContract
    rw [currentAssociation]
    simp only [Bool.true_and]
    simp only [stateAt,cleared,clearStage,observed,registered,registeredCap,observedCap,clearedCap,
      MultiTargetCallback.setCapsule,setTask,↓reduceIte,entryCapsule,footprint.selectedObserver,
      MultiTargetInvariant.observerBound,decide_true,and_self,Option.toList_some,Bool.not_false,Bool.and_self] at oldBound freshBound ⊢
    first | simpa using oldBound | simpa using freshBound

theorem every_actual_guest_phase_preserves_guards_and_capsules
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : MultiTargetGuestControl.Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (available : MultiTargetGuest.available cfg who before = true)
    (inactive : (before.rows .first).active = none)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    MultiTargetInvariant.guardsAndCapsules cfg (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) = true := by
  let source := releasePrefix cfg who remaining outgoing before
  let current := stateAt cfg source entered drained phase
  have accepted := available
  simp only [MultiTargetGuest.available,Bool.and_eq_true] at accepted
  have selected := of_decide_eq_true accepted.1.1.1.1.1
  have idle := Option.isNone_iff_eq_none.mp accepted.1.1.1.1.2
  have sourceSelected : source.selected = who := selected
  have metadata := each_actual_guest_phase_has_the_original_frontier_and_history_effects cfg who before remaining outgoing entered children drained phase selected actual cleanup
  have framed := each_guest_phase_keeps_the_other_row_and_unselected_tasks cfg who before remaining outgoing entered children drained phase selected actual cleanup
  have saved := every_actual_phase_has_its_exact_selected_capsule_and_guard cfg source entered drained phase actual
  have ownSlot : (current.tasks who).callback = capsuleAt source phase := by simpa only [sourceSelected] using saved.1
  have freshMember : before.nextTicket ∈ current.dispatched := by
    rw [metadata.dispatched]
    exact List.mem_append_right _ List.mem_cons_self
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro target member
    cases target with
    | first =>
      change (match (current.rows .first).active with
        | none => true
        | some ticket => match (current.tasks ticket.task).callback with
          | none => false
          | some cap => decide (cap.target = .first ∧ cap.control.ticket = ticket.identity ∧ cap.control.task = ticket.task ∧ ticket.identity ∈ current.dispatched)) = true
      rw [saved.2]
      cases phase <;> simp only [MultiTargetGuestControl.Phase.isReturned,Bool.false_eq_true,↓reduceIte,entryTicket,sourceSelected,ownSlot,capsuleAt,
        entryCapsule,registeredCap,observedCap,clearedCap,source,releasePrefix,debtInput,setTask,selected,
        freshMember,and_self,decide_true]
    | second =>
      have old := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.guards).1 .second (List.mem_cons_of_mem _ List.mem_cons_self)
      change (match (current.rows .second).active with
        | none => true
        | some ticket => match (current.tasks ticket.task).callback with
          | none => false
          | some cap => decide (cap.target = .second ∧ cap.control.ticket = ticket.identity ∧ cap.control.task = ticket.task ∧ ticket.identity ∈ current.dispatched)) = true
      rw [framed.1]
      cases active : (before.rows .second).active with
      | none => rfl
      | some ticket =>
        simp only [active] at old ⊢
        cases callback : (before.tasks ticket.task).callback with
        | none => simp only [callback] at old; cases old
        | some cap =>
          simp only [callback] at old
          have facts := of_decide_eq_true old
          have different : ticket.task ≠ who := by intro same; rw [same,idle] at callback; cases callback
          rw [framed.2 ticket.task different,callback]
          exact decide_eq_true ⟨facts.1,facts.2.1,facts.2.2.1,by rw [metadata.dispatched]; exact List.mem_append_left _ facts.2.2.2⟩
  · apply List.all_eq_true.mpr
    intro task _member
    cases callback : (current.tasks task).callback with
    | none => rfl
    | some cap =>
      change capsuleContract cfg current task cap = true
      by_cases own : task = who
      · subst task
        have actualCapsule : capsuleAt source phase = some cap := ownSlot.symm.trans callback
        have body : phase ≠ .returned := by intro same; subst phase; cases actualCapsule
        have sourceDomain := valid.domain
        simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at sourceDomain
        have taskDomain := List.all_eq_true.mp sourceDomain.1.2 who (every_task_is_in_the_two_task_inventory who)
        simp only [Bool.and_eq_true] at taskDomain
        have oldBound := taskDomain.1.1.1.1
        have bounded : MultiTargetInvariant.observerBound source (source.tasks source.selected).argumentObserver = true := by
          simpa only [MultiTargetInvariant.observerBound,source,releasePrefix,debtInput,setTask,selected,↓reduceIte,List.length_set] using oldBound
        have contract := every_actual_body_capsule_has_its_complete_current_contract cfg source entered phase cap body bounded actual actualCapsule
        rw [sourceSelected] at contract
        cases phase with
        | returned => exact False.elim (body rfl)
        | entered | registered | observed | cleared => exact contract
      · have originalCallback : (before.tasks task).callback = some cap := by rw [← framed.2 task own]; exact callback
        exact each_actual_phase_preserves_the_entire_foreign_capsule_contract cfg who task before remaining outgoing entered children drained phase cap valid selected own inactive originalCallback loaded lastHolder plain actual cleanup

end PerlLocal.MultiTargetGuestGuards
