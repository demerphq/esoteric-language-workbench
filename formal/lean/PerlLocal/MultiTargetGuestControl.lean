import PerlLocal.MultiTargetSingletonOwnershipClosure

/-! Control metadata for the guest-return default path. These predicates are
separate from storage ownership and will be instantiated from valid control. -/
namespace PerlLocal.MultiTargetGuestControl
open MultiTargetFinalization MultiTargetSingletonPop MultiTargetSingletonEntryOwnership
open MultiTargetSingletonInitialBody MultiTargetSingletonRetirement
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

inductive Phase where
  | entered | registered | observed | cleared | returned
  deriving DecidableEq

def Phase.isReturned : Phase → Bool
  | .returned => true
  | _ => false

def stateAt (cfg : Config) (source entered drained : State) : Phase → State
  | .entered => entered
  | .registered => registered source entered
  | .observed => observed source entered
  | .cleared => cleared cfg source entered
  | .returned => retireAndReturn source drained

theorem actual_entry_records_one_new_ticket_and_keeps_request_metadata
    (cfg : Config) (source entered : State)
    (actual : beginEpisode cfg .first .guest source = some entered) :
    entered.nextTicket = source.nextTicket+1 ∧ entered.dispatched = source.dispatched ++ [source.nextTicket] ∧
    entered.returned = source.returned ∧ entered.nextRequest = source.nextRequest ∧
    entered.readonly = source.cells.length :: source.readonly := by
  unfold beginEpisode at actual
  split at actual
  · cases actual
  · simp only [Bind.bind,Option.bind_eq_some_iff] at actual
    obtain ⟨allocated,allocation,actual⟩ := actual
    have same := MultiTargetFinalizationLaws.a_successful_strong_allocation_has_one_current_arena_and_keyed_owner_delta cfg .first source allocated allocation
    subst allocated
    cases actual
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_plain_cleanup_keeps_the_allocated_arena_length
    (cfg : Config) (children : List Nat) (before after : State)
    (actual : MultiTargetCallback.releasePlainMany cfg children before = some after) :
    after.cells.length = before.cells.length := by
  have projected := MultiTargetSingleton.plain_child_release_commutes_including_failures cfg children before
  rw [actual,Option.map_some] at projected
  exact MixedLifetimeCallbackReturn.plain_batch_release_keeps_arena_length
    (MultiTargetSingleton.config cfg) children (MultiTargetSingleton.memory cfg before) (MultiTargetSingleton.memory cfg after) projected.symm

structure Metadata (who : Fin 2) (before current : State) (phase : Phase) : Prop where
  selected : current.selected = who
  nextTicket : current.nextTicket = before.nextTicket+1
  nextRequest : current.nextRequest = before.nextRequest
  dispatched : current.dispatched = before.dispatched ++ [before.nextTicket]
  returned : current.returned = if phase.isReturned then before.returned ++ [(.first,before.nextTicket,who)] else before.returned
  readonly : current.readonly = before.cells.length :: before.readonly
  arenaLength : current.cells.length = before.cells.length+1

/-- At every real callback boundary, the original frontier advances once;
only completion appends a return. Earlier request IDs and readonly flags remain. -/
theorem each_actual_guest_phase_has_the_original_frontier_and_history_effects
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : Phase)
    (selected : before.selected = who)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    Metadata who before (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) phase := by
  have records := actual_entry_records_one_new_ticket_and_keeps_request_metadata cfg _ entered actual
  simp only [releasePrefix,debtInput,setTask,List.length_set] at records
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest _ entered actual
  have frontier : (releasePrefix cfg who remaining outgoing before).cells.length = before.cells.length := List.length_set
  have entryLength : entered.cells.length = before.cells.length+1 := by
    rw [footprint.arena,List.length_append,List.length_cons,List.length_nil,frontier]
  have entrySelected : entered.selected = who := footprint.selected.trans selected
  cases phase with
  | entered => exact ⟨entrySelected,records.1,records.2.2.2.1,records.2.1,records.2.2.1,records.2.2.2.2,entryLength⟩
  | registered | observed | cleared =>
      exact ⟨entrySelected,records.1,records.2.2.2.1,records.2.1,records.2.2.1,records.2.2.2.2,entryLength⟩
  | returned =>
      have cleanup := cleanup rfl
      obtain ⟨cells,holders,same⟩ := cleanup.nonstorage
      have drainedLength := actual_plain_cleanup_keeps_the_allocated_arena_length cfg children _ drained cleanup.actual
      have originalLength : (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered).cells.length = entered.cells.length := List.length_set
      rw [originalLength,entryLength] at drainedLength
      refine ⟨?_,?_,?_,?_,?_,?_,drainedLength⟩
      all_goals simp only [stateAt,retireAndReturn,same,canonicalInput,invocationPrefix,cleared,clearStage,observed,registered,
        MultiTargetCallback.setCapsule,setRow,setTask,Phase.isReturned,↓reduceIte]
      · exact entrySelected
      · exact records.1
      · exact records.2.2.2.1
      · exact records.2.1
      · rw [records.2.2.1]
        simp only [releasePrefix,debtInput,setTask,selected]
      · exact records.2.2.2.2

theorem fresh_append_preserves_unique_bounded_ticket_history
    (tickets : List Nat) (next : Nat)
    (history : tickets.Pairwise (fun first second => first ≠ second) ∧ ∀ ticket, ticket ∈ tickets → ticket < next) :
    (tickets ++ [next]).Pairwise (fun first second => first ≠ second) ∧
      ∀ ticket, ticket ∈ tickets ++ [next] → ticket < next+1 := by
  refine ⟨List.pairwise_append.mpr ⟨history.1,List.pairwise_singleton _ _,?_⟩,?_⟩
  · intro earlier earlierMember later laterMember same
    have newTicket := List.mem_singleton.mp laterMember
    have below := history.2 earlier earlierMember
    omega
  · intro ticket member
    rcases List.mem_append.mp member with old | current
    · have below := history.2 ticket old
      omega
    · have same := List.mem_singleton.mp current
      omega

theorem actual_guest_phases_preserve_ticket_history_from_valid_control
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (selected : before.selected = who)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).dispatched.Pairwise (fun first second => first ≠ second) ∧
      ∀ ticket, ticket ∈ (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).dispatched →
        ticket < (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).nextTicket := by
  have metadata := each_actual_guest_phase_has_the_original_frontier_and_history_effects cfg who before remaining outgoing entered children drained phase selected actual cleanup
  rw [metadata.dispatched,metadata.nextTicket]
  exact fresh_append_preserves_unique_bounded_ticket_history before.dispatched before.nextTicket valid.history

theorem each_guest_phase_keeps_the_other_row_and_unselected_tasks
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : Phase)
    (selected : before.selected = who)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).rows .second = before.rows .second ∧
    ∀ task, task ≠ who → (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).tasks task = before.tasks task := by
  have sourceSelected : (releasePrefix cfg who remaining outgoing before).selected = who := selected
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest _ entered actual
  refine ⟨?_,?_⟩
  · have other : entered.rows .second = before.rows .second := footprint.otherRows .second (by decide)
    cases phase with
    | entered | registered | observed | cleared => exact other
    | returned =>
      obtain ⟨cells,holders,same⟩ := (cleanup rfl).nonstorage
      simpa only [stateAt,retireAndReturn,same,canonicalInput,invocationPrefix,cleared,clearStage,observed,registered,
        MultiTargetCallback.setCapsule,setRow,setTask,reduceCtorEq,↓reduceIte] using other
  · intro task different
    have other : entered.tasks task = before.tasks task := by
      have notSelected : task ≠ (releasePrefix cfg who remaining outgoing before).selected := by simpa only [sourceSelected] using different
      simpa only [releasePrefix,debtInput,setTask,different,↓reduceIte] using footprint.otherTasks task notSelected
    cases phase with
    | entered | registered | observed | cleared =>
      simpa only [stateAt,cleared,clearStage,observed,registered,
        MultiTargetCallback.setCapsule,setTask,sourceSelected,different,↓reduceIte] using other
    | returned =>
      obtain ⟨cells,holders,same⟩ := (cleanup rfl).nonstorage
      simpa only [stateAt,retireAndReturn,same,canonicalInput,invocationPrefix,cleared,clearStage,observed,registered,
        MultiTargetCallback.setCapsule,setRow,setTask,sourceSelected,different,↓reduceIte] using other

/-- The fresh episode is active at body boundaries and moves into completed
returns at finish. Dispatch order is not mistaken for completion order. -/
theorem actual_episode_partition_adds_the_fresh_ticket_once_at_each_phase
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : Phase)
    (selected : before.selected = who) (inactive : (before.rows .first).active = none)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    MultiTargetInvariant.episodeIdentities (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) =
      if phase.isReturned then MultiTargetInvariant.episodeIdentities before ++ [before.nextTicket]
      else before.nextTicket :: MultiTargetInvariant.episodeIdentities before := by
  have metadata := each_actual_guest_phase_has_the_original_frontier_and_history_effects cfg who before remaining outgoing entered children drained phase selected actual cleanup
  have other := (each_guest_phase_keeps_the_other_row_and_unselected_tasks cfg who before remaining outgoing entered children drained phase selected actual cleanup).1
  have guard := (actual_entry_stores_its_exact_ticket_and_capsule cfg .first .guest _ entered actual).1
  have active : ((stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).rows .first).active =
      if phase.isReturned then none else some (entryTicket (releasePrefix cfg who remaining outgoing before)) := by
    cases phase with
    | entered | registered | observed | cleared => exact guard
    | returned => simp only [stateAt,retireAndReturn,setRow,setTask,Phase.isReturned,↓reduceIte]
  simp only [MultiTargetInvariant.episodeIdentities,metadata.returned,other,active,inactive,
    List.filterMap_cons,List.filterMap_nil,Option.map_none,Option.map_some]
  cases completed : phase.isReturned <;>
    simp only [completed,Bool.false_eq_true,↓reduceIte,List.nil_append,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,entryTicket,releasePrefix,debtInput,setTask,Option.map_some,Option.map_none] <;> rfl

theorem actual_guest_phases_preserve_episode_publication_from_valid_control
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (selected : before.selected = who) (inactive : (before.rows .first).active = none)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    MultiTargetInvariant.publication (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) = true := by
  have metadata := each_actual_guest_phase_has_the_original_frontier_and_history_effects cfg who before remaining outgoing entered children drained phase selected actual cleanup
  have identities := actual_episode_partition_adds_the_fresh_ticket_once_at_each_phase cfg who before remaining outgoing entered children drained phase selected inactive actual cleanup
  have original := valid.publication
  simp only [MultiTargetInvariant.publication,Bool.and_eq_true] at original
  have pairwise := of_decide_eq_true original.1.1
  have length := of_decide_eq_true original.1.2
  have members := List.all_eq_true.mp original.2
  have below (identity : Nat) (member : identity ∈ MultiTargetInvariant.episodeIdentities before) : identity < before.nextTicket :=
    valid.history.2 identity (of_decide_eq_true (members identity member))
  let episodes := if phase.isReturned then MultiTargetInvariant.episodeIdentities before ++ [before.nextTicket]
    else before.nextTicket :: MultiTargetInvariant.episodeIdentities before
  have unique : episodes.Pairwise (fun first second => first ≠ second) := by
    cases returning : phase.isReturned with
    | false =>
        simp only [episodes,returning,Bool.false_eq_true,↓reduceIte]
        apply List.pairwise_cons.mpr
        refine ⟨?_,pairwise⟩
        intro old member same
        have bound := below old member
        omega
    | true =>
        simp only [episodes,returning,↓reduceIte]
        apply List.pairwise_append.mpr
        refine ⟨pairwise,List.pairwise_singleton _ _,?_⟩
        intro old member new fresh same
        have bound := below old member
        have actualNew := List.mem_singleton.mp fresh
        omega
  have counted : episodes.length = (before.dispatched ++ [before.nextTicket]).length := by
    cases returning : phase.isReturned <;>
      simp only [episodes,returning,Bool.false_eq_true,↓reduceIte,List.length_append,List.length_cons,List.length_nil,length,Nat.add_comm]
  have included : episodes.all (fun identity => decide (identity ∈ before.dispatched ++ [before.nextTicket])) = true := by
    apply List.all_eq_true.mpr
    intro identity member
    have fresh : before.nextTicket ∈ before.dispatched ++ [before.nextTicket] := List.mem_append_right _ List.mem_cons_self
    cases returning : phase.isReturned with
    | false =>
        simp only [episodes,returning,Bool.false_eq_true,↓reduceIte,List.mem_cons] at member
        rcases member with current | old
        · exact decide_eq_true (by simpa only [current] using fresh)
        · exact decide_eq_true (List.mem_append_left _ (of_decide_eq_true (members identity old)))
    | true =>
        simp only [episodes,returning,↓reduceIte] at member
        rcases List.mem_append.mp member with old | current
        · exact decide_eq_true (List.mem_append_left _ (of_decide_eq_true (members identity old)))
        · have same := List.mem_singleton.mp current
          exact decide_eq_true (by simpa only [same] using fresh)
  unfold MultiTargetInvariant.publication
  rw [identities,metadata.dispatched]
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨decide_eq_true unique,decide_eq_true counted⟩,included⟩

/-- Selecting the existing task and changing only its capsule cannot steal
execution from an unrelated runnable capsule in a valid scheduler. -/
theorem same_selection_and_other_tasks_preserve_scheduler
    (before after : State) (who : Fin 2)
    (wasSelected : before.selected = who) (stillSelected : after.selected = who)
    (others : ∀ task, task ≠ who → after.tasks task = before.tasks task)
    (scheduled : MultiTargetInvariant.scheduler before = true) :
    MultiTargetInvariant.scheduler after = true := by
  apply List.all_eq_true.mpr
  intro task member
  by_cases own : task = who
  · subst task
    cases callback : (after.tasks who).callback with
    | none => rfl
    | some cap => cases mode : cap.mode <;> simp only [mode,stillSelected,decide_true]
  · have old := List.all_eq_true.mp scheduled task member
    simpa only [others task own,stillSelected,← wasSelected] using old

theorem actual_guest_phases_preserve_scheduler_from_valid_control
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : Phase)
    (valid : MultiTargetInvariant.Valid cfg before)
    (selected : before.selected = who)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    MultiTargetInvariant.scheduler (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) = true := by
  have metadata := each_actual_guest_phase_has_the_original_frontier_and_history_effects cfg who before remaining outgoing entered children drained phase selected actual cleanup
  have framed := each_guest_phase_keeps_the_other_row_and_unselected_tasks cfg who before remaining outgoing entered children drained phase selected actual cleanup
  exact same_selection_and_other_tasks_preserve_scheduler before _ who selected metadata.selected framed.2 valid.scheduler

/-- A foreign strong argument is disjoint from both released invocation
scalars and the plain canonical plan. Its actual payload survives every phase. -/
theorem every_original_second_target_scalar_survives_each_guest_phase
    (cfg : Config) (who : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : Phase) (argument : Nat)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (argumentLoaded : CellOwners.lookup before.cells argument = some (.strong (cfg.handles .second)))
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    CellOwners.lookup (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase).cells argument =
      some (.strong (cfg.handles .second)) := by
  have different : argument ≠ outgoing := by
    intro same
    rw [same,loaded] at argumentLoaded
    have handles := WeakSlots.Value.strong.inj (Option.some.inj argumentLoaded)
    exact cfg.distinctIndex (congrArg WeakSlots.Handle.index handles)
  have inside : argument < before.cells.length := CellOwners.occupied_location_is_within_table before.cells argument (.strong (cfg.handles .second)) argumentLoaded
  have notFresh : argument ≠ before.cells.length := by omega
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg .first .guest _ entered actual
  have frontier : (releasePrefix cfg who remaining outgoing before).cells.length = before.cells.length := List.length_set
  have entryLoaded : CellOwners.lookup entered.cells argument = some (.strong (cfg.handles .second)) := by
    rw [footprint.arena,CellOwners.lookup_append_new_cell,frontier,ite_eq_right notFresh]
    change CellOwners.lookup (before.cells.set outgoing none) argument = _
    rw [CellOwners.lookup_set_elsewhere _ _ _ _ (Ne.symm different),argumentLoaded]
  cases phase with
  | entered | registered | observed | cleared => exact entryLoaded
  | returned =>
      have cleanup := cleanup rfl
      have absent : argument ∉ children := by
        intro member
        have admitted := plain argument member
        rw [argumentLoaded] at admitted
        cases admitted
      have zero := (OwnershipCounters.occurrences_zero_iff_absent argument children).mpr absent
      have positive : 0 < OwnershipCounters.get cfg.keys before.holders argument := by
        have coherent := owned.occupied argument
        rw [argumentLoaded] at coherent
        exact of_decide_eq_true coherent.symm
      have delta := invocation_prefix_has_the_original_source_holder_delta cfg who before remaining outgoing entered owned.occupied loaded ((owned.counted outgoing).trans lastHolder) actual argument
      simp only [ite_eq_right different] at delta
      have finalDelta := cleanup.holderDelta argument
      change OwnershipCounters.get cfg.keys drained.holders argument + OwnershipCounters.occurrences argument children =
        OwnershipCounters.get cfg.keys (invocationPrefix cfg (releasePrefix cfg who remaining outgoing before) entered).holders argument at finalDelta
      have retained : 0 < OwnershipCounters.get cfg.keys drained.holders argument := by rw [zero] at finalDelta; omega
      change CellOwners.lookup drained.cells argument = _
      exact (cleanup.retainedPayload argument retained).trans
        ((every_other_original_scalar_keeps_its_payload_through_both_detachments cfg who before remaining outgoing entered argument actual different notFresh).trans argumentLoaded)

/-- Preserve the other task's real capsule association, not merely a ticket
number: its strong invocation payload, readonly scalar, row and request are
checked against the current shared arena at every boundary. -/
theorem each_guest_phase_preserves_the_foreign_capsule_and_actual_association
    (cfg : Config) (who peer : Fin 2) (before : State) (remaining : List (Option Nat)) (outgoing : Nat)
    (entered : State) (children : List Nat) (drained : State) (phase : Phase) (cap : Capsule)
    (valid : MultiTargetInvariant.Valid cfg before)
    (selected : before.selected = who) (different : peer ≠ who)
    (inactive : (before.rows .first).active = none)
    (callback : (before.tasks peer).callback = some cap)
    (loaded : CellOwners.lookup before.cells outgoing = some (.strong (cfg.handles .first)))
    (lastHolder : OwnershipCounters.occurrences outgoing (roots before) = 1)
    (plain : ∀ child, child ∈ children → MixedLifetime.noStrongPayload (CellOwners.lookup before.cells child) = true)
    (actual : beginEpisode cfg .first .guest (releasePrefix cfg who remaining outgoing before) = some entered)
    (cleanup : phase = .returned → MultiTargetPlainRetirement.Drain cfg children (canonicalInput cfg (releasePrefix cfg who remaining outgoing before) entered) drained) :
    let current := stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase
    current.tasks peer = before.tasks peer ∧
      MultiTargetCallback.associated cfg current peer cap = true ∧
      ∀ request, MultiTargetInvariant.requestAligned cfg current peer cap request =
        MultiTargetInvariant.requestAligned cfg before peer cap request := by
  have member : peer ∈ ([0,1] : List (Fin 2)) := by
    have possibilities : peer = 0 ∨ peer = 1 := by omega
    rcases possibilities with zero | one
    · rw [zero]; exact List.mem_cons_self
    · rw [one]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have guards := (Bool.and_eq_true _ _).mp valid.guards
  have capsule := List.all_eq_true.mp guards.2 peer member
  rw [callback] at capsule
  have associated := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp capsule).1).1).1
  have otherTarget : cap.target = .second := by
    cases target : cap.target with
    | first => simp only [MultiTargetCallback.associated,target,inactive] at associated; cases associated
    | second => rfl
  cases active : (before.rows .second).active with
  | none => simp only [MultiTargetCallback.associated,otherTarget,active] at associated; cases associated
  | some ticket =>
      have details := associated
      simp only [MultiTargetCallback.associated,otherTarget,active,Bool.and_eq_true] at details
      obtain ⟨⟨facts,readonly⟩,done⟩ := details
      have facts := of_decide_eq_true facts
      have argumentLoaded := facts.2.2.2.2.2
      have survives := every_original_second_target_scalar_survives_each_guest_phase cfg who before remaining outgoing entered children drained phase ticket.argument valid.ownership loaded lastHolder argumentLoaded plain actual cleanup
      have metadata := each_actual_guest_phase_has_the_original_frontier_and_history_effects cfg who before remaining outgoing entered children drained phase selected actual cleanup
      have framed := each_guest_phase_keeps_the_other_row_and_unselected_tasks cfg who before remaining outgoing entered children drained phase selected actual cleanup
      have readonlyBefore : before.readonly.contains ticket.argument = true := by
        simpa only [writable,Bool.not_not] using readonly
      have readonlyNow : writable (stateAt cfg (releasePrefix cfg who remaining outgoing before) entered drained phase) ticket.argument = false := by
        simp only [writable,metadata.readonly,List.contains_cons,readonlyBefore,Bool.or_true,Bool.not_true]
      refine ⟨framed.2 peer different,?_,?_⟩
      · simp only [MultiTargetCallback.associated,otherTarget,framed.1,active,survives,readonlyNow,
          facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1,and_self,decide_true,Bool.not_false,Bool.true_and,done]
      · intro request
        simp only [MultiTargetInvariant.requestAligned,metadata.nextRequest]

end PerlLocal.MultiTargetGuestControl
