import PerlLocal.MultiTargetFreshEntryOwnership

/-! Actual fresh-entry control contracts: readonly publication, bounded durable
observers and preservation of the parked strong argument through tombstone and
append. No request-match-only or historical heap shortcut. -/
namespace PerlLocal.MultiTargetFreshEntryControl
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetPeerChildEntry
open MultiTargetFreshEntryOwnership MultiTargetGuestGuards MultiTargetGuestPeers
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

theorem actual_fresh_entry_publishes_readonly_and_keeps_current_request_and_return_records
    (cfg : Config) (target : Target) (site : ReturnSite) (source entered : State)
    (actual : beginEpisode cfg target site source = some entered) :
    entered.readonly = source.cells.length :: source.readonly ∧ entered.nextRequest = source.nextRequest ∧ entered.returned = source.returned := by
  unfold beginEpisode at actual
  split at actual
  · cases actual
  · simp only [Bind.bind,Option.bind_eq_some_iff] at actual
    obtain ⟨allocated,allocation,actual⟩ := actual
    have same := MultiTargetFinalizationLaws.a_successful_strong_allocation_has_one_current_arena_and_keyed_owner_delta cfg target source allocated allocation
    subst allocated
    cases actual
    exact ⟨rfl,rfl,rfl⟩

theorem actual_peer_child_has_its_complete_starting_capsule_contract
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (valid : MultiTargetInvariant.Valid cfg before) (selected : before.selected = request.peer)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    capsuleContract cfg entered request.peer (entryCapsule target (.peer request) (releaseInput cfg request remaining cell target before)) = true := by
  let source := releaseInput cfg request remaining cell target before
  let cap := entryCapsule target (.peer request) source
  have sourceSelected : source.selected = request.peer := selected
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) source entered actual
  have guard := (MultiTargetSingletonEntryOwnership.actual_entry_stores_its_exact_ticket_and_capsule cfg target (.peer request) source entered actual).1
  have metadata := actual_fresh_entry_publishes_readonly_and_keeps_current_request_and_return_records cfg target (.peer request) source entered actual
  have freshLoaded : CellOwners.lookup entered.cells source.cells.length = some (.strong (cfg.handles target)) := by
    rw [footprint.arena,CellOwners.lookup_append_new_cell]
    simp only [↓reduceIte]
  have associated : MultiTargetCallback.associated cfg entered request.peer cap = true := by
    simp only [MultiTargetCallback.associated,cap,entryCapsule,guard,entryTicket,sourceSelected,freshLoaded,writable,
      metadata.1,List.contains_cons,BEq.rfl,Bool.true_or,Bool.not_true,Bool.not_false,↓reduceIte,decide_true,Bool.and_self,and_self]
  have originalDomain := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at originalDomain
  have ownDomain := List.all_eq_true.mp originalDomain.1.2 request.peer (every_task_is_in_the_two_task_inventory request.peer)
  simp only [Bool.and_eq_true] at ownDomain
  have length : entered.cells.length = before.cells.length+1 := by
    rw [footprint.arena,List.length_append,List.length_cons,List.length_nil]
    change (before.cells.set cell none).length+1 = _
    rw [List.length_set]
  have bounded : MultiTargetInvariant.observerBound entered (before.tasks request.peer).argumentObserver = true :=
    allocated_observer_bounds_survive_arena_growth before entered _ (by omega) ownDomain.1.1.1.1
  have sourceObserver : (source.tasks request.peer).argumentObserver = (before.tasks request.peer).argumentObserver := by
    simp only [source,releaseInput,dequeued,setTask,selected,↓reduceIte]
  have actualObserver : (entered.tasks request.peer).argumentObserver = (before.tasks request.peer).argumentObserver := by
    have kept := footprint.selectedObserver
    simpa only [sourceSelected,sourceObserver] using kept
  change capsuleContract cfg entered request.peer cap = true
  simp only [capsuleContract,Bool.and_eq_true]
  refine ⟨⟨⟨associated,?_⟩,?_⟩,?_⟩
  · change MultiTargetInvariant.observerBound entered (source.tasks source.selected).argumentObserver = true
    rw [sourceSelected,sourceObserver]; exact bounded
  · apply decide_eq_true
    simp only [cap,entryCapsule,sourceSelected,sourceObserver,actualObserver,show (0 : Nat) ≤ 2 by decide,show (0 : Nat) < 2 by decide,↓reduceIte,Option.toList_some,and_self]
  · rfl


theorem actual_peer_child_tombstone_and_append_preserve_the_other_target_strong_readonly_scalar
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell argument : Nat) (target : Target) (before entered : State)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (argumentLoaded : CellOwners.lookup before.cells argument = some (.strong (cfg.handles request.target)))
    (readonly : writable before argument = false) (different : target ≠ request.target)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    CellOwners.lookup entered.cells argument = some (.strong (cfg.handles request.target)) ∧ writable entered argument = false := by
  let source := releaseInput cfg request remaining cell target before
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) source entered actual
  have metadata := actual_fresh_entry_publishes_readonly_and_keeps_current_request_and_return_records cfg target (.peer request) source entered actual
  have distinct : cell ≠ argument := by
    intro same
    rw [same,argumentLoaded] at loaded
    have handles := WeakSlots.Value.strong.inj (Option.some.inj loaded)
    exact different (MultiTargetFinishDetach.physical_target_handles_identify_their_logical_target cfg target request.target |>.mp handles.symm)
  have inside := CellOwners.occupied_location_is_within_table before.cells argument (.strong (cfg.handles request.target)) argumentLoaded
  have frontier : source.cells.length = before.cells.length := List.length_set
  have notFresh : argument ≠ source.cells.length := by rw [frontier]; exact Nat.ne_of_lt inside
  constructor
  · rw [footprint.arena,CellOwners.lookup_append_new_cell,ite_eq_right notFresh]
    change CellOwners.lookup (before.cells.set cell none) argument = _
    rw [CellOwners.lookup_set_elsewhere _ cell argument none distinct,argumentLoaded]
  · have oldContains : before.readonly.contains argument = true := by
      cases found : before.readonly.contains argument with
      | false => simp only [writable,found,Bool.not_false,Bool.true_eq_false] at readonly
      | true => rfl
    have sourceReadonly : source.readonly = before.readonly := rfl
    simp only [writable,metadata.1,List.contains_cons,sourceReadonly,oldContains,Bool.or_true,Bool.not_true]

theorem actual_peer_child_preserves_the_original_waiting_owner_and_complete_capsule_contract
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (selected : before.selected = request.peer)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (different : target ≠ request.target)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    ∃ owner, (before.tasks request.owner).callback = some owner ∧ owner.target = request.target ∧
      owner.mode = .waiting request ∧ entered.tasks request.owner = before.tasks request.owner ∧
      capsuleContract cfg entered request.owner owner = true := by
  obtain ⟨owner,argument,stored,targetOwner,waiting,invocation,_arguments,argumentLoaded,readonly,_count⟩ :=
    MultiTargetPeerPopWaitingTarget.waiting_owner_keeps_its_actual_readonly_strong_invocation_and_argument_holder cfg request before valid authority
  let source := releaseInput cfg request remaining cell target before
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) source entered actual
  have metadata := actual_fresh_entry_publishes_readonly_and_keeps_current_request_and_return_records cfg target (.peer request) source entered actual
  have ownerTask : entered.tasks request.owner = before.tasks request.owner := by
    have kept := footprint.otherTasks request.owner (by change request.owner ≠ before.selected; rw [selected]; exact Ne.symm authority.different)
    simpa only [source,releaseInput,dequeued,setTask,Ne.symm authority.different,↓reduceIte] using kept
  have original := valid_source_supplies_each_actual_capsule_contract cfg before request.owner owner valid stored
  obtain ⟨currentLoaded,currentReadonly⟩ := actual_peer_child_tombstone_and_append_preserve_the_other_target_strong_readonly_scalar cfg request remaining cell argument target before entered loaded argumentLoaded readonly different actual
  have associated : MultiTargetCallback.associated cfg entered request.owner owner = true := by
    have admitted := original
    simp only [capsuleContract,Bool.and_eq_true] at admitted
    have old := admitted.1.1.1
    have row : entered.rows owner.target = before.rows owner.target := by
      rw [targetOwner]; exact footprint.otherRows request.target (Ne.symm different)
    unfold MultiTargetCallback.associated at old ⊢
    rw [row]
    cases active : (before.rows owner.target).active with
    | none => rw [active] at old; cases old
    | some ticket =>
      simp only [active,Bool.and_eq_true] at old ⊢
      have facts := of_decide_eq_true old.1.1
      have sameArgument := Option.some.inj (invocation.symm.trans facts.2.2.2.2.1)
      subst argument
      have current : CellOwners.lookup entered.cells ticket.argument = some (.strong (cfg.handles owner.target)) := by
        simpa only [targetOwner] using currentLoaded
      refine ⟨⟨decide_eq_true ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1,current⟩,?_⟩,old.2⟩
      rw [currentReadonly]; rfl
  refine ⟨owner,stored,targetOwner,waiting,ownerTask,?_⟩
  apply unchanged_capsule_contract_survives_with_current_association cfg before entered request.owner owner original associated
  · have length : entered.cells.length = before.cells.length+1 := by
      rw [footprint.arena,List.length_append,List.length_cons,List.length_nil]
      change (before.cells.set cell none).length+1 = _
      rw [List.length_set]
    omega
  · rw [ownerTask]
  · exact metadata.2.1


theorem actual_peer_child_entry_preserves_both_directions_of_guard_authorization
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (cell : Nat) (target : Target) (before entered : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (selected : before.selected = request.peer)
    (loaded : CellOwners.lookup before.cells cell = some (.strong (cfg.handles target)))
    (different : target ≠ request.target)
    (actual : beginEpisode cfg target (.peer request) (releaseInput cfg request remaining cell target before) = some entered) :
    MultiTargetInvariant.guardsAndCapsules cfg entered = true := by
  let source := releaseInput cfg request remaining cell target before
  let child := entryCapsule target (.peer request) source
  have sourceSelected : source.selected = request.peer := selected
  have footprint := MultiTargetFinalizationLaws.successful_episode_entry_preserves_other_targets_and_task_capsules cfg target (.peer request) source entered actual
  have guard := (MultiTargetSingletonEntryOwnership.actual_entry_stores_its_exact_ticket_and_capsule cfg target (.peer request) source entered actual).1
  have installed := (MultiTargetSingletonEntryOwnership.actual_entry_stores_its_exact_ticket_and_capsule cfg target (.peer request) source entered actual).2
  have childStored : (entered.tasks request.peer).callback = some child := by simpa only [sourceSelected] using installed
  obtain ⟨owner,ownerStored,_ownerTarget,_ownerMode,ownerTask,ownerContract⟩ :=
    actual_peer_child_preserves_the_original_waiting_owner_and_complete_capsule_contract cfg request remaining cell target before entered valid authority selected loaded different actual
  have ownerAfter : (entered.tasks request.owner).callback = some owner := by rw [ownerTask,ownerStored]
  have history : entered.dispatched = before.dispatched ++ [before.nextTicket] := footprint.history
  have freshMember : source.nextTicket ∈ entered.dispatched := by rw [history]; exact List.mem_append_right _ List.mem_cons_self
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro query member
    by_cases own : query = target
    · subst query
      simp only [guard,entryTicket,sourceSelected,childStored,child,entryCapsule,freshMember,and_self,decide_true]
    · have old := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.guards).1 query member
      have row : entered.rows query = before.rows query := footprint.otherRows query own
      rw [row]
      cases active : (before.rows query).active with
      | none => rfl
      | some ticket =>
        simp only [active] at old
        have taskCases : ticket.task = request.peer ∨ ticket.task = request.owner := by have distinct := authority.different; omega
        rcases taskCases with peer | owning
        · rw [peer,authority.idle] at old; cases old
        · rw [owning,ownerStored] at old
          have fields := of_decide_eq_true old
          simp only [owning,ownerAfter]
          apply decide_eq_true
          exact ⟨fields.1,fields.2.1,fields.2.2.1,by rw [history]; exact List.mem_append_left _ fields.2.2.2⟩
  · apply List.all_eq_true.mpr
    intro task _member
    by_cases peer : task = request.peer
    · subst task
      rw [childStored]
      exact actual_peer_child_has_its_complete_starting_capsule_contract cfg request remaining cell target before entered valid selected actual
    · have isOwner : task = request.owner := by have distinct := authority.different; omega
      subst task
      rw [ownerAfter]
      exact ownerContract

end PerlLocal.MultiTargetFreshEntryControl
