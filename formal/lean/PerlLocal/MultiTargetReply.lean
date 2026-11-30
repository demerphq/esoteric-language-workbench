import PerlLocal.MultiTargetPlainWrite

/-! Reply resolves its actual writable plain scalar through the peer's current
view. The write and acknowledgment publish as one successful Option result. -/
namespace PerlLocal.MultiTargetReply
open MultiTargetFinalization
open MultiTargetGuestGuards MultiTargetGuestPeers MultiTargetControlFrame MultiTargetPlainWrite
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def acknowledged (request : Request) (cap : Capsule) (before : State) : State :=
  let owner := MultiTargetCallback.setCapsule before request.owner { cap with mode := .answered request }
  setTask owner request.peer { owner.tasks request.peer with peerWork := none }

def answered (request : Request) (cap : Capsule) (cell : Nat) (text : String) (before : State) : State :=
  acknowledged request cap (written cell text before)

structure Admission (cfg : Config) (request : Request) (index : Nat) (cap : Capsule)
    (cell : Nat) (old : WeakSlots.Value) (before : State) : Prop where
  peerIdle : (before.tasks request.peer).callback = none
  matching : MultiTargetPeerOperation.matchingWaitingRequest cfg request before = true
  selected : before.selected = request.peer
  peerWork : (before.tasks request.peer).peerWork = some { request,stage := .afterPop }
  stored : (before.tasks request.owner).callback = some cap
  associated : MultiTargetCallback.associated cfg before request.owner cap = true
  viewCell : ArrayLocal.getAt (before.tasks request.peer).context.cells index = some (some cell)
  loaded : CellOwners.lookup before.cells cell = some old
  plain : MixedLifetime.noStrongPayload (some old) = true
  writable : MultiTargetFinalization.writable before cell = true

theorem successful_reply_identifies_the_actual_peer_view_cell_and_atomic_result
    (cfg : Config) (request : Request) (index : Nat) (text : String) (before after : State)
    (actual : MultiTargetMessaging.reply cfg request index text before = some after) :
    ∃ cap cell old, Admission cfg request index cap cell old before ∧
      after = answered request cap cell text before := by
  cases peerCallback : (before.tasks request.peer).callback with
  | some busy =>
    have blocked := MultiTargetMessaging.an_unfinished_peer_child_blocks_reply_publication cfg request index text before
      (by simp only [peerCallback,Option.isSome_some])
    rw [blocked] at actual
    cases actual
  | none =>
    unfold MultiTargetMessaging.reply at actual
    simp only [peerCallback,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at actual
    split at actual
    · rename_i matching
      have header := (Bool.and_eq_true _ _).mp matching
      simp only [Bind.bind,Option.bind_eq_some_iff] at actual
      obtain ⟨work,workStored,actual⟩ := actual
      split at actual
      · rename_i workAccepted
        have workSame : work = { request,stage := .afterPop } := by
          cases work with
          | mk saved stage =>
            simp only at workAccepted
            rw [workAccepted.1,workAccepted.2]
        simp only [Bind.bind,Option.bind_eq_some_iff] at actual
        obtain ⟨cap,stored,actual⟩ := actual
        split at actual
        · rename_i associated
          cases view : ArrayLocal.getAt (before.tasks request.peer).context.cells index with
          | none => simp only [view,Bind.bind,Option.bind_none] at actual; cases actual
          | some location =>
            cases location with
            | none => simp only [view,Bind.bind,Option.bind_some] at actual; cases actual
            | some cell =>
              simp only [view,Bind.bind,Option.bind_some,Option.bind_eq_some_iff] at actual
              obtain ⟨old,loaded,actual⟩ := actual
              split at actual
              · rename_i writable
                have checked := (Bool.and_eq_true _ _).mp writable
                cases actual
                refine ⟨cap,cell,old,⟨peerCallback,header.1,of_decide_eq_true header.2,?_,stored,associated,view,loaded,checked.1,checked.2⟩,rfl⟩
                rw [workSame] at workStored
                exact workStored
              · cases actual
        · cases actual
      · cases actual
    · cases actual

theorem admitted_reply_has_distinct_owner_and_peer
    (cfg : Config) (request : Request) (index : Nat) (cap : Capsule)
    (cell : Nat) (old : WeakSlots.Value) (before : State)
    (admission : Admission cfg request index cap cell old before) : request.owner ≠ request.peer := by
  intro same
  have stored := admission.stored
  rw [same,admission.peerIdle] at stored
  cases stored

theorem actual_request_matching_identifies_the_exact_stored_waiting_capsule
    (cfg : Config) (request : Request) (cap : Capsule) (before : State)
    (stored : (before.tasks request.owner).callback = some cap)
    (matching : MultiTargetPeerOperation.matchingWaitingRequest cfg request before = true) :
    cap.mode = .waiting request := by
  unfold MultiTargetPeerOperation.matchingWaitingRequest at matching
  simp only [stored] at matching
  cases mode : cap.mode with
  | starting | running | answered saved => simp only [mode] at matching; cases matching
  | waiting saved =>
    simp only [mode] at matching
    cases active : (before.rows request.target).active with
    | none => simp only [active] at matching; cases matching
    | some ticket =>
      simp only [active,Bool.and_eq_true] at matching
      have same := (of_decide_eq_true matching.1.1).1
      exact congrArg CallbackMode.waiting same

theorem actual_acknowledgment_keeps_current_storage_and_owning_roots
    (request : Request) (cap : Capsule) (before : State)
    (stored : (before.tasks request.owner).callback = some cap)
    (different : request.owner ≠ request.peer) :
    MultiTargetControlFrame.Frame before (acknowledged request cap before) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,rfl,rfl,rfl,rfl⟩
  · intro task
    by_cases owner : task = request.owner <;> by_cases peer : task = request.peer <;>
      simp only [acknowledged,MultiTargetCallback.setCapsule,setTask,owner,peer,different,Ne.symm different,↓reduceIte]
  · intro task
    by_cases owner : task = request.owner <;> by_cases peer : task = request.peer <;>
      simp only [acknowledged,MultiTargetCallback.setCapsule,setTask,owner,peer,different,Ne.symm different,↓reduceIte]
  · intro task
    by_cases owner : task = request.owner <;> by_cases peer : task = request.peer <;>
      simp only [MultiTargetFinalization.Task.roots,acknowledged,MultiTargetCallback.setCapsule,setTask,
        owner,peer,different,Ne.symm different,↓reduceIte,stored,Option.toList_some,List.flatMap_cons,List.flatMap_nil]

theorem waiting_owner_with_idle_peer_has_no_nested_peer_work
    (cfg : Config) (request : Request) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks request.owner).callback = some cap)
    (waiting : cap.mode = .waiting request)
    (different : request.owner ≠ request.peer) (idle : (before.tasks request.peer).callback = none) :
    (before.tasks request.owner).peerWork = none ∧ cap.returnTo = .guest := by
  have noWork : (before.tasks request.owner).peerWork = none := by
    cases work : (before.tasks request.owner).peerWork with
    | none => rfl
    | some pending =>
      have forward := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).1 request.owner (every_task_is_in_the_two_task_inventory request.owner)
      simp only [work,Bool.and_eq_true] at forward
      have peer := of_decide_eq_true forward.1.1
      have matched := forward.1.2
      by_cases owner : pending.request.owner = request.owner
      · have capStored : (before.tasks pending.request.owner).callback = some cap := by rw [owner]; exact stored
        have waitingPending := actual_request_matching_identifies_the_exact_stored_waiting_capsule cfg pending.request cap before capStored matched
        have same := CallbackMode.waiting.inj (waiting.symm.trans waitingPending)
        have peerSame := congrArg Request.peer same.symm
        exact False.elim (different (peer.symm.trans peerSame))
      · have isPeer : pending.request.owner = request.peer := by omega
        unfold MultiTargetPeerOperation.matchingWaitingRequest at matched
        simp only [isPeer,idle] at matched
        cases matched
  refine ⟨noWork,?_⟩
  have reverse := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).2 request.owner (every_task_is_in_the_two_task_inventory request.owner)
  rw [stored] at reverse
  have link := ((Bool.and_eq_true _ _).mp reverse).2
  cases site : cap.returnTo with
  | guest => rfl
  | peer outer => simp only [site,noWork] at link; cases link

theorem acknowledging_the_waiting_owner_keeps_its_complete_capsule_contract
    (cfg : Config) (request : Request) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks request.owner).callback = some cap)
    (waiting : cap.mode = .waiting request) (different : request.owner ≠ request.peer) :
    capsuleContract cfg (acknowledged request cap before) request.owner { cap with mode := .answered request } = true := by
  have original := valid_source_supplies_each_actual_capsule_contract cfg before request.owner cap valid stored
  have replacement : capsuleContract cfg before request.owner { cap with mode := .answered request } = true := by
    simp only [capsuleContract,waiting] at original ⊢
    exact original
  have frame := actual_acknowledgment_keeps_current_storage_and_owning_roots request cap before stored different
  have associated := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp replacement).1).1).1
  exact unchanged_capsule_contract_survives_with_current_association cfg before _ request.owner _ replacement associated
    (by rw [frame.cells]; exact Nat.le_refl _) (frame.observers request.owner) rfl

theorem acknowledged_owner_keeps_both_directions_of_guard_authorization
    (cfg : Config) (request : Request) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks request.owner).callback = some cap)
    (waiting : cap.mode = .waiting request) (different : request.owner ≠ request.peer)
    (idle : (before.tasks request.peer).callback = none) :
    MultiTargetInvariant.guardsAndCapsules cfg (acknowledged request cap before) = true := by
  have contract := acknowledging_the_waiting_owner_keeps_its_complete_capsule_contract cfg request cap before valid stored waiting different
  have sameGuard (target : Target) :
      MultiTargetSymmetryValidity.guardContract (acknowledged request cap before) target =
        MultiTargetSymmetryValidity.guardContract before target := by
    unfold MultiTargetSymmetryValidity.guardContract
    simp only [acknowledged,MultiTargetCallback.setCapsule,setTask,different,Ne.symm different,↓reduceIte]
    cases active : (before.rows target).active with
    | none => rfl
    | some ticket =>
      by_cases owner : ticket.task = request.owner
      · simp only [owner,different,↓reduceIte,stored]
      · by_cases peer : ticket.task = request.peer
        · simp only [owner,peer,↓reduceIte,idle]
        · simp only [owner,peer,↓reduceIte]
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro target member
    have old := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.guards).1 target member
    change MultiTargetSymmetryValidity.guardContract (acknowledged request cap before) target = true
    exact (sameGuard target).trans old
  · apply List.all_eq_true.mpr
    intro task _member
    by_cases owner : task = request.owner
    · subst task
      have slot : ((acknowledged request cap before).tasks request.owner).callback = some { cap with mode := .answered request } := by
        simp only [acknowledged,MultiTargetCallback.setCapsule,setTask,different,Ne.symm different,↓reduceIte]
      rw [slot]
      exact contract
    · have isPeer : task = request.peer := by omega
      subst task
      simp only [acknowledged,MultiTargetCallback.setCapsule,setTask,different,Ne.symm different,↓reduceIte,idle]

theorem acknowledgment_control_update_preserves_complete_current_state_validity
    (cfg : Config) (request : Request) (cap : Capsule) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks request.owner).callback = some cap)
    (waiting : cap.mode = .waiting request) (different : request.owner ≠ request.peer)
    (idle : (before.tasks request.peer).callback = none) :
    MultiTargetInvariant.Valid cfg (acknowledged request cap before) := by
  have source := waiting_owner_with_idle_peer_has_no_nested_peer_work cfg request cap before valid stored waiting different idle
  have frame := actual_acknowledgment_keeps_current_storage_and_owning_roots request cap before stored different
  have stable := control_frame_preserves_ownership_domain_and_episode_accounting cfg before _ valid frame
  have guards := acknowledged_owner_keeps_both_directions_of_guard_authorization cfg request cap before valid stored waiting different idle
  have noWork : ∀ task, ((acknowledged request cap before).tasks task).peerWork = none := by
    intro task
    by_cases owner : task = request.owner
    · subst task
      simp only [acknowledged,MultiTargetCallback.setCapsule,setTask,different,Ne.symm different,↓reduceIte,source.1]
    · have isPeer : task = request.peer := by omega
      subst task
      simp only [acknowledged,setTask,↓reduceIte]
  have capsules : ∀ task currentCap, ((acknowledged request cap before).tasks task).callback = some currentCap →
      currentCap.returnTo = .guest ∧ ∀ waiting, currentCap.mode ≠ .waiting waiting := by
    intro task currentCap callback
    by_cases owner : task = request.owner
    · subst task
      simp only [acknowledged,MultiTargetCallback.setCapsule,setTask,different,Ne.symm different,↓reduceIte,Option.some.injEq] at callback
      subst currentCap
      exact ⟨source.2,by intro request impossible; cases impossible⟩
    · have isPeer : task = request.peer := by omega
      subst task
      simp only [acknowledged,MultiTargetCallback.setCapsule,setTask,different,Ne.symm different,↓reduceIte,idle] at callback
      cases callback
  have peers := empty_peer_work_and_nonwaiting_guest_capsules_satisfy_peer_continuations cfg _ noWork capsules
  have scheduled : MultiTargetInvariant.scheduler (acknowledged request cap before) = true := by
    apply List.all_eq_true.mpr
    intro task _member
    by_cases owner : task = request.owner
    · subst task
      simp only [acknowledged,MultiTargetCallback.setCapsule,setTask,different,Ne.symm different,↓reduceIte]
    · have isPeer : task = request.peer := by omega
      subst task
      simp only [acknowledged,MultiTargetCallback.setCapsule,setTask,different,Ne.symm different,↓reduceIte,idle]
  exact ⟨stable.1,guards,stable.2.1,peers,scheduled,stable.2.2.1,stable.2.2.2⟩

theorem actual_reply_preserves_complete_current_state_validity
    (cfg : Config) (request : Request) (index : Nat) (text : String) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (actual : MultiTargetMessaging.reply cfg request index text before = some after) :
    MultiTargetInvariant.Valid cfg after := by
  obtain ⟨cap,cell,old,admission,same⟩ := successful_reply_identifies_the_actual_peer_view_cell_and_atomic_result cfg request index text before after actual
  subst after
  have different := admitted_reply_has_distinct_owner_and_peer cfg request index cap cell old before admission
  have waiting := actual_request_matching_identifies_the_exact_stored_waiting_capsule cfg request cap before admission.stored admission.matching
  have writeValid := admitted_plain_replacement_preserves_complete_current_state_validity cfg before cell old text valid admission.loaded admission.plain
  exact acknowledgment_control_update_preserves_complete_current_state_validity cfg request cap _ writeValid admission.stored waiting different admission.peerIdle

def viewPayload (current : State) (task : Fin 2) (index : Nat) : Option WeakSlots.Value := do
  let some cell ← ArrayLocal.getAt (current.tasks task).context.cells index | none
  CellOwners.lookup current.cells cell

theorem actual_reply_exposes_current_view_alias_visibility_and_exact_storage_effects
    (cfg : Config) (request : Request) (index : Nat) (text : String) (before after : State)
    (actual : MultiTargetMessaging.reply cfg request index text before = some after) :
    ∃ cell old,
      ArrayLocal.getAt (before.tasks request.peer).context.cells index = some (some cell) ∧
      CellOwners.lookup before.cells cell = some old ∧ MixedLifetime.noStrongPayload (some old) = true ∧
      (∀ alias, alias = cell → CellOwners.lookup after.cells alias = some (.text text)) ∧
      (∀ task position, ArrayLocal.getAt (before.tasks task).context.cells position = some (some cell) →
        viewPayload after task position = some (.text text)) ∧
      (∀ other, other ≠ cell → CellOwners.lookup after.cells other = CellOwners.lookup before.cells other) ∧
      after.holders = before.holders ∧ after.owners = before.owners ∧
      (∀ handle, CellOwners.cellCount handle after.cells = CellOwners.cellCount handle before.cells) ∧
      after.nextTicket = before.nextTicket ∧ after.nextRequest = before.nextRequest ∧
      after.dispatched = before.dispatched ∧ after.returned = before.returned ∧ after.events = before.events := by
  obtain ⟨cap,cell,old,admission,same⟩ := successful_reply_identifies_the_actual_peer_view_cell_and_atomic_result cfg request index text before after actual
  subst after
  have different := admitted_reply_has_distinct_owner_and_peer cfg request index cap cell old before admission
  have frame := actual_acknowledgment_keeps_current_storage_and_owning_roots request cap (written cell text before) admission.stored different
  have aliases := plain_scalar_replacement_is_visible_through_every_identity_alias before cell old text admission.loaded
  have contexts (task : Fin 2) : ((answered request cap cell text before).tasks task).context = (before.tasks task).context := frame.contexts task
  have lookup : CellOwners.lookup (answered request cap cell text before).cells cell = some (.text text) := aliases.1 cell rfl
  refine ⟨cell,old,admission.viewCell,admission.loaded,admission.plain,aliases.1,?_,aliases.2,rfl,rfl,
    plain_scalar_replacement_keeps_every_handle_owner_count before cell old text admission.loaded admission.plain,
    rfl,rfl,rfl,rfl,rfl⟩
  intro task position held
  simp only [viewPayload,contexts task,held,Bind.bind,Option.bind_some,lookup]

/-- A failed request match publishes no result. This immutable failure
projection exposes neither the scalar write nor a partial acknowledgment. -/
theorem a_failed_reply_request_match_publishes_neither_write_nor_acknowledgment
    (cfg : Config) (request : Request) (index : Nat) (text : String) (before : State)
    (mismatched : MultiTargetPeerOperation.matchingWaitingRequest cfg request before = false) :
    MultiTargetMessaging.reply cfg request index text before = none ∧
      (MultiTargetMessaging.reply cfg request index text before).getD before = before := by
  have rejected : MultiTargetMessaging.reply cfg request index text before = none := by
    unfold MultiTargetMessaging.reply
    split
    · rfl
    · simp only [mismatched,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact ⟨rejected,by rw [rejected]; rfl⟩

theorem matched_after_pop_peer_can_publish_a_valid_actual_reply
    (cfg : Config) (request : Request) (index : Nat) (text : String) (before : State)
    (cell : Nat) (old : WeakSlots.Value)
    (valid : MultiTargetInvariant.Valid cfg before)
    (selected : before.selected = request.peer) (idle : (before.tasks request.peer).callback = none)
    (work : (before.tasks request.peer).peerWork = some { request,stage := .afterPop })
    (view : ArrayLocal.getAt (before.tasks request.peer).context.cells index = some (some cell))
    (loaded : CellOwners.lookup before.cells cell = some old)
    (plain : MixedLifetime.noStrongPayload (some old) = true)
    (writable : MultiTargetFinalization.writable before cell = true) :
    ∃ after, MultiTargetMessaging.reply cfg request index text before = some after ∧
      MultiTargetInvariant.Valid cfg after := by
  have forward := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.peers).1 request.peer (every_task_is_in_the_two_task_inventory request.peer)
  simp only [work,Bool.and_eq_true] at forward
  have matching := forward.1.2
  cases stored : (before.tasks request.owner).callback with
  | none =>
    have impossible := matching
    simp only [MultiTargetPeerOperation.matchingWaitingRequest,stored] at impossible
    cases impossible
  | some cap =>
    have contract := valid_source_supplies_each_actual_capsule_contract cfg before request.owner cap valid stored
    have associated := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp contract).1).1).1
    let after := answered request cap cell text before
    have actual : MultiTargetMessaging.reply cfg request index text before = some after := by
      simp only [MultiTargetMessaging.reply,idle,Option.isSome_none,Bool.false_eq_true,matching,selected,decide_true,
        Bool.and_self,↓reduceIte,work,Bind.bind,Option.bind_some,and_self,stored,associated,view,loaded,plain,writable,
        after,answered,acknowledged,written]
    exact ⟨after,actual,actual_reply_preserves_complete_current_state_validity cfg request index text before after valid actual⟩

end PerlLocal.MultiTargetReply
