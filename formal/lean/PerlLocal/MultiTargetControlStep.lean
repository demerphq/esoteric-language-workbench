import PerlLocal.MultiTargetReply

/-! Current-state capsule progress with explicit owning roots and nonowning
observers. These proof updates are identified with actual callback instructions. -/
namespace PerlLocal.MultiTargetControlStep
open MultiTargetFinalization MultiTargetGuestGuards MultiTargetGuestPeers
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def stepped (who : Fin 2) (cap : Capsule) (observer : Option Nat) (before : State) : State :=
  setTask before who { before.tasks who with callback := some cap,argumentObserver := observer }

theorem control_step_preserves_unselected_tasks_and_all_peer_work
    (who : Fin 2) (cap : Capsule) (observer : Option Nat) (before : State) :
    (∀ task, task ≠ who → (stepped who cap observer before).tasks task = before.tasks task) ∧
      ∀ task, ((stepped who cap observer before).tasks task).peerWork = (before.tasks task).peerWork := by
  refine ⟨?_,?_⟩
  · intro task different
    simp only [stepped,setTask,different,↓reduceIte]
  · intro task
    by_cases owner : task = who <;> simp only [stepped,setTask,owner,↓reduceIte]

theorem equal_capsule_roots_keep_each_actual_task_root_inventory
    (who : Fin 2) (old cap : Capsule) (observer : Option Nat) (before : State)
    (stored : (before.tasks who).callback = some old)
    (sameRoots : cap.control.roots = old.control.roots) :
    ∀ task, ((stepped who cap observer before).tasks task).roots = (before.tasks task).roots := by
  intro task
  by_cases owner : task = who
  · subst task
    simp only [stepped,setTask,↓reduceIte,MultiTargetFinalization.Task.roots,stored,
      Option.toList_some,List.flatMap_cons,List.flatMap_nil,sameRoots]
  · simp only [stepped,setTask,owner,↓reduceIte]

theorem root_preserving_control_step_keeps_storage_domain_and_episode_accounting
    (cfg : Config) (who : Fin 2) (old cap : Capsule) (observer : Option Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some old)
    (sameRoots : cap.control.roots = old.control.roots)
    (bounded : MultiTargetInvariant.observerBound before observer = true) :
    let after := stepped who cap observer before
    MultiTargetInvariant.Ownership cfg after ∧ MultiTargetInvariant.domain cfg after = true ∧
      MultiTargetInvariant.publication after = true ∧
      (after.dispatched.Pairwise (fun first second => first ≠ second) ∧
        ∀ ticket, ticket ∈ after.dispatched → ticket < after.nextTicket) := by
  let after := stepped who cap observer before
  have tasks (task : Fin 2) : (after.tasks task).roots = (before.tasks task).roots :=
    equal_capsule_roots_keep_each_actual_task_root_inventory who old cap observer before stored sameRoots task
  have rows : after.rows = before.rows := rfl
  have roots : MultiTargetFinalization.roots after = MultiTargetFinalization.roots before := by
    simp only [MultiTargetFinalization.roots,rows,tasks]
  have owned : MultiTargetInvariant.Ownership cfg after := by
    refine ⟨?_,valid.ownership.occupied,valid.ownership.objects,valid.ownership.live,valid.ownership.canonical⟩
    intro cell
    change OwnershipCounters.get cfg.keys before.holders cell = _
    rw [roots]
    exact valid.ownership.counted cell
  refine ⟨owned,?_,valid.publication,valid.history⟩
  have original := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original ⊢
  refine ⟨⟨⟨⟨original.1.1.1.1,original.1.1.1.2⟩,original.1.1.2⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro task member
    have originalTask := List.all_eq_true.mp original.1.2 task member
    simp only [Bool.and_eq_true] at originalTask ⊢
    have context : (after.tasks task).context = (before.tasks task).context := by
      by_cases owner : task = who <;> simp only [after,stepped,setTask,owner,↓reduceIte]
    have observed : MultiTargetInvariant.observerBound after (after.tasks task).argumentObserver = true := by
      have sameBound (value : Option Nat) : MultiTargetInvariant.observerBound after value = MultiTargetInvariant.observerBound before value := by cases value <;> rfl
      by_cases owner : task = who
      · subst task
        have actualObserver : (after.tasks who).argumentObserver = observer := by simp only [after,stepped,setTask,↓reduceIte]
        rw [actualObserver,sameBound]
        exact bounded
      · have actualObserver : (after.tasks task).argumentObserver = (before.tasks task).argumentObserver := by simp only [after,stepped,setTask,owner,↓reduceIte]
        rw [actualObserver,sameBound]
        exact originalTask.1.1.1.1
    refine ⟨⟨⟨⟨observed,?_⟩,?_⟩,?_⟩,?_⟩
    all_goals rw [context]
    · exact originalTask.1.1.1.2
    · exact originalTask.1.1.2
    · exact originalTask.1.2
    · exact originalTask.2
  · have parents : MultiTargetGuestDomain.parentRoots after = MultiTargetGuestDomain.parentRoots before := by
      simp only [MultiTargetGuestDomain.parentRoots,tasks]
    change ((MultiTargetGuestDomain.parentRoots after).all fun parent =>
      (MultiTargetGuestDomain.canonicalRoots before).all fun child => decide (parent ≠ child)) = true
    rw [parents]
    exact original.2

theorem current_control_step_preserves_guard_authorization
    (cfg : Config) (who : Fin 2) (old cap : Capsule) (observer : Option Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some old)
    (target : cap.target = old.target) (ticket : cap.control.ticket = old.control.ticket)
    (task : cap.control.task = old.control.task)
    (contract : capsuleContract cfg (stepped who cap observer before) who cap = true) :
    MultiTargetInvariant.guardsAndCapsules cfg (stepped who cap observer before) = true := by
  have sameGuard (query : Target) :
      MultiTargetSymmetryValidity.guardContract (stepped who cap observer before) query =
        MultiTargetSymmetryValidity.guardContract before query := by
    unfold MultiTargetSymmetryValidity.guardContract
    simp only [stepped,setTask]
    cases active : (before.rows query).active with
    | none => rfl
    | some guard =>
      by_cases owner : guard.task = who
      · simp only [owner,↓reduceIte,stored,target,ticket,task]
      · simp only [owner,↓reduceIte]
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro query member
    have original := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp valid.guards).1 query member
    change MultiTargetSymmetryValidity.guardContract (stepped who cap observer before) query = true
    exact (sameGuard query).trans original
  · apply List.all_eq_true.mpr
    intro query _member
    by_cases owner : query = who
    · subst query
      have slot : ((stepped who cap observer before).tasks who).callback = some cap := by simp only [stepped,setTask,↓reduceIte]
      rw [slot]
      exact contract
    · have other := (control_step_preserves_unselected_tasks_and_all_peer_work who cap observer before).1 query owner
      have slot := congrArg (fun task : MultiTargetFinalization.Task => task.callback) other
      rw [slot]
      cases callback : (before.tasks query).callback with
      | none => rfl
      | some foreign =>
        have original := valid_source_supplies_each_actual_capsule_contract cfg before query foreign valid callback
        have associated := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp original).1).1).1
        exact unchanged_capsule_contract_survives_with_current_association cfg before _ query foreign original associated
          (Nat.le_refl _) (congrArg (fun task : MultiTargetFinalization.Task => task.argumentObserver) other) rfl

theorem progressing_a_nonwaiting_capsule_keeps_every_actual_request_match
    (cfg : Config) (who : Fin 2) (old cap : Capsule) (observer : Option Nat) (before : State)
    (stored : (before.tasks who).callback = some old)
    (runnable : old.mode = .starting ∨ old.mode = .running) (running : cap.mode = .running) :
    ∀ request, MultiTargetPeerOperation.matchingWaitingRequest cfg request (stepped who cap observer before) =
      MultiTargetPeerOperation.matchingWaitingRequest cfg request before := by
  intro request
  unfold MultiTargetPeerOperation.matchingWaitingRequest
  simp only [stepped,setTask]
  by_cases owner : request.owner = who
  · rcases runnable with starting | wasRunning
    · simp only [owner,↓reduceIte,stored,running,starting]
    · simp only [owner,↓reduceIte,stored,running,wasRunning]
  · simp only [owner,↓reduceIte]

theorem progressing_a_nonwaiting_capsule_preserves_complete_peer_continuations
    (cfg : Config) (who : Fin 2) (old cap : Capsule) (observer : Option Nat) (before : State)
    (stored : (before.tasks who).callback = some old)
    (runnable : old.mode = .starting ∨ old.mode = .running) (running : cap.mode = .running)
    (target : cap.target = old.target) (returnSite : cap.returnTo = old.returnTo) :
    MultiTargetInvariant.peerContinuations cfg (stepped who cap observer before) =
      MultiTargetInvariant.peerContinuations cfg before := by
  let after := stepped who cap observer before
  have frame := control_step_preserves_unselected_tasks_and_all_peer_work who cap observer before
  have workSame (task : Fin 2) : (after.tasks task).peerWork = (before.tasks task).peerWork := frame.2 task
  have slot : (after.tasks who).callback = some cap := by simp only [after,stepped,setTask,↓reduceIte]
  have matching := progressing_a_nonwaiting_capsule_keeps_every_actual_request_match cfg who old cap observer before stored runnable running
  have workContract (task : Fin 2) : MultiTargetSymmetryValidity.peerWorkContract cfg after task =
      MultiTargetSymmetryValidity.peerWorkContract cfg before task := by
    unfold MultiTargetSymmetryValidity.peerWorkContract
    rw [workSame]
    cases pending : (before.tasks task).peerWork with
    | none => rfl
    | some work =>
      have sameMatch : MultiTargetPeerOperation.matchingWaitingRequest cfg work.request after =
          MultiTargetPeerOperation.matchingWaitingRequest cfg work.request before := matching work.request
      simp only [sameMatch]
      cases work.stage with
      | needsPop | afterPop =>
        by_cases owner : task = who
        · subst task
          rw [slot,stored]
          rfl
        · have other := frame.1 task owner
          rw [other]
      | awaitingChild =>
        by_cases owner : task = who
        · subst task
          rw [slot,stored]
          simp only [target,returnSite]
        · have other := frame.1 task owner
          rw [other]
  have ownerReturn : MultiTargetSymmetryValidity.peerReturnContract after who cap =
      MultiTargetSymmetryValidity.peerReturnContract before who old := by
    unfold MultiTargetSymmetryValidity.peerReturnContract
    rcases runnable with starting | wasRunning
    · simp only [running,starting,returnSite,workSame]
    · simp only [running,wasRunning,returnSite,workSame]
  have unchangedReturn (task : Fin 2) (other : Capsule) :
      MultiTargetSymmetryValidity.peerReturnContract after task other =
        MultiTargetSymmetryValidity.peerReturnContract before task other := by
    unfold MultiTargetSymmetryValidity.peerReturnContract
    simp only [workSame]
  have backward (task : Fin 2) :
      (match (after.tasks task).callback with
        | none => true | some current => MultiTargetSymmetryValidity.peerReturnContract after task current) =
      (match (before.tasks task).callback with
        | none => true | some current => MultiTargetSymmetryValidity.peerReturnContract before task current) := by
    by_cases owner : task = who
    · subst task
      rw [slot,stored]
      exact ownerReturn
    · have other := frame.1 task owner
      have callback := congrArg (fun task : MultiTargetFinalization.Task => task.callback) other
      rw [callback]
      cases storedOther : (before.tasks task).callback with
      | none => rfl
      | some otherCap => exact unchangedReturn task otherCap
  change ((([0,1] : List (Fin 2)).all (MultiTargetSymmetryValidity.peerWorkContract cfg after)) &&
      (([0,1] : List (Fin 2)).all fun task => match (after.tasks task).callback with
        | none => true | some current => MultiTargetSymmetryValidity.peerReturnContract after task current)) =
    ((([0,1] : List (Fin 2)).all (MultiTargetSymmetryValidity.peerWorkContract cfg before)) &&
      (([0,1] : List (Fin 2)).all fun task => match (before.tasks task).callback with
        | none => true | some current => MultiTargetSymmetryValidity.peerReturnContract before task current))
  simp only [List.all_cons,List.all_nil,Bool.and_true,workContract,backward]

theorem current_control_progress_preserves_scheduler_from_a_runnable_source
    (who : Fin 2) (old cap : Capsule) (observer : Option Nat) (before : State)
    (stored : (before.tasks who).callback = some old)
    (runnable : old.mode = .starting ∨ old.mode = .running)
    (scheduled : MultiTargetInvariant.scheduler before = true) :
    MultiTargetInvariant.scheduler (stepped who cap observer before) = true := by
  have selected : before.selected = who := by
    have schedule := List.all_eq_true.mp scheduled who (every_task_is_in_the_two_task_inventory who)
    simp only [stored] at schedule
    rcases runnable with starting | wasRunning
    · simp only [starting] at schedule
      exact of_decide_eq_true schedule
    · simp only [wasRunning] at schedule
      exact of_decide_eq_true schedule
  exact MultiTargetGuestControl.same_selection_and_other_tasks_preserve_scheduler before (stepped who cap observer before) who selected selected
    (control_step_preserves_unselected_tasks_and_all_peer_work who cap observer before).1 scheduled

theorem root_preserving_current_control_progress_preserves_complete_validity
    (cfg : Config) (who : Fin 2) (old cap : Capsule) (observer : Option Nat) (before : State)
    (valid : MultiTargetInvariant.Valid cfg before)
    (stored : (before.tasks who).callback = some old)
    (runnable : old.mode = .starting ∨ old.mode = .running) (running : cap.mode = .running)
    (target : cap.target = old.target) (ticket : cap.control.ticket = old.control.ticket)
    (task : cap.control.task = old.control.task) (returnSite : cap.returnTo = old.returnTo)
    (sameRoots : cap.control.roots = old.control.roots)
    (bounded : MultiTargetInvariant.observerBound before observer = true)
    (contract : capsuleContract cfg (stepped who cap observer before) who cap = true) :
    MultiTargetInvariant.Valid cfg (stepped who cap observer before) := by
  have stable := root_preserving_control_step_keeps_storage_domain_and_episode_accounting cfg who old cap observer before valid stored sameRoots bounded
  have guards := current_control_step_preserves_guard_authorization cfg who old cap observer before valid stored target ticket task contract
  have peers := (progressing_a_nonwaiting_capsule_preserves_complete_peer_continuations cfg who old cap observer before stored runnable running target returnSite).trans valid.peers
  have scheduled := current_control_progress_preserves_scheduler_from_a_runnable_source who old cap observer before stored runnable valid.scheduler
  exact ⟨stable.1,guards,stable.2.1,peers,scheduled,stable.2.2.1,stable.2.2.2⟩

end PerlLocal.MultiTargetControlStep
