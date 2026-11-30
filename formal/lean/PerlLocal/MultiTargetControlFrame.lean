import PerlLocal.MultiTargetDefaultGuest

/-! Current-state storage framing for actual async control operations. These
proof inventories do not add runtime scans or restore an earlier heap. -/
namespace PerlLocal.MultiTargetControlFrame
open MultiTargetFinalization
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

structure Frame (before after : State) : Prop where
  cells : after.cells = before.cells
  holders : after.holders = before.holders
  owners : after.owners = before.owners
  rows : after.rows = before.rows
  readonly : after.readonly = before.readonly
  contexts : ∀ task, (after.tasks task).context = (before.tasks task).context
  observers : ∀ task, (after.tasks task).argumentObserver = (before.tasks task).argumentObserver
  taskRoots : ∀ task, (after.tasks task).roots = (before.tasks task).roots
  nextTicket : after.nextTicket = before.nextTicket
  dispatched : after.dispatched = before.dispatched
  returned : after.returned = before.returned
  events : after.events = before.events

theorem control_frame_keeps_the_actual_global_root_inventory
    (before after : State) (frame : Frame before after) : roots after = roots before := by
  simp only [roots,frame.rows,frame.taskRoots]

theorem control_frame_preserves_ownership_domain_and_episode_accounting
    (cfg : Config) (before after : State) (valid : MultiTargetInvariant.Valid cfg before)
    (frame : Frame before after) :
    MultiTargetInvariant.Ownership cfg after ∧ MultiTargetInvariant.domain cfg after = true ∧
      MultiTargetInvariant.publication after = true ∧
      (after.dispatched.Pairwise (fun first second => first ≠ second) ∧
        ∀ ticket, ticket ∈ after.dispatched → ticket < after.nextTicket) := by
  have rootInventory := control_frame_keeps_the_actual_global_root_inventory before after frame
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro cell
    rw [frame.holders,rootInventory]
    exact valid.ownership.counted cell
  · rw [frame.cells,frame.holders]
    exact valid.ownership.occupied
  · intro target
    rw [frame.owners,frame.cells]
    exact valid.ownership.objects target
  · intro target
    rw [frame.rows,frame.cells]
    exact valid.ownership.live target
  · intro target
    rw [frame.rows]
    exact valid.ownership.canonical target
  · simpa only [MultiTargetInvariant.domain,MultiTargetInvariant.observerBound,frame.cells,frame.rows,
      frame.readonly,frame.contexts,frame.observers,frame.taskRoots] using valid.domain
  · have episodes : MultiTargetInvariant.episodeIdentities after = MultiTargetInvariant.episodeIdentities before := by
      simp only [MultiTargetInvariant.episodeIdentities,frame.rows,frame.returned]
    have original := valid.publication
    simp only [MultiTargetInvariant.publication,Bool.and_eq_true] at original ⊢
    refine ⟨⟨decide_eq_true ?_,decide_eq_true ?_⟩,?_⟩
    · rw [episodes]; exact of_decide_eq_true original.1.1
    · rw [episodes,frame.dispatched]; exact of_decide_eq_true original.1.2
    · apply List.all_eq_true.mpr
      intro identity member
      rw [episodes] at member
      have included := of_decide_eq_true (List.all_eq_true.mp original.2 identity member)
      exact decide_eq_true (by rw [frame.dispatched]; exact included)
  · rw [frame.dispatched,frame.nextTicket]
    exact valid.history

theorem actual_peer_request_keeps_current_storage_and_owning_roots
    (cfg : Config) (who peer : Fin 2) (before after : State)
    (actual : MultiTargetMessaging.requestPeer cfg who peer before = some after) :
    Frame before after := by
  unfold MultiTargetMessaging.requestPeer at actual
  simp only [Bind.bind,Option.bind_eq_some_iff] at actual
  obtain ⟨cap,stored,actual⟩ := actual
  cases mode : cap.mode <;> simp only [mode] at actual
  all_goals first | cases actual | skip
  split at actual
  · rename_i accepted
    have checked := accepted
    simp only [Bool.and_eq_true] at checked
    have distinct : who ≠ peer := (of_decide_eq_true checked.1.1.1.1.2).2.2
    cases actual
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,rfl,rfl,rfl,rfl⟩
    · intro task
      by_cases owner : task = who <;> by_cases worker : task = peer <;>
        simp only [MultiTargetCallback.setCapsule,setTask,owner,worker,distinct,Ne.symm distinct,↓reduceIte]
    · intro task
      by_cases owner : task = who <;> by_cases worker : task = peer <;>
        simp only [MultiTargetCallback.setCapsule,setTask,owner,worker,distinct,Ne.symm distinct,↓reduceIte]
    · intro task
      by_cases owner : task = who <;> by_cases worker : task = peer <;>
        simp only [MultiTargetFinalization.Task.roots,MultiTargetCallback.setCapsule,setTask,owner,worker,distinct,Ne.symm distinct,↓reduceIte,
          stored,Option.toList_some,List.flatMap_cons,List.flatMap_nil,TaskFinalizerCapsule.Control.roots]
  · cases actual

theorem actual_guarded_resume_keeps_current_storage_and_owning_roots
    (cfg : Config) (request : Request) (before after : State)
    (actual : MultiTargetMessaging.resumeAck cfg request before = some after) :
    Frame before after := by
  unfold MultiTargetMessaging.resumeAck at actual
  split at actual
  · unfold MultiTargetMessaging.resumeMatched at actual
    simp only [Bind.bind,Option.bind_eq_some_iff] at actual
    obtain ⟨cap,stored,actual⟩ := actual
    cases mode : cap.mode <;> simp only [mode] at actual
    all_goals first | cases actual | skip
    split at actual
    · cases actual
      refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,rfl,rfl,rfl,rfl⟩
      · intro task
        by_cases owner : task = request.owner <;>
          simp only [MultiTargetCallback.setCapsule,setTask,owner,↓reduceIte]
      · intro task
        by_cases owner : task = request.owner <;>
          simp only [MultiTargetCallback.setCapsule,setTask,owner,↓reduceIte]
      · intro task
        by_cases owner : task = request.owner <;>
          simp only [MultiTargetFinalization.Task.roots,MultiTargetCallback.setCapsule,setTask,owner,↓reduceIte,
            stored,Option.toList_some,List.flatMap_cons,List.flatMap_nil,TaskFinalizerCapsule.Control.roots]
    · cases actual
  · cases actual

end PerlLocal.MultiTargetControlFrame
