import PerlLocal.MultiTargetProtectedCapsule

/-! Shared no-child publication closure. Actual release branches must derive
storage ownership and this erasing footprint from the original needsPop source.
The peer publishes afterPop together with its actual shortened current view. -/
namespace PerlLocal.MultiTargetPeerPopClosure
open MultiTargetFinalization MultiTargetPeerPopSource MultiTargetProtectedCapsule
open MultiTargetGuestPeers MultiTargetGuestDomain
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def publishedView (request : Request) (remaining : List (Option Nat)) (before : State) : State :=
  setTask before request.peer { before.tasks request.peer with
    context := { (before.tasks request.peer).context with cells := remaining,releases := [] }
    peerWork := some { request,stage := .afterPop } }

structure Frame (request : Request) (remaining : List (Option Nat)) (before after : State) : Prop where
  nonstorage : ∃ cells holders owners, after = { publishedView request remaining before with cells,holders,owners }
  subheap : CellArenaLaws.Subheap before.cells after.cells
  length : after.cells.length = before.cells.length

theorem no_child_publication_keeps_the_actual_dequeued_roots
    (request : Request) (remaining : List (Option Nat)) (before after : State)
    (frame : Frame request remaining before after) : roots after = roots (dequeued request remaining before) := by
  obtain ⟨cells,holders,owners,same⟩ := frame.nonstorage
  have tasks (task : Fin 2) : (after.tasks task).roots = ((dequeued request remaining before).tasks task).roots := by
    by_cases peer : task = request.peer <;>
      simp only [same,publishedView,dequeued,setTask,peer,↓reduceIte,MultiTargetFinalization.Task.roots]
  have rows : after.rows = (dequeued request remaining before).rows := by rw [same]; rfl
  simp only [roots,rows,tasks]

theorem no_child_publication_does_not_create_a_parent_role
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (removed : Option Nat) (before after : State)
    (authority : Authority cfg request before) (frame : Frame request remaining before after)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,removed)) :
    ∀ parent, parent ∈ parentRoots after → parent ∈ parentRoots before := by
  have debt := actual_needs_pop_dequeue_has_exactly_the_removed_optional_holder_debt cfg request remaining removed before authority actualPosition
  have roots := no_child_publication_keeps_the_actual_dequeued_roots request remaining before after frame
  obtain ⟨cells,holders,owners,same⟩ := frame.nonstorage
  have canonical : canonicalRoots after = canonicalRoots before := by simp only [canonicalRoots,same,publishedView,setTask]
  intro parent member
  have positive : 0 < OwnershipCounters.occurrences parent (parentRoots after) := by
    have nonzero : OwnershipCounters.occurrences parent (parentRoots after) ≠ 0 := fun zero => ((OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero) member
    omega
  have delta := debt parent
  rw [← roots] at delta
  change OwnershipCounters.occurrences parent (canonicalRoots before ++ parentRoots before) =
    OwnershipCounters.occurrences parent (canonicalRoots after ++ parentRoots after) + _ at delta
  rw [canonical] at delta
  simp only [CounterRelease.occurrences_append] at delta
  have sourcePositive : 0 < OwnershipCounters.occurrences parent (parentRoots before) := by omega
  exact OwnershipCounters.positive_occurrences_witness_membership parent (parentRoots before) sourcePositive

theorem no_child_publication_preserves_the_complete_current_domain
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (removed : Option Nat) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (frame : Frame request remaining before after) (owned : MultiTargetInvariant.Ownership cfg after)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,removed)) :
    MultiTargetInvariant.domain cfg after = true := by
  obtain ⟨cells,holders,owners,same⟩ := frame.nonstorage
  have original := valid.domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original ⊢
  have rows : after.rows = before.rows := by rw [same]; rfl
  have bounds (observer : Option Nat) : MultiTargetInvariant.observerBound after observer = MultiTargetInvariant.observerBound before observer := by
    cases observer <;> simp only [MultiTargetInvariant.observerBound,frame.length]
  refine ⟨⟨⟨⟨CellArenaLaws.erasure_preserves_all_scalar_admission _ _ _ rfl original.1.1.1.1 frame.subheap,?_⟩,?_⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro target member
    rw [rows]
    apply List.all_eq_true.mpr
    intro child childMember
    have sourcePlain := List.all_eq_true.mp (List.all_eq_true.mp original.1.1.1.2 target member) child childMember
    have root : child ∈ roots after := List.mem_append_left _ (List.mem_flatMap.mpr ⟨target,member,by rw [rows]; exact childMember⟩)
    have nonzero : OwnershipCounters.occurrences child (roots after) ≠ 0 := fun zero => ((OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero) root
    have positive : 0 < OwnershipCounters.get cfg.keys after.holders child := by rw [owned.counted]; omega
    have occupied := owned.occupied child
    rw [decide_eq_true positive] at occupied
    cases loaded : CellOwners.lookup after.cells child with
    | none => rw [loaded] at occupied; cases occupied
    | some value =>
      have retained := frame.subheap child value loaded
      rw [retained] at sourcePlain
      exact sourcePlain
  · have readonly : after.readonly = before.readonly := by rw [same]; rfl
    rw [readonly]
    apply List.all_eq_true.mpr
    intro identity member
    simpa only [frame.length] using List.all_eq_true.mp original.1.1.2 identity member
  · apply List.all_eq_true.mpr
    intro task member
    have old := List.all_eq_true.mp original.1.2 task member
    by_cases peer : task = request.peer
    · subst task
      have observer : (after.tasks request.peer).argumentObserver = (before.tasks request.peer).argumentObserver := by simp only [same,publishedView,setTask,↓reduceIte]
      have context : (after.tasks request.peer).context = { (before.tasks request.peer).context with cells := remaining,releases := [] } := by simp only [same,publishedView,setTask,↓reduceIte]
      simpa only [observer,context,bounds,authority.empty] using old
    · have taskSame : after.tasks task = before.tasks task := by simp only [same,publishedView,setTask,peer,↓reduceIte]
      simpa only [taskSame,bounds] using old
  · have canonical : canonicalRoots after = canonicalRoots before := by simp only [canonicalRoots,rows]
    change (parentRoots after).all (fun parent => (canonicalRoots after).all (fun child => decide (parent ≠ child))) = true
    rw [canonical]
    apply List.all_eq_true.mpr
    intro parent member
    exact List.all_eq_true.mp original.2 parent
      (no_child_publication_does_not_create_a_parent_role cfg request remaining removed before after authority frame actualPosition parent member)

theorem no_child_publication_preserves_complete_current_peer_continuations
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (before after : State)
    (authority : Authority cfg request before) (frame : Frame request remaining before after) :
    MultiTargetInvariant.peerContinuations cfg after = true := by
  obtain ⟨cells,holders,owners,same⟩ := frame.nonstorage
  obtain ⟨owner,stored,waiting,noWork,site⟩ := authority.owner
  have ownerTask : after.tasks request.owner = before.tasks request.owner := by
    simp only [same,publishedView,setTask,Ne.symm authority.different,↓reduceIte]
  have work : (after.tasks request.peer).peerWork = some { request,stage := .afterPop } := by
    simp only [same,publishedView,setTask,↓reduceIte]
  have idle : (after.tasks request.peer).callback = none := by
    simpa only [same,publishedView,setTask,↓reduceIte] using authority.idle
  have rows : after.rows = before.rows := by rw [same]; rfl
  have matched : MultiTargetPeerOperation.matchingWaitingRequest cfg request after = true := by
    simpa only [MultiTargetPeerOperation.matchingWaitingRequest,ownerTask,rows] using authority.matched
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · apply List.all_eq_true.mpr
    intro task _member
    by_cases peer : task = request.peer
    · subst task
      simp only [work,Bool.and_eq_true]
      exact ⟨⟨rfl,matched⟩,by rw [idle]; rfl⟩
    · have isOwner : task = request.owner := by have different := authority.different; omega
      subst task; simp only [ownerTask,noWork]
  · apply List.all_eq_true.mpr
    intro task _member
    by_cases peer : task = request.peer
    · subst task; simp only [idle]
    · have isOwner : task = request.owner := by have different := authority.different; omega
      subst task
      simp only [ownerTask,stored,waiting,site,work,noWork,Option.isNone_none,and_self,decide_true,Bool.and_self]


theorem derived_no_child_storage_closes_to_complete_current_validity
    (cfg : Config) (request : Request) (remaining : List (Option Nat)) (removed : Option Nat) (before after : State)
    (valid : MultiTargetInvariant.Valid cfg before) (authority : Authority cfg request before)
    (frame : Frame request remaining before after) (owned : MultiTargetInvariant.Ownership cfg after)
    (actualPosition : StructuralArrayLifetime.removeLast (before.tasks request.peer).context.cells = some (remaining,removed)) :
    MultiTargetInvariant.Valid cfg after := by
  obtain ⟨cells,holders,owners,same⟩ := frame.nonstorage
  have rows : after.rows = before.rows := by rw [same]; rfl
  have readonly : after.readonly = before.readonly := by rw [same]; rfl
  have requests : after.nextRequest = before.nextRequest := by rw [same]; rfl
  have dispatched : after.dispatched = before.dispatched := by rw [same]; rfl
  have returned : after.returned = before.returned := by rw [same]; rfl
  have frontier : after.nextTicket = before.nextTicket := by rw [same]; rfl
  have selected : after.selected = before.selected := by rw [same]; rfl
  have callbacks (task : Fin 2) : (after.tasks task).callback = (before.tasks task).callback := by
    by_cases peer : task = request.peer <;> simp only [same,publishedView,setTask,peer,↓reduceIte]
  have observers (task : Fin 2) : (after.tasks task).argumentObserver = (before.tasks task).argumentObserver := by
    by_cases peer : task = request.peer <;> simp only [same,publishedView,setTask,peer,↓reduceIte]
  have guards := unchanged_capsules_and_rows_preserve_all_guard_contracts_through_rooted_erasure cfg before after valid owned
    frame.subheap rows readonly frame.length callbacks observers requests dispatched
  have schedule : MultiTargetInvariant.scheduler after = true := by
    simpa only [MultiTargetInvariant.scheduler,callbacks,selected] using valid.scheduler
  have publication : MultiTargetInvariant.publication after = true := by
    have inventory : MultiTargetInvariant.episodeIdentities after = MultiTargetInvariant.episodeIdentities before := by
      simp only [MultiTargetInvariant.episodeIdentities,rows,returned]
    unfold MultiTargetInvariant.publication
    rw [inventory,dispatched]
    exact valid.publication
  have history : after.dispatched.Pairwise (fun first second => first ≠ second) ∧ ∀ ticket, ticket ∈ after.dispatched → ticket < after.nextTicket := by
    rw [dispatched,frontier]; exact valid.history
  exact ⟨owned,guards,no_child_publication_preserves_the_complete_current_domain cfg request remaining removed before after valid authority frame owned actualPosition,
    no_child_publication_preserves_complete_current_peer_continuations cfg request remaining before after authority frame,
    schedule,publication,history⟩

end PerlLocal.MultiTargetPeerPopClosure
