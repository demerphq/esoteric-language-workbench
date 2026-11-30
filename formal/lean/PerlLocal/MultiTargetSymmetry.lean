import PerlLocal.MultiTargetGuestValidity

/-! Logical target renaming for the common storage/dispatch kernel. Physical
handles and scalar payloads do not change when row names are exchanged. -/
namespace PerlLocal.MultiTargetSymmetry
open MultiTargetFinalization
set_option autoImplicit false

def swapTarget : Target → Target
  | .first => .second
  | .second => .first

def swapConfig (cfg : Config) : Config := {
  keys := cfg.keys
  handles := fun target => cfg.handles (swapTarget target)
  distinctIndex := fun same => cfg.distinctIndex same.symm }

/-- Exchange only the keyed first/second owner subtrees. The scalar-holder
table is not renamed or reconstructed. -/
def swapOwnerTable : OwnershipCounters.Table → OwnershipCounters.Table
  | .empty => .empty
  | .node value zero one => .node value one zero

theorem swapping_target_names_twice_is_identity (target : Target) :
    swapTarget (swapTarget target) = target := by cases target <;> rfl

theorem swapping_owner_subtrees_twice_is_identity (table : OwnershipCounters.Table) :
    swapOwnerTable (swapOwnerTable table) = table := by cases table <;> rfl

theorem relabeled_full_handle_resolution_keeps_physical_identity (cfg : Config) (handle : WeakSlots.Handle) :
    MultiTargetFinalization.resolve (swapConfig cfg) handle = (MultiTargetFinalization.resolve cfg handle).map swapTarget := by
  have distinct : cfg.handles .first ≠ cfg.handles .second := fun same => cfg.distinctIndex (congrArg WeakSlots.Handle.index same)
  by_cases first : handle = cfg.handles .first
  · have notSecond : handle ≠ cfg.handles .second := by
      intro second
      exact cfg.distinctIndex (congrArg WeakSlots.Handle.index (first.symm.trans second))
    simp only [MultiTargetFinalization.resolve,swapConfig,swapTarget,first,notSecond,distinct,↓reduceIte,Option.map_some]
  · by_cases second : handle = cfg.handles .second
    · simp only [MultiTargetFinalization.resolve,swapConfig,swapTarget,first,second,Ne.symm distinct,↓reduceIte,Option.map_some]
    · simp only [MultiTargetFinalization.resolve,swapConfig,swapTarget,first,second,↓reduceIte,Option.map_none]

theorem owner_lookup_commutes_with_logical_target_swap (table : OwnershipCounters.Table) (target : Target) :
    OwnershipCounters.get targetKeys (swapOwnerTable table) (swapTarget target) =
      OwnershipCounters.get targetKeys table target := by cases table <;> cases target <;> rfl

theorem owner_put_commutes_with_logical_target_swap (table : OwnershipCounters.Table) (target : Target) (count : Nat) :
    Views.put (swapOwnerTable table) (targetKeys.key (swapTarget target)) count =
      swapOwnerTable (Views.put table (targetKeys.key target) count) := by
  cases table <;> cases target <;> rfl

theorem owner_compaction_commutes_with_subtree_swap
    (value : Option Nat) (zero one : OwnershipCounters.Table) :
    swapOwnerTable (Views.compact value zero one) = Views.compact value one zero := by
  cases value <;> cases zero <;> cases one <;> rfl

theorem owner_erasure_commutes_with_logical_target_swap (table : OwnershipCounters.Table) (target : Target) :
    Views.erase (swapOwnerTable table) (targetKeys.key (swapTarget target)) =
      swapOwnerTable (Views.erase table (targetKeys.key target)) := by
  cases table with
  | empty => cases target <;> rfl
  | node value zero one =>
    cases target with
    | first => exact (owner_compaction_commutes_with_subtree_swap value (Views.erase zero []) one).symm
    | second => exact (owner_compaction_commutes_with_subtree_swap value zero (Views.erase one [])).symm

theorem owner_acquisition_commutes_with_logical_target_swap (table : OwnershipCounters.Table) (target : Target) :
    OwnershipCounters.acquire targetKeys (swapOwnerTable table) (swapTarget target) =
      swapOwnerTable (OwnershipCounters.acquire targetKeys table target) := by
  simp only [OwnershipCounters.acquire,owner_lookup_commutes_with_logical_target_swap,
    owner_put_commutes_with_logical_target_swap]

theorem whole_owner_release_commutes_including_failure (table : OwnershipCounters.Table) (target : Target) :
    OwnershipCounters.release targetKeys (swapOwnerTable table) (swapTarget target) =
      (OwnershipCounters.release targetKeys table target).map (fun result => (swapOwnerTable result.1,result.2)) := by
  simp only [OwnershipCounters.release,owner_lookup_commutes_with_logical_target_swap]
  rcases count : OwnershipCounters.get targetKeys table target with _ | (_ | count)
  · rfl
  · simp only [owner_erasure_commutes_with_logical_target_swap,Option.map_some]
  · simp only [owner_put_commutes_with_logical_target_swap,Option.map_some]

def swapAction : ReferentDispatch.Action Target → ReferentDispatch.Action Target
  | .keep => .keep
  | .suppressed target => .suppressed (swapTarget target)
  | .begin target => .begin (swapTarget target)

def swapDispatchResult (result : ReferentDispatch.Result Target) : ReferentDispatch.Result Target := {
  objects := swapOwnerTable result.objects
  action := swapAction result.action }

/-- Both targets share one real decrement/guard kernel. Relabeling preserves
failure, suppression and entry decisions without changing the removed value. -/
theorem whole_referent_dispatch_commutes_including_failure
    (cfg : Config) (active : Target → Bool) (value : WeakSlots.Value) (owners : OwnershipCounters.Table) :
    ReferentDispatch.release targetKeys (MultiTargetFinalization.resolve (swapConfig cfg))
      (fun target => active (swapTarget target)) value (swapOwnerTable owners) =
      (ReferentDispatch.release targetKeys (MultiTargetFinalization.resolve cfg) active value owners).map swapDispatchResult := by
  cases value with
  | undef | text text | weak handle => rfl
  | strong handle =>
    simp only [ReferentDispatch.release,relabeled_full_handle_resolution_keeps_physical_identity]
    cases resolved : MultiTargetFinalization.resolve cfg handle with
    | none => simp only [Option.map_none,Bind.bind,Option.bind_none]
    | some target =>
      simp only [Option.map_some,Bind.bind,Option.bind_some,whole_owner_release_commutes_including_failure]
      cases released : OwnershipCounters.release targetKeys owners target with
      | none => simp only [Option.map_none,Option.bind_none]
      | some pair =>
        obtain ⟨counter,last⟩ := pair
        simp only [Option.map_some,Option.bind_some,swapping_target_names_twice_is_identity]
        cases last <;> cases active target <;> rfl

def swapRequest (request : Request) : Request := { request with target := swapTarget request.target }

def swapReturnSite : ReturnSite → ReturnSite
  | .guest => .guest
  | .peer request => .peer (swapRequest request)

def swapMode : CallbackMode → CallbackMode
  | .starting => .starting
  | .running => .running
  | .waiting request => .waiting (swapRequest request)
  | .answered request => .answered (swapRequest request)

def swapCapsule (cap : Capsule) : Capsule := {
  cap with target := swapTarget cap.target,mode := swapMode cap.mode,returnTo := swapReturnSite cap.returnTo }

def swapPeerWork (work : PeerWork) : PeerWork := { work with request := swapRequest work.request }

def swapTask (task : MultiTargetFinalization.Task) : MultiTargetFinalization.Task := {
  task with callback := task.callback.map swapCapsule,peerWork := task.peerWork.map swapPeerWork }

def swapReturn (entry : Target × Nat × Fin 2) : Target × Nat × Fin 2 :=
  (swapTarget entry.1,entry.2)

/-- Proof-level logical renaming; this is not an operational heap copy. The
arena, scalar-holder table, handles, readonly IDs and control frontier stay. -/
def swapState (state : State) : State := {
  state with owners := swapOwnerTable state.owners,rows := fun target => state.rows (swapTarget target)
             tasks := fun task => swapTask (state.tasks task),returned := state.returned.map swapReturn }

theorem swapping_request_tags_preserves_every_physical_capability (request : Request) :
    (swapRequest request).handle = request.handle ∧
      (swapRequest request).identity = request.identity ∧
      (swapRequest request).ticket = request.ticket ∧
      (swapRequest request).owner = request.owner ∧
      (swapRequest request).peer = request.peer ∧
      (swapRequest request).position = request.position ∧
      swapRequest (swapRequest request) = request := by
  cases request with
  | mk identity target handle ticket owner peer position => cases target <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem swapping_return_sites_twice_is_identity (site : ReturnSite) :
    swapReturnSite (swapReturnSite site) = site := by
  cases site with
  | guest => rfl
  | peer request => exact congrArg ReturnSite.peer (swapping_request_tags_preserves_every_physical_capability request).2.2.2.2.2.2

theorem swapping_callback_modes_twice_is_identity (mode : CallbackMode) :
    swapMode (swapMode mode) = mode := by
  cases mode with
  | starting | running => rfl
  | waiting request => exact congrArg CallbackMode.waiting (swapping_request_tags_preserves_every_physical_capability request).2.2.2.2.2.2
  | answered request => exact congrArg CallbackMode.answered (swapping_request_tags_preserves_every_physical_capability request).2.2.2.2.2.2

theorem swapping_capsules_twice_is_identity_and_keeps_control (cap : Capsule) :
    (swapCapsule cap).control = cap.control ∧ swapCapsule (swapCapsule cap) = cap := by
  refine ⟨rfl,?_⟩
  cases cap
  simp only [swapCapsule,swapping_target_names_twice_is_identity,swapping_callback_modes_twice_is_identity,swapping_return_sites_twice_is_identity]

theorem swapping_task_tags_keeps_its_exact_owning_roots (task : MultiTargetFinalization.Task) :
    (swapTask task).roots = task.roots := by
  cases callback : task.callback <;> simp only [MultiTargetFinalization.Task.roots,swapTask,callback,Option.map_none,Option.map_some,
    Option.toList_none,Option.toList_some,List.flatMap_nil,List.flatMap_cons,swapCapsule]

theorem swapping_rows_keeps_every_global_root_multiplicity (state : State) (cell : Nat) :
    OwnershipCounters.occurrences cell (roots (swapState state)) = OwnershipCounters.occurrences cell (roots state) := by
  simp only [roots,swapState,swapTarget,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    swapping_task_tags_keeps_its_exact_owning_roots,CounterRelease.occurrences_append]
  omega

theorem relabeling_keeps_current_weak_and_scalar_observations
    (cfg : Config) (state : State) (handle : WeakSlots.Handle) (who : Fin 2) (cell : Nat) :
    weakAlive (swapConfig cfg) (swapState state) handle = weakAlive cfg state handle ∧
      observedArgumentAlive (swapState state) who = observedArgumentAlive state who ∧
      writable (swapState state) cell = writable state cell := by
  refine ⟨?_,rfl,rfl⟩
  simp only [weakAlive,relabeled_full_handle_resolution_keeps_physical_identity]
  cases resolved : MultiTargetFinalization.resolve cfg handle with
  | none => rfl
  | some target => simp only [Option.map_some,swapState,swapping_target_names_twice_is_identity]

theorem logical_target_relabeling_preserves_complete_storage_ownership
    (cfg : Config) (state : State) (owned : MultiTargetInvariant.Ownership cfg state) :
    MultiTargetInvariant.Ownership (swapConfig cfg) (swapState state) := by
  refine ⟨?_,owned.occupied,?_,?_,?_⟩
  · intro cell
    change OwnershipCounters.get cfg.keys state.holders cell = _
    rw [swapping_rows_keeps_every_global_root_multiplicity]
    exact owned.counted cell
  · intro target
    have counter := owner_lookup_commutes_with_logical_target_swap state.owners (swapTarget target)
    rw [swapping_target_names_twice_is_identity] at counter
    change OwnershipCounters.get targetKeys (swapOwnerTable state.owners) target =
      CellOwners.cellCount (cfg.handles (swapTarget target)) state.cells
    rw [counter]
    exact owned.objects (swapTarget target)
  · intro target
    exact owned.live (swapTarget target)
  · intro target
    exact owned.canonical (swapTarget target)

end PerlLocal.MultiTargetSymmetry
