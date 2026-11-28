import PerlLocal.CellOwners

/-! Fixed finite task set over shared cells and current weak liveness. Peer
holdings enter the scalar kernel only as read-only ambient summaries. Folds
are specification algorithms; no efficient incremental counter layout is proved. -/
namespace PerlLocal.CellPool
open WeakSlots (Handle Value Registry Event)
open CellOwners (Loc Cells lookup cellCount)

local instance finEquality {size : Nat} : BEq (Fin size) := ⟨fun left right => decide (left = right)⟩
local instance finEqualityIsReflexive {size : Nat} : ReflBEq (Fin size) where
  rfl := by intro identity; exact decide_eq_true rfl
local instance finEqualityIsLawful {size : Nat} : LawfulBEq (Fin size) where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

structure Task where
  slot : Loc
  saved : List Loc := []
  captured : List Loc := []
  external : List Value := []
  deriving DecidableEq, Repr

def Task.holders (task : Task) : List Loc := task.slot :: (task.saved ++ task.captured)

structure Pool (size : Nat) where
  cells : Cells
  registry : Registry
  tasks : Fin size → Task
  events : List Event := []
  selected : Fin size

def peerIDs (size : Nat) (task : Fin size) : List (Fin size) := (List.finRange size).erase task

theorem erased_nodup_membership {size : Nat} (ids : List (Fin size)) (task peer : Fin size)
    (unique : ids.Nodup) : peer ∈ ids.erase task ↔ peer ∈ ids ∧ peer ≠ task := by
  induction ids with
  | nil => simp only [List.erase_nil, List.not_mem_nil, false_and, iff_self]
  | cons head rest ih =>
      have clean := List.nodup_cons.mp unique
      by_cases same : head = task
      · subst head
        rw [List.erase_cons_head]
        constructor
        · intro member
          exact ⟨List.mem_cons_of_mem _ member, fun equal => clean.1 (equal ▸ member)⟩
        · rintro ⟨member, different⟩
          rcases List.mem_cons.mp member with equal | member
          · exact False.elim (different equal)
          · exact member
      · have notEqual : ¬(head == task) = true := fun equal => same (of_decide_eq_true equal)
        rw [List.erase_cons_tail notEqual]
        rw [List.mem_cons, ih clean.2, List.mem_cons]
        constructor
        · intro member
          rcases member with equal | ⟨member, different⟩
          · exact ⟨Or.inl equal, fun bad => same (equal.symm.trans bad)⟩
          · exact ⟨Or.inr member, different⟩
        · rintro ⟨member, different⟩
          rcases member with equal | member
          · exact Or.inl equal
          · exact Or.inr ⟨member, different⟩

theorem erased_member_permutation {size : Nat} (ids : List (Fin size)) (task : Fin size) (member : task ∈ ids) :
    ids.Perm (task :: ids.erase task) := by
  induction ids with
  | nil => cases member
  | cons head rest ih =>
      by_cases same : head = task
      · subst head; rw [List.erase_cons_head]
      · have notEqual : ¬(head == task) = true := fun equal => same (of_decide_eq_true equal)
        rw [List.erase_cons_tail notEqual]
        have inRest : task ∈ rest := by
          rcases List.mem_cons.mp member with equal | member
          · exact False.elim (same equal.symm)
          · exact member
        exact (List.Perm.cons head (ih inRest)).trans (List.Perm.swap task head _)

theorem member_peer_ids {size : Nat} (task peer : Fin size) : peer ∈ peerIDs size task ↔ peer ≠ task := by
  constructor
  · intro member same
    subst peer
    exact (erased_nodup_membership (List.finRange size) task task (List.nodup_finRange size)).mp member |>.2 rfl
  · intro distinct
    exact (erased_nodup_membership (List.finRange size) task peer (List.nodup_finRange size)).mpr ⟨List.mem_finRange peer, distinct⟩

def peerHolders {size : Nat} (pool : Pool size) (task : Fin size) : List Loc :=
  (peerIDs size task).flatMap fun peer => (pool.tasks peer).holders

def peerValues {size : Nat} (pool : Pool size) (task : Fin size) : List Value :=
  (peerIDs size task).flatMap fun peer => (pool.tasks peer).external

def snapshot {size : Nat} (pool : Pool size) (task : Fin size) : CellOwners.State where
  cells := pool.cells
  slot := (pool.tasks task).slot
  saved := (pool.tasks task).saved
  captured := (pool.tasks task).captured
  external := (pool.tasks task).external
  ambient := peerHolders pool task
  ambientValues := peerValues pool task
  registry := pool.registry
  events := pool.events

def Coherent {size : Nat} (pool : Pool size) : Prop :=
  ∀ location, (∃ value, lookup pool.cells location = some value) ↔ ∃ task, location ∈ (pool.tasks task).holders

theorem snapshot_holders_are_exactly_global_holders {size : Nat} (pool : Pool size) (task : Fin size) (location : Loc) :
    location ∈ CellOwners.holders (snapshot pool task) ↔ ∃ peer, location ∈ (pool.tasks peer).holders := by
  have roots : location ∈ peerHolders pool task ↔ ∃ peer, peer ≠ task ∧ location ∈ (pool.tasks peer).holders := by
    simp only [peerHolders, List.mem_flatMap, member_peer_ids]
  change location ∈ (pool.tasks task).slot :: ((pool.tasks task).saved ++ (pool.tasks task).captured ++ peerHolders pool task) ↔ _
  simp only [List.mem_cons, List.mem_append, roots]
  constructor
  · intro member
    rcases member with current | remaining
    · exact ⟨task, List.mem_cons.mpr (Or.inl current)⟩
    · rcases remaining with localRoot | ⟨peer, distinct, held⟩
      · exact ⟨task, List.mem_cons.mpr (Or.inr (List.mem_append.mpr localRoot))⟩
      · exact ⟨peer, held⟩
  · rintro ⟨peer, member⟩
    by_cases same : peer = task
    · subst peer
      simp only [Task.holders, List.mem_cons, List.mem_append] at member
      rcases member with current | saved | captured
      · exact Or.inl current
      · exact Or.inr (Or.inl (Or.inl saved))
      · exact Or.inr (Or.inl (Or.inr captured))
    · exact Or.inr (Or.inr ⟨peer, same, member⟩)

theorem snapshot_coherence_iff_global_coherence {size : Nat} (pool : Pool size) (task : Fin size) :
    CellOwners.Coherent (snapshot pool task) ↔ Coherent pool := by
  constructor
  · intro localWell location
    exact (localWell location).trans (snapshot_holders_are_exactly_global_holders pool task location)
  · intro globalWell location
    exact (globalWell location).trans (snapshot_holders_are_exactly_global_holders pool task location).symm

def payload (state : CellOwners.State) : Task :=
  { slot := state.slot, saved := state.saved, captured := state.captured, external := state.external }

def commit {size : Nat} (task : Fin size) (result : CellOwners.State) (pool : Pool size) : Pool size :=
  { pool with cells := result.cells, registry := result.registry, events := result.events, tasks := fun peer => if peer = task then payload result else pool.tasks peer }

theorem commit_keeps_peer_payload {size : Nat} (pool : Pool size) (task peer : Fin size) (result : CellOwners.State)
    (distinct : peer ≠ task) : (commit task result pool).tasks peer = pool.tasks peer := by
  simp only [commit, ite_eq_right distinct]

theorem flat_map_congr_on (inputs : List α) (first second : α → List β)
    (same : ∀ value ∈ inputs, first value = second value) : inputs.flatMap first = inputs.flatMap second := by
  induction inputs with
  | nil => rfl
  | cons value rest ih =>
      simp only [List.flatMap_cons, same value (by simp)]
      rw [ih (fun item member => same item (List.mem_cons_of_mem _ member))]

theorem commit_keeps_peer_holders {size : Nat} (pool : Pool size) (task : Fin size) (result : CellOwners.State) :
    peerHolders (commit task result pool) task = peerHolders pool task := by
  apply flat_map_congr_on
  intro peer member
  rw [commit_keeps_peer_payload pool task peer result (member_peer_ids task peer |>.mp member)]

theorem commit_keeps_peer_values {size : Nat} (pool : Pool size) (task : Fin size) (result : CellOwners.State) :
    peerValues (commit task result pool) task = peerValues pool task := by
  apply flat_map_congr_on
  intro peer member
  rw [commit_keeps_peer_payload pool task peer result (member_peer_ids task peer |>.mp member)]

theorem snapshot_committed_task {size : Nat} (pool : Pool size) (task : Fin size) (result : CellOwners.State)
    (ambient : result.ambient = peerHolders pool task) (values : result.ambientValues = peerValues pool task) :
    snapshot (commit task result pool) task = result := by
  unfold snapshot
  rw [commit_keeps_peer_holders, commit_keeps_peer_values]
  cases result
  simp only [commit, ↓reduceIte, payload] at ambient values ⊢
  cases ambient
  cases values
  rfl

def executeAt {size : Nat} (task : Fin size) (action : CellOwners.Action) (pool : Pool size) : Option (Pool size) :=
  (CellOwners.execute action (snapshot pool task)).map fun result => commit task result pool

theorem actual_task_step_preserves_global_cell_ownership {size : Nat} (task : Fin size) (action : CellOwners.Action)
    (pool result : Pool size) (well : Coherent pool) (executed : executeAt task action pool = some result) : Coherent result := by
  cases step : CellOwners.execute action (snapshot pool task) with
  | none => simp only [executeAt, step, Option.map_none] at executed; cases executed
  | some next =>
      simp only [executeAt, step, Option.map_some, Option.some.injEq] at executed
      subst result
      have oldWell := (snapshot_coherence_iff_global_coherence pool task).mpr well
      have nextWell := CellOwners.actual_operation_preserves_cell_ownership action _ next oldWell step
      have readOnly := CellOwners.actual_operation_keeps_peer_summaries action _ next step
      apply (snapshot_coherence_iff_global_coherence _ task).mp
      rw [snapshot_committed_task pool task next readOnly.1 readOnly.2]
      exact nextWell

theorem value_count_append (handle : Handle) (first last : List Value) :
    WeakSlots.count handle (first ++ last) = WeakSlots.count handle first + WeakSlots.count handle last := by
  induction first with
  | nil => simp only [List.nil_append, WeakSlots.count, Nat.zero_add]
  | cons value rest ih => simp only [List.cons_append, WeakSlots.count, ih, Nat.add_assoc]

theorem external_value_count_ignores_task_order {size : Nat} (pool : Pool size) (handle : Handle)
    (first last : List (Fin size)) (permutation : first.Perm last) :
    WeakSlots.count handle (first.flatMap fun task => (pool.tasks task).external) =
      WeakSlots.count handle (last.flatMap fun task => (pool.tasks task).external) := by
  induction permutation with
  | nil => rfl
  | cons task permutation ih => simp only [List.flatMap_cons, value_count_append, ih]
  | swap first second rest => simp only [List.flatMap_cons, value_count_append]; omega
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

def strongCount {size : Nat} (pool : Pool size) (handle : Handle) : Nat :=
  cellCount handle pool.cells + WeakSlots.count handle ((List.finRange size).flatMap fun task => (pool.tasks task).external)

theorem every_snapshot_counts_each_object_owner_once {size : Nat} (pool : Pool size) (task : Fin size) (handle : Handle) :
    CellOwners.strongCount (snapshot pool task) handle = strongCount pool handle := by
  have permutation := erased_member_permutation (List.finRange size) task (List.mem_finRange task)
  have counted := external_value_count_ignores_task_order pool handle _ _ permutation
  simp only [List.flatMap_cons, value_count_append] at counted
  simp only [CellOwners.strongCount, snapshot, strongCount, peerValues, peerIDs]
  omega

def select {size : Nat} (task : Fin size) (pool : Pool size) : Pool size := { pool with selected := task }

theorem selection_keeps_all_snapshots_counts_and_events {size : Nat} (pool : Pool size) (task peer : Fin size) (handle : Handle) :
    snapshot (select task pool) peer = snapshot pool peer ∧
    strongCount (select task pool) handle = strongCount pool handle ∧ (select task pool).events = pool.events := by
  exact ⟨rfl, rfl, rfl⟩

def execute {size : Nat} (action : CellOwners.Action) (pool : Pool size) : Option (Pool size) :=
  executeAt pool.selected action pool

def interleave {size : Nat} : List (Fin size × CellOwners.Action) → Pool size → Option (Pool size)
  | [], pool => some pool
  | (task, action) :: rest, pool => (execute action (select task pool)).bind (interleave rest)

theorem arbitrary_successful_interleaving_preserves_global_ownership {size : Nat}
    (actions : List (Fin size × CellOwners.Action)) (pool result : Pool size) (well : Coherent pool)
    (executed : interleave actions pool = some result) : Coherent result := by
  induction actions generalizing pool with
  | nil => cases executed; exact well
  | cons action rest ih =>
      cases step : execute action.2 (select action.1 pool) with
      | none => simp only [interleave, step, Option.bind_none] at executed; cases executed
      | some next =>
          simp only [interleave, step, Option.bind_some] at executed
          exact ih next (actual_task_step_preserves_global_cell_ownership action.1 action.2 (select action.1 pool) next well step) executed

theorem step_keeps_other_tasks_control_payload {size : Nat} (pool result : Pool size) (task peer : Fin size)
    (action : CellOwners.Action) (different : peer ≠ task) (executed : executeAt task action pool = some result) :
    result.tasks peer = pool.tasks peer := by
  cases stepped : CellOwners.execute action (snapshot pool task) with
  | none => simp only [executeAt, stepped, Option.map_none] at executed; cases executed
  | some next =>
      simp only [executeAt, stepped, Option.map_some, Option.some.injEq] at executed
      subst result
      exact commit_keeps_peer_payload pool task peer next different

theorem empty_capture_register_cannot_consume_peer_holdings {size : Nat} (pool : Pool size) (task : Fin size)
    (empty : (pool.tasks task).captured = []) : executeAt task .dropCapture pool = none := by
  simp only [executeAt, CellOwners.execute, CellOwners.dropCapture, snapshot, empty, Option.map_none]

theorem empty_value_register_cannot_consume_peer_values {size : Nat} (pool : Pool size) (task : Fin size)
    (empty : (pool.tasks task).external = []) : executeAt task .dropExternal pool = none := by
  simp only [executeAt, CellOwners.execute, CellOwners.dropExternal, snapshot, empty, Option.map_none]

/-- Explicit admitted sharing operation; this does not specify arbitrary source
access authority or actor ownership-transfer semantics. -/
def shareCurrent {size : Nat} (source target : Fin size) (pool : Pool size) : Option (Pool size) :=
  executeAt target (.capture (pool.tasks source).slot) pool

theorem sharing_current_cell_preserves_global_ownership {size : Nat} (pool result : Pool size)
    (source target : Fin size) (well : Coherent pool) (shared : shareCurrent source target pool = some result) : Coherent result :=
  actual_task_step_preserves_global_cell_ownership target _ pool result well shared

theorem task_step_cannot_retire_a_globally_owned_referent {size : Nat} (pool result : Pool size)
    (task : Fin size) (action : CellOwners.Action) (handle : Handle)
    (executed : executeAt task action pool = some result) (remaining : 0 < strongCount result handle) :
    result.registry handle = pool.registry handle := by
  cases stepped : CellOwners.execute action (snapshot pool task) with
  | none => simp only [executeAt, stepped, Option.map_none] at executed; cases executed
  | some next =>
      simp only [executeAt, stepped, Option.map_some, Option.some.injEq] at executed
      subst result
      have readOnly := CellOwners.actual_operation_keeps_peer_summaries action _ next stepped
      have counts := every_snapshot_counts_each_object_owner_once (commit task next pool) task handle
      rw [snapshot_committed_task pool task next readOnly.1 readOnly.2] at counts
      have localPositive : 0 < CellOwners.strongCount next handle := by rw [counts]; exact remaining
      exact CellOwners.actual_operation_preserves_liveness_of_remaining_owners action _ next handle stepped localPositive

/-- Topology alone depends on ambient cell holders, not ambient value counts.
This intentionally weaker boundary makes the negative liveness control precise. -/
theorem committing_preserves_topology_from_cell_holders {size : Nat} (pool : Pool size) (task : Fin size)
    (result : CellOwners.State) (well : CellOwners.Coherent result)
    (ambient : result.ambient = peerHolders pool task) : Coherent (commit task result pool) := by
  apply (snapshot_coherence_iff_global_coherence _ task).mp
  unfold CellOwners.Coherent at well ⊢
  intro location
  have current := well location
  unfold snapshot
  rw [commit_keeps_peer_holders]
  simpa only [commit, payload, ↓reduceIte, CellOwners.holders, ambient] using current

end PerlLocal.CellPool
