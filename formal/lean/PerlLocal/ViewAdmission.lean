import PerlLocal.ViewLifetime

/-! Explicit fresh admission from an unlocalized donor. This is a proposed
async access policy, not a Perl source operation or native atomic weak upgrade. -/
namespace PerlLocal.ViewAdmission
open ViewLifetime

/-- Attach actual positional occurrences, including duplicates. The caller
establishes that all these cells already have holders. -/
def attach (keys : OwnershipCounters.Encoding Nat) : List Nat → TextArena.State → TextArena.State
  | [], arena => arena
  | cell :: rest, arena => attach keys rest
      { arena with holders := OwnershipCounters.acquire keys arena.holders cell }

theorem attaching_counts_each_position (keys : OwnershipCounters.Encoding Nat)
    (shape : List Nat) (arena : TextArena.State) :
    (attach keys shape arena).cells = arena.cells ∧
    ∀ query, TextArena.count keys (attach keys shape arena) query =
      TextArena.count keys arena query + OwnershipCounters.occurrences query shape := by
  induction shape generalizing arena with
  | nil => exact ⟨rfl, fun _ => (Nat.add_zero _).symm⟩
  | cons cell rest ih =>
      rcases ih { arena with holders := OwnershipCounters.acquire keys arena.holders cell } with ⟨cells, counts⟩
      refine ⟨cells, ?_⟩
      intro query
      simp only [attach]
      rw [counts]
      change OwnershipCounters.get keys (OwnershipCounters.acquire keys arena.holders cell) query + _ = _
      rw [OwnershipCounters.acquiring_updates_exactly_one_count]
      simp only [OwnershipCounters.occurrences, TextArena.count]
      omega

theorem attaching_live_cells_preserves_coherence (keys : OwnershipCounters.Encoding Nat)
    (shape : List Nat) (arena : TextArena.State) (valid : TextArena.Coherent keys arena)
    (live : ∀ query, 0 < OwnershipCounters.occurrences query shape → 0 < TextArena.count keys arena query) :
    TextArena.Coherent keys (attach keys shape arena) := by
  have delta := attaching_counts_each_position keys shape arena
  refine ⟨?_, ?_⟩
  · intro query
    rw [delta.1, delta.2, valid.1]
    constructor
    · intro positive; omega
    · intro positive
      by_cases present : 0 < OwnershipCounters.occurrences query shape
      · exact live query present
      · omega
  · intro query value loaded
    rw [delta.1] at loaded
    exact valid.2 query value loaded

def admittedTask (cfg : Config) (task : ViewLifetime.Task) (shape : List Nat) : ViewLifetime.Task :=
  { task with shape := some shape, values := [.strong cfg.target] }

def install {size : Nat} (cfg : Config) (shape : List Nat) (state : State size) : State size :=
  { setTask state state.selected (admittedTask cfg (state.tasks state.selected) shape) with
    arena := attach cfg.keys shape state.arena
    targetCounter := OwnershipCounters.acquire TargetLifetime.encoding state.targetCounter () }

/-- The slot is an actual donor-owned independent strong value. No frame or
private localization stack is inherited. Existing captures in the recipient
remain its own. Admission is deliberately separate from selector switching. -/
def fromStrong {size : Nat} (cfg : Config) (donor : Fin size) (slot : Nat)
    (state : State size) : Option (State size) := do
  if (state.tasks state.selected).shape = none ∧ (state.tasks state.selected).empty = true ∧
      (state.tasks donor).frames = [] ∧ state.registry cfg.target = true then
    let shape ← (state.tasks donor).shape
    let value ← ArrayLocal.getAt (state.tasks donor).values slot
    if value = .strong cfg.target then some (install cfg shape state) else none
  else none

/-- A live weak handle does not pick a structural view implicitly. A matching
live observer and explicit authorized donor are both required. -/
def fromWeak {size : Nat} (cfg : Config) (donor : Fin size) (slot : Nat)
    (state : State size) : Option (State size) :=
  if state.observer = cfg.target ∧ state.registry state.observer = true
  then fromStrong cfg donor slot state else none

theorem admission_preserves_shared_ownership {size : Nat} (cfg : Config)
    (state after : State size) (donor : Fin size) (slot : Nat) (valid : Valid cfg state)
    (completed : fromStrong cfg donor slot state = some after) : Valid cfg after := by
  unfold fromStrong at completed
  simp only [Bind.bind, Option.bind] at completed
  split at completed
  next allowed =>
    rcases allowed with ⟨absent, empty, unlocalized, live⟩
    cases donorShape : (state.tasks donor).shape with
    | none => simp only [donorShape] at completed; cases completed
    | some shape =>
      simp only [donorShape] at completed
      cases incoming : ArrayLocal.getAt (state.tasks donor).values slot with
      | none => simp only [incoming] at completed; cases completed
      | some value =>
        simp only [incoming] at completed
        split at completed
        next strong =>
          cases completed
          have zero := (ViewLifetime.Task.empty_iff_no_owners _).mp empty
          have frames : (state.tasks state.selected).frames = [] := by
            have lengths : (state.tasks state.selected).values.length + (state.tasks state.selected).frames.length = 0 := zero
            have lengthZero : (state.tasks state.selected).frames.length = 0 := by omega
            cases h : (state.tasks state.selected).frames with
            | nil => rfl
            | cons first rest => simp only [h, List.length_cons] at lengthZero; omega
          let next := admittedTask cfg (state.tasks state.selected) shape
          have newOwners : next.owners = 1 := by
            simp only [next, admittedTask, ViewLifetime.Task.owners, frames, List.length_singleton, List.length_nil, Nat.add_zero]
          have objects := task_update_object_balance state state.selected next
          change objectOwners (install cfg shape state) + _ = objectOwners state + next.owners at objects
          have objectDelta : objectOwners (install cfg shape state) = objectOwners state + 1 := by omega
          have roots : ∀ query, holderCount (install cfg shape state) query =
              holderCount state query + OwnershipCounters.occurrences query shape := by
            intro query
            have balance := task_update_holder_balance state state.selected next query
            change holderCount (install cfg shape state) query + _ = _ at balance
            simp only [ViewLifetime.Task.roots, next, admittedTask, absent, frames,
              Option.getD_none, Option.getD_some, List.map_nil, List.nil_append,
              CounterRelease.occurrences_append, OwnershipCounters.occurrences] at balance
            omega
          have donorRoots : ∀ query, OwnershipCounters.occurrences query shape ≤ holderCount state query := by
            intro query
            -- Isolate the donor's summand using the existing finite-sum bound.
            have order := CellPool.erased_member_permutation (List.finRange size) donor (List.mem_finRange donor)
            have sum := permuted_nat_sums_are_equal _ _
              (order.map (fun peer => OwnershipCounters.occurrences query (state.tasks peer).roots))
            unfold holderCount total
            rw [sum]
            simp only [List.map_cons, List.sum_cons, ViewLifetime.Task.roots, donorShape,
              Option.getD_some, CounterRelease.occurrences_append]
            omega
          have coherent := attaching_live_cells_preserves_coherence cfg.keys shape state.arena valid.arena
            (fun query positive => by rw [valid.cells]; have bounded := donorRoots query; omega)
          have memory : MemoryValid cfg (install cfg shape state) := by
            refine ⟨coherent, ?_⟩
            intro query
            change TextArena.count cfg.keys (attach cfg.keys shape state.arena) query = _
            rw [(attaching_counts_each_position cfg.keys shape state.arena).2, valid.cells, roots]
          have core : CoreValid cfg (install cfg shape state) := by
            apply core_after_task_update cfg state (install cfg shape state) state.selected next valid.toCoreValid rfl
            · change OwnershipCounters.get TargetLifetime.encoding
                (OwnershipCounters.acquire TargetLifetime.encoding state.targetCounter ()) () = _
              rw [OwnershipCounters.acquiring_updates_exactly_one_count, valid.objects, objectDelta]
              rfl
            · rw [newOwners]; rfl
            · intro current member
              exact List.mem_singleton.mp member
            · change state.registry cfg.target = decide (0 < objectOwners (install cfg shape state))
              rw [live, objectDelta]
              exact (decide_eq_true (by omega)).symm
          exact ⟨memory, core⟩
        next rejected => cases completed
  next rejected => cases completed

theorem weak_admission_preserves_shared_ownership {size : Nat} (cfg : Config)
    (state after : State size) (donor : Fin size) (slot : Nat) (valid : Valid cfg state)
    (completed : fromWeak cfg donor slot state = some after) : Valid cfg after := by
  unfold fromWeak at completed
  split at completed
  · exact admission_preserves_shared_ownership cfg state after donor slot valid completed
  · cases completed

theorem dead_targets_cannot_be_readmitted {size : Nat} (cfg : Config)
    (state : State size) (donor : Fin size) (slot : Nat) (dead : state.registry cfg.target = false) :
    fromStrong cfg donor slot state = none ∧ fromWeak cfg donor slot state = none := by
  have failed : fromStrong cfg donor slot state = none := by simp only [fromStrong, dead, Bool.false_eq_true, and_false, ↓reduceIte]
  refine ⟨failed, ?_⟩
  unfold fromWeak
  split
  · exact failed
  · rfl

theorem admission_keeps_payloads_and_observations {size : Nat} (cfg : Config)
    (state after : State size) (donor : Fin size) (slot : Nat)
    (completed : fromStrong cfg donor slot state = some after) :
    after.arena.cells = state.arena.cells ∧ after.registry = state.registry ∧
    after.events = state.events ∧ after.observer = state.observer ∧ after.selected = state.selected := by
  unfold fromStrong at completed
  simp only [Bind.bind, Option.bind] at completed
  split at completed
  · cases shape : (state.tasks donor).shape <;> simp only [shape] at completed
    · cases completed
    · cases value : ArrayLocal.getAt (state.tasks donor).values slot <;> simp only [value] at completed
      · cases completed
      · split at completed
        · cases completed
          exact ⟨(attaching_counts_each_position cfg.keys _ state.arena).1, rfl, rfl, rfl, rfl⟩
        · cases completed
  · cases completed

/-- Sufficient operational guards, rather than an assumed successful result. -/
theorem authorized_admission_succeeds {size : Nat} (cfg : Config) (state : State size)
    (donor : Fin size) (slot : Nat) (shape : List Nat)
    (absent : (state.tasks state.selected).shape = none)
    (empty : (state.tasks state.selected).empty = true)
    (unlocalized : (state.tasks donor).frames = [])
    (live : state.registry cfg.target = true)
    (donorShape : (state.tasks donor).shape = some shape)
    (incoming : ArrayLocal.getAt (state.tasks donor).values slot = some (.strong cfg.target)) :
    fromStrong cfg donor slot state = some (install cfg shape state) := by
  simp only [fromStrong, absent, empty, unlocalized, live, and_self, ↓reduceIte,
    donorShape, incoming, Bind.bind, Option.bind]

theorem installation_has_exact_inventory_delta {size : Nat} (cfg : Config)
    (state : State size) (shape : List Nat)
    (absent : (state.tasks state.selected).shape = none)
    (frames : (state.tasks state.selected).frames = [])
    (values : (state.tasks state.selected).values = []) :
    objectOwners (install cfg shape state) = objectOwners state + 1 ∧
    (∀ query, holderCount (install cfg shape state) query =
      holderCount state query + OwnershipCounters.occurrences query shape) ∧
    (install cfg shape state).tasks state.selected =
      { shape := some shape, values := [.strong cfg.target], captured := (state.tasks state.selected).captured } ∧
    (∀ peer, peer ≠ state.selected → (install cfg shape state).tasks peer = state.tasks peer) := by
  have objects := task_update_object_balance state state.selected (admittedTask cfg (state.tasks state.selected) shape)
  change objectOwners (install cfg shape state) + _ = _ at objects
  simp only [ViewLifetime.Task.owners, admittedTask, frames, values, List.length_nil,
    List.length_singleton] at objects
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro query
    have roots := task_update_holder_balance state state.selected (admittedTask cfg (state.tasks state.selected) shape) query
    change holderCount (install cfg shape state) query + _ = _ at roots
    simp only [ViewLifetime.Task.roots, admittedTask, absent, frames, Option.getD_none,
      Option.getD_some, List.map_nil, List.nil_append, CounterRelease.occurrences_append,
      OwnershipCounters.occurrences] at roots
    omega
  · simp only [install, setTask, ↓reduceIte, admittedTask, frames]
  · intro peer different
    simp only [install, setTask, ite_eq_right different]

/-- Acquire one independent strong value in an already active view. The caller
must establish a real live source; this helper does not supply that authority. -/
def acquireActive {size : Nat} (cfg : Config) (state : State size) : State size :=
  { setTask state state.selected
      { state.tasks state.selected with values := .strong cfg.target :: (state.tasks state.selected).values } with
    targetCounter := OwnershipCounters.acquire TargetLifetime.encoding state.targetCounter () }

theorem acquiring_active_value_preserves_ownership {size : Nat} (cfg : Config)
    (state : State size) (valid : Valid cfg state)
    (live : state.registry cfg.target = true)
    (active : (state.tasks state.selected).shape.isSome = true) : Valid cfg (acquireActive cfg state) := by
  let next : ViewLifetime.Task := { state.tasks state.selected with
    values := .strong cfg.target :: (state.tasks state.selected).values }
  let result : State size := { setTask state state.selected next with
    targetCounter := OwnershipCounters.acquire TargetLifetime.encoding state.targetCounter () }
  have balance := task_update_object_balance state state.selected next
  change objectOwners result + (state.tasks state.selected).owners = objectOwners state + next.owners at balance
  have delta : objectOwners result = objectOwners state + 1 := by
    simp only [next, ViewLifetime.Task.owners, List.length_cons] at balance
    omega
  refine ⟨⟨valid.arena, ?_⟩, ?_⟩
  · intro cell
    change TextArena.count cfg.keys state.arena cell = holderCount (setTask state state.selected next) cell
    rw [values_update_keeps_child_inventory]
    exact valid.cells cell
  · apply core_after_task_update cfg state result state.selected next valid.toCoreValid rfl _ _ _ _
    · change OwnershipCounters.get TargetLifetime.encoding
        (OwnershipCounters.acquire TargetLifetime.encoding state.targetCounter ()) () = _
      rw [OwnershipCounters.acquiring_updates_exactly_one_count, valid.objects, delta]
      rfl
    · change (state.tasks state.selected).shape.isSome = decide (0 < next.owners)
      have positive : 0 < next.owners := by simp only [next, ViewLifetime.Task.owners, List.length_cons]; omega
      exact active.trans (decide_eq_true positive).symm
    · intro item member
      simp only [next, List.mem_cons] at member
      cases member with
      | inl same => exact same
      | inr member => exact valid.incoming state.selected item member
    · change state.registry cfg.target = decide (0 < objectOwners result)
      exact live.trans (decide_eq_true (by rw [delta]; omega)).symm

/-- Upgrade the explicit shared fixture observer without replacing an active
view. A frame-only owner need not have a strong value register to copy. -/
def upgradeActive {size : Nat} (cfg : Config) (state : State size) : Option (State size) :=
  if state.observer = cfg.target ∧ state.registry state.observer = true ∧
      (state.tasks state.selected).shape.isSome = true then some (acquireActive cfg state)
  else none

theorem active_weak_upgrade_preserves_ownership {size : Nat} (cfg : Config)
    (state after : State size) (valid : Valid cfg state)
    (completed : upgradeActive cfg state = some after) : Valid cfg after := by
  unfold upgradeActive at completed
  split at completed
  · rename_i allowed
    rcases allowed with ⟨handle, live, active⟩
    cases completed
    rw [handle] at live
    exact acquiring_active_value_preserves_ownership cfg state valid live active
  · cases completed

theorem weak_authorized_admission_succeeds {size : Nat} (cfg : Config) (state : State size)
    (donor : Fin size) (slot : Nat) (shape : List Nat)
    (observer : state.observer = cfg.target)
    (absent : (state.tasks state.selected).shape = none)
    (empty : (state.tasks state.selected).empty = true)
    (unlocalized : (state.tasks donor).frames = [])
    (live : state.registry cfg.target = true)
    (donorShape : (state.tasks donor).shape = some shape)
    (incoming : ArrayLocal.getAt (state.tasks donor).values slot = some (.strong cfg.target)) :
    fromWeak cfg donor slot state = some (install cfg shape state) := by
  simp only [fromWeak, observer, live, and_self, ↓reduceIte]
  exact authorized_admission_succeeds cfg state donor slot shape absent empty unlocalized live donorShape incoming

theorem active_upgrade_keeps_entire_arena_and_view {size : Nat} (cfg : Config)
    (state after : State size) (completed : upgradeActive cfg state = some after) :
    after.arena = state.arena ∧ after.registry = state.registry ∧ after.events = state.events ∧
    (after.tasks state.selected).shape = (state.tasks state.selected).shape ∧
    (after.tasks state.selected).frames = (state.tasks state.selected).frames ∧
    (after.tasks state.selected).captured = (state.tasks state.selected).captured ∧
    (after.tasks state.selected).values = .strong cfg.target :: (state.tasks state.selected).values := by
  unfold upgradeActive at completed
  split at completed
  · cases completed
    simp only [acquireActive, setTask, ↓reduceIte, and_self]
  · cases completed


theorem mismatched_observer_cannot_upgrade_even_if_live {size : Nat} (cfg : Config)
    (state : State size) (donor : Fin size) (slot : Nat) (different : state.observer ≠ cfg.target) :
    fromWeak cfg donor slot state = none ∧ upgradeActive cfg state = none := by
  simp only [fromWeak, upgradeActive, different, false_and, ↓reduceIte, and_self]


theorem successful_admission_uses_actual_donor {size : Nat} (cfg : Config)
    (state after : State size) (donor : Fin size) (slot : Nat)
    (completed : fromStrong cfg donor slot state = some after) :
    ∃ shape, (state.tasks state.selected).shape = none ∧
      (state.tasks state.selected).empty = true ∧ (state.tasks donor).frames = [] ∧
      state.registry cfg.target = true ∧ (state.tasks donor).shape = some shape ∧
      ArrayLocal.getAt (state.tasks donor).values slot = some (.strong cfg.target) ∧
      after = install cfg shape state := by
  unfold fromStrong at completed
  simp only [Bind.bind, Option.bind] at completed
  split at completed
  next allowed =>
    rcases allowed with ⟨absent, empty, frames, live⟩
    cases shape : (state.tasks donor).shape with
    | none => simp only [shape] at completed; cases completed
    | some cells =>
      simp only [shape] at completed
      cases loaded : ArrayLocal.getAt (state.tasks donor).values slot with
      | none => simp only [loaded] at completed; cases completed
      | some value =>
        simp only [loaded] at completed
        split at completed
        next strong =>
          cases completed
          exact ⟨cells, absent, empty, frames, live, rfl, congrArg some strong, rfl⟩
        next rejected => cases completed
  next rejected => cases completed


inductive Action (size : Nat) where
  | view (action : ViewLifetime.Action size)
  | strong (donor : Fin size) (slot : Nat)
  | weak (donor : Fin size) (slot : Nat)
  | upgradeActive

def step {size : Nat} (cfg : Config) (action : Action size) (state : State size) : Option (State size) :=
  match action with
  | .view action => ViewLifetime.step cfg action state
  | .strong donor slot => fromStrong cfg donor slot state
  | .weak donor slot => fromWeak cfg donor slot state
  | .upgradeActive => upgradeActive cfg state

def run {size : Nat} (cfg : Config) : List (Action size) → State size → Option (State size)
  | [], state => some state
  | action :: rest, state => (step cfg action state).bind (run cfg rest)

theorem finite_schedules_with_admission_preserve_ownership {size : Nat} (cfg : Config)
    (actions : List (Action size)) (state after : State size) (valid : Valid cfg state)
    (completed : run cfg actions state = some after) : Valid cfg after := by
  induction actions generalizing state with
  | nil => cases completed; exact valid
  | cons action rest ih =>
      cases executed : step cfg action state with
      | none => simp only [run, executed, Option.bind_none] at completed; cases completed
      | some next =>
          have safe : Valid cfg next := by
            cases action with
            | view action => exact every_successful_step_preserves_shared_ownership cfg action state next valid executed
            | strong donor slot => exact admission_preserves_shared_ownership cfg state next donor slot valid executed
            | weak donor slot => exact weak_admission_preserves_shared_ownership cfg state next donor slot valid executed
            | upgradeActive => exact active_weak_upgrade_preserves_ownership cfg state next valid executed
          simp only [run, executed, Option.bind_some] at completed
          exact ih next safe completed


end PerlLocal.ViewAdmission
