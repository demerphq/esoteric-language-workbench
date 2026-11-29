import PerlLocal.ViewFraming

/-! A shared scalar cell owns one strong array value, independently of its
reader aliases. Context zero stores that actual value and a bounded source
view; positive contexts are user tasks. No writable parent contents yet. -/
namespace PerlLocal.SharedParentView
open ViewLifetime

structure State (size : Nat) where
  core : ViewLifetime.State (size + 1)
  aliases : List (Fin size)
  holders : OwnershipCounters.Table
  selected : Fin size

def source {size : Nat} : Fin (size + 1) := 0

def payload {size : Nat} (state : State size) : Option WeakSlots.Value :=
  ArrayLocal.getAt (state.core.tasks source).values 0

structure Valid {size : Nat} (cfg : Config) (state : State size) : Prop where
  core : ViewLifetime.Valid cfg state.core
  counted : OwnershipCounters.get TargetLifetime.encoding state.holders () = state.aliases.length
  stored : (state.core.tasks source).values = if state.aliases.isEmpty then [] else [.strong cfg.target]
  frames : (state.core.tasks source).frames = []
  captured : (state.core.tasks source).captured = []
  caller : state.core.selected = state.selected.succ

def authorized {size : Nat} (state : State size) (slot : Nat) : Bool :=
  match ArrayLocal.getAt state.aliases slot with
  | none => false
  | some owner => decide (owner = state.selected)

/-- The loaded reference selects the CALLER's view. Inactive dereference is
unsupported until explicit copying/admission. A borrow cannot escape this step. -/
def read {size : Nat} (cfg : Config) (slot index : Nat) (state : State size) : Option String :=
  if authorized state slot then
    match payload state with
    | some (.strong target) => if target = cfg.target ∧ state.core.registry target = true
        then readAt state.core state.selected.succ index else none
    | _ => none
  else none

/-- Explicit authorized transfer of a cell handle; it adds no array value. -/
def shareAlias {size : Nat} (slot : Nat) (recipient : Fin size) (state : State size) : Option (State size) :=
  if authorized state slot then payload state |>.map fun _ => { state with
    aliases := recipient :: state.aliases
    holders := OwnershipCounters.acquire TargetLifetime.encoding state.holders () }
  else none

/-- Remove an actual holder register by index, preserving all other registers. -/
def removeAlias {size : Nat} : Nat → List (Fin size) → Option (Fin size × List (Fin size))
  | _, [] => none
  | 0, owner :: rest => some (owner, rest)
  | index + 1, owner :: rest => (removeAlias index rest).map fun (removed, remaining) => (removed, owner :: remaining)

theorem removing_alias_loads_and_consumes_one_register {size : Nat} (slot : Nat)
    (aliases remaining : List (Fin size)) (owner : Fin size)
    (completed : removeAlias slot aliases = some (owner, remaining)) :
    ArrayLocal.getAt aliases slot = some owner ∧ remaining.length + 1 = aliases.length := by
  induction aliases generalizing slot remaining with
  | nil => cases slot <;> cases completed
  | cons first rest ih =>
      cases slot with
      | zero => cases completed; exact ⟨rfl, rfl⟩
      | succ index =>
          simp only [removeAlias, Option.map_eq_some_iff] at completed
          rcases completed with ⟨⟨removed, tail⟩, executed, same⟩
          cases same
          have result := ih index tail executed
          exact ⟨result.1, by simp only [List.length_cons]; omega⟩

theorem removing_alias_preserves_every_other_register {size : Nat} (slot : Nat)
    (aliases remaining : List (Fin size)) (owner : Fin size)
    (completed : removeAlias slot aliases = some (owner, remaining)) :
    ∃ before after, aliases = before ++ owner :: after ∧ remaining = before ++ after ∧ before.length = slot := by
  induction aliases generalizing slot remaining with
  | nil => cases slot <;> cases completed
  | cons first rest ih =>
      cases slot with
      | zero => cases completed; exact ⟨[], rest, rfl, rfl, rfl⟩
      | succ index =>
          simp only [removeAlias, Option.map_eq_some_iff] at completed
          rcases completed with ⟨⟨removed, tail⟩, executed, same⟩
          cases same
          rcases ih index tail executed with ⟨before, after, original, remaining, length⟩
          exact ⟨first :: before, after, by rw [original]; rfl,
            by rw [remaining]; rfl, by rw [List.length_cons, length]⟩

/-- Release the selected actual register independently of peer release order. -/
def dropAliasAt {size : Nat} (cfg : Config) (slot : Nat) (state : State size) : Option (State size) := do
  let (owner, rest) ← removeAlias slot state.aliases
  if owner = state.selected then
    let (counter, last) ← OwnershipCounters.release TargetLifetime.encoding state.holders ()
    let staged := { state with aliases := rest, holders := counter }
    if last then
      let core ← ViewLifetime.dropValue cfg (select source state.core)
      some { staged with core := select state.selected.succ core }
    else some staged
  else none

def dropAlias {size : Nat} (cfg : Config) (state : State size) : Option (State size) :=
  dropAliasAt cfg 0 state

/-- Copy the actual scalar value. Active tasks retain their current view,
including frame-only views; inactive tasks use the cell's source shape. -/
def copy {size : Nat} (cfg : Config) (slot : Nat) (state : State size) : Option (State size) :=
  if authorized state slot then
    match payload state with
    | some (.strong target) => if target = cfg.target ∧ state.core.registry target = true then
        if (state.core.tasks state.selected.succ).shape.isSome then
          some { state with core := ViewAdmission.acquireActive cfg (select state.selected.succ state.core) }
        else (ViewAdmission.fromStrong cfg source 0 (select state.selected.succ state.core)).map fun core => { state with core }
      else none
    | _ => none
  else none

def liftAction {size : Nat} : ViewLifetime.Action size → ViewLifetime.Action (size + 1)
  | .select task => .select task.succ
  | .copyValue slot => .copyValue slot
  | .dropValue => .dropValue
  | .enter selector text => .enter selector text
  | .rebind selector text => .rebind selector text
  | .leave => .leave
  | .capture selector => .capture selector
  | .dropCapture => .dropCapture
  | .write selector text => .write selector text

def nextSelected {size : Nat} (action : ViewLifetime.Action size) (selected : Fin size) : Fin size :=
  match action with | .select task => task | _ => selected

def taskStep {size : Nat} (cfg : Config) (action : ViewLifetime.Action size) (state : State size) : Option (State size) :=
  (ViewLifetime.step cfg (liftAction action) (select state.selected.succ state.core)).map fun core =>
    { state with
      core := select (nextSelected action state.selected).succ core
      selected := nextSelected action state.selected }

theorem selecting_preserves_core {size : Nat} (cfg : Config) (core : ViewLifetime.State size)
    (who : Fin size) (valid : ViewLifetime.Valid cfg core) : ViewLifetime.Valid cfg (select who core) :=
  every_successful_step_preserves_shared_ownership cfg (.select who) core (select who core) valid rfl

theorem source_is_not_a_user_task {size : Nat} (who : Fin size) : (source : Fin (size+1)) ≠ who.succ := by
  intro same
  have values := congrArg Fin.val same
  change 0 = who.val + 1 at values
  omega

theorem copying_parent_preserves_validity {size : Nat} (cfg : Config) (state after : State size)
    (slot : Nat) (valid : Valid cfg state) (completed : copy cfg slot state = some after) : Valid cfg after := by
  unfold copy at completed
  split at completed
  · split at completed
    · rename_i target loaded
      split at completed
      · rename_i allowed
        have live : state.core.registry cfg.target = true := by rw [← allowed.1]; exact allowed.2
        split at completed
        · rename_i active
          cases completed
          have kept : (ViewAdmission.acquireActive cfg (select state.selected.succ state.core)).tasks source = state.core.tasks source := by
            simp only [ViewAdmission.acquireActive, setTask, select]
            exact ite_eq_right (source_is_not_a_user_task state.selected)
          exact ⟨ViewAdmission.acquiring_active_value_preserves_ownership cfg _
            (selecting_preserves_core cfg _ _ valid.core) live active,
            valid.counted, kept ▸ valid.stored, kept ▸ valid.frames, kept ▸ valid.captured, rfl⟩
        · simp only [Option.map_eq_some_iff] at completed
          rcases completed with ⟨core, executed, same⟩
          cases same
          have safe := ViewAdmission.admission_preserves_shared_ownership cfg _ core source 0
            (selecting_preserves_core cfg _ _ valid.core) executed
          rcases ViewAdmission.successful_admission_uses_actual_donor cfg _ core source 0 executed with
            ⟨shape, _, _, _, _, _, _, result⟩
          have kept : core.tasks source = state.core.tasks source := by
            rw [result]
            simp only [ViewAdmission.install, setTask, select]
            exact ite_eq_right (source_is_not_a_user_task state.selected)
          have caller : core.selected = state.selected.succ := by rw [result]; rfl
          exact ⟨safe, valid.counted, kept ▸ valid.stored, kept ▸ valid.frames, kept ▸ valid.captured, caller⟩
      · cases completed
    · cases completed
  · cases completed

theorem task_steps_preserve_shared_parent {size : Nat} (cfg : Config) (state after : State size)
    (action : ViewLifetime.Action size) (valid : Valid cfg state)
    (completed : taskStep cfg action state = some after) : Valid cfg after := by
  unfold taskStep at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨core, executed, same⟩
  cases same
  have safe := every_successful_step_preserves_shared_ownership cfg (liftAction action) _ core
    (selecting_preserves_core cfg _ _ valid.core) executed
  have kept := ViewFraming.successful_action_keeps_unselected_context cfg (liftAction action)
    (select state.selected.succ state.core) core source (source_is_not_a_user_task state.selected) executed
  exact ⟨selecting_preserves_core cfg _ _ safe, valid.counted,
    kept ▸ valid.stored, kept ▸ valid.frames, kept ▸ valid.captured, rfl⟩

theorem sharing_cell_alias_adds_no_target_owner {size : Nat} (slot : Nat) (recipient : Fin size)
    (state after : State size) (completed : shareAlias slot recipient state = some after) :
    after.core = state.core ∧ after.aliases = recipient :: state.aliases := by
  unfold shareAlias at completed
  split at completed
  · simp only [Option.map_eq_some_iff] at completed
    rcases completed with ⟨value, _, same⟩
    cases same; exact ⟨rfl, rfl⟩
  · cases completed

theorem sharing_preserves_validity {size : Nat} (cfg : Config) (state after : State size)
    (slot : Nat) (recipient : Fin size) (valid : Valid cfg state)
    (completed : shareAlias slot recipient state = some after) : Valid cfg after := by
  unfold shareAlias at completed
  split at completed
  · rename_i access
    simp only [Option.map_eq_some_iff] at completed
    rcases completed with ⟨value, loaded, same⟩
    cases same
    have nonempty : state.aliases.isEmpty = false := by
      cases aliases : state.aliases with
      | nil => simp only [payload, valid.stored, aliases, List.isEmpty_nil, ↓reduceIte, ArrayLocal.getAt] at loaded; cases loaded
      | cons owner rest => rfl
    refine ⟨valid.core, ?_, ?_, valid.frames, valid.captured, valid.caller⟩
    · simp only [OwnershipCounters.acquiring_updates_exactly_one_count, ↓reduceIte, valid.counted, List.length_cons]
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      simpa only [nonempty, Bool.false_eq_true, ↓reduceIte] using valid.stored
  · cases completed

theorem dropping_singleton_removes_actual_value {size : Nat} (cfg : Config)
    (before after : ViewLifetime.State size)
    (stored : (before.tasks before.selected).values = [.strong cfg.target])
    (completed : ViewLifetime.dropValue cfg before = some after) :
    ViewFraming.identityRoots (after.tasks before.selected) =
      ([], (before.tasks before.selected).frames, (before.tasks before.selected).captured) := by
  unfold ViewLifetime.dropValue at completed
  rw [stored] at completed
  cases shape : (before.tasks before.selected).shape with
  | none => simp only [shape] at completed; cases completed
  | some shape =>
      simp only [shape, ↓reduceIte] at completed
      rw [← shape] at completed
      have fields := ViewFraming.target_release_keeps_nonshape_state cfg
        (setTask before before.selected { before.tasks before.selected with values := [] }) after completed
      simpa only [setTask, ↓reduceIte, ViewFraming.identityRoots] using fields

theorem alias_release_at_preserves_validity {size : Nat} (cfg : Config) (state after : State size)
    (slot : Nat) (valid : Valid cfg state) (completed : dropAliasAt cfg slot state = some after) : Valid cfg after := by
  unfold dropAliasAt at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨⟨owner, rest⟩, removed, completed⟩
  have consumed := removing_alias_loads_and_consumes_one_register slot state.aliases rest owner removed
  have length := consumed.2
  have oldNonempty : state.aliases.isEmpty = false := by
    cases aliases : state.aliases with
    | nil => simp only [aliases, List.length_nil] at length; omega
    | cons head tail => rfl
  split at completed
  · simp only [Option.bind_eq_some_iff] at completed
    rcases completed with ⟨⟨counter, last⟩, released, completed⟩
    have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
      TargetLifetime.encoding state.holders counter () last released
    have counts := delta.2.1 ()
    simp only [↓reduceIte, valid.counted] at counts
    have exactCount : OwnershipCounters.get TargetLifetime.encoding counter () = rest.length := by omega
    have stored : (state.core.tasks source).values = [.strong cfg.target] := by
      simpa only [oldNonempty, Bool.false_eq_true, ↓reduceIte] using valid.stored
    cases last with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at completed
        cases completed
        have notLast : state.aliases.length ≠ 1 := by
          intro one
          have flag := delta.2.2.mpr (valid.counted.trans one)
          cases flag
        have positive : 0 < rest.length := by omega
        have nonempty : rest.isEmpty = false := by
          cases rest with
          | nil => exact False.elim (Nat.not_lt_zero _ positive)
          | cons head tail => rfl
        refine ⟨valid.core, exactCount, ?_, valid.frames, valid.captured, valid.caller⟩
        simpa only [nonempty, Bool.false_eq_true, ↓reduceIte] using stored
    | true =>
        simp only [↓reduceIte, Option.bind_eq_some_iff] at completed
        rcases completed with ⟨core, dropped, same⟩
        cases same
        have lastCount := delta.2.2.mp rfl
        have zero : rest.length = 0 := by rw [valid.counted] at lastCount; omega
        have empty : rest = [] := by
          cases rest with
          | nil => rfl
          | cons head tail => simp only [List.length_cons] at zero; omega
        have safe := dropping_value_preserves_validity cfg _ core
          (selecting_preserves_core cfg _ source valid.core) dropped
        have metadata := dropping_singleton_removes_actual_value cfg (select source state.core) core stored dropped
        have noValue := congrArg (fun triple => triple.1) metadata
        change (core.tasks source).values = [] at noValue
        have frames := congrArg (fun triple => triple.2.1) metadata
        have captured := congrArg (fun triple => triple.2.2) metadata
        refine ⟨selecting_preserves_core cfg _ state.selected.succ safe, exactCount, ?_, ?_, ?_, rfl⟩
        · change (core.tasks source).values = if rest.isEmpty then [] else [.strong cfg.target]
          rw [empty]; exact noValue
        · exact frames.trans valid.frames
        · exact captured.trans valid.captured
  · cases completed

theorem alias_release_preserves_validity {size : Nat} (cfg : Config) (state after : State size)
    (valid : Valid cfg state) (completed : dropAlias cfg state = some after) : Valid cfg after :=
  alias_release_at_preserves_validity cfg state after 0 valid completed

theorem object_owners_split_cell_from_tasks {size : Nat} (state : State size) :
    objectOwners state.core = (state.core.tasks source).owners +
      total (fun task : Fin size => (state.core.tasks task.succ).owners) := by
  simp only [objectOwners, total, List.finRange_succ, List.map_cons, List.map_map,
    List.sum_cons, Function.comp_def, source]

theorem parent_cell_contributes_once {size : Nat} (cfg : Config) (state : State size)
    (valid : Valid cfg state) :
    OwnershipCounters.get TargetLifetime.encoding state.core.targetCounter () =
      (if state.aliases.isEmpty then 0 else 1) +
        total (fun task : Fin size => (state.core.tasks task.succ).owners) := by
  rw [valid.core.objects, object_owners_split_cell_from_tasks]
  simp only [ViewLifetime.Task.owners, valid.frames, valid.stored, List.length_nil, Nat.add_zero]
  split <;> rfl

inductive Action (size : Nat) where
  | task (action : ViewLifetime.Action size)
  | share (slot : Nat) (recipient : Fin size)
  | copy (slot : Nat)
  | drop
  | dropAt (slot : Nat)

def step {size : Nat} (cfg : Config) (action : Action size) (state : State size) : Option (State size) :=
  match action with
  | .task action => taskStep cfg action state
  | .share slot recipient => shareAlias slot recipient state
  | .copy slot => copy cfg slot state
  | .drop => dropAlias cfg state
  | .dropAt slot => dropAliasAt cfg slot state

def run {size : Nat} (cfg : Config) : List (Action size) → State size → Option (State size)
  | [], state => some state
  | action :: rest, state => (step cfg action state).bind (run cfg rest)

theorem finite_schedules_preserve_cell_and_view_ownership {size : Nat} (cfg : Config)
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
            | task action => exact task_steps_preserve_shared_parent cfg state next action valid executed
            | share slot recipient => exact sharing_preserves_validity cfg state next slot recipient valid executed
            | copy slot => exact copying_parent_preserves_validity cfg state next slot valid executed
            | drop => exact alias_release_preserves_validity cfg state next valid executed
            | dropAt slot => exact alias_release_at_preserves_validity cfg state next slot valid executed
          simp only [run, executed, Option.bind_some] at completed
          exact ih next safe completed


end PerlLocal.SharedParentView
