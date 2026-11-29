import PerlLocal.SharedParentView

/-! Writable parent cells with a tracked strong ARRAY or an occupied plain
value. Strong storage remains the actual source-context value slot. -/
namespace PerlLocal.WritableParentView
open ViewLifetime
open SharedParentView (source)

inductive Plain where
  | undef
  | text (value : String)

def Plain.value : Plain → WeakSlots.Value
  | .undef => .undef
  | .text content => .text content

structure State (size : Nat) where
  shared : SharedParentView.State size
  plain : Option Plain := none

structure PlainValid {size : Nat} (cfg : Config) (state : SharedParentView.State size) : Prop where
  core : ViewLifetime.Valid cfg state.core
  counted : OwnershipCounters.get TargetLifetime.encoding state.holders () = state.aliases.length
  nonempty : state.aliases.isEmpty = false
  stored : (state.core.tasks source).values = []
  frames : (state.core.tasks source).frames = []
  captured : (state.core.tasks source).captured = []
  caller : state.core.selected = state.selected.succ

def Valid {size : Nat} (cfg : Config) (state : State size) : Prop :=
  match state.plain with
  | none => SharedParentView.Valid cfg state.shared
  | some _ => PlainValid cfg state.shared

/-- Occupied undef is some undef; a detached scalar cell is none. -/
def load {size : Nat} (slot : Nat) (state : State size) : Option WeakSlots.Value :=
  if SharedParentView.authorized state.shared slot then
    match state.plain with
    | some plain => some plain.value
    | none => SharedParentView.payload state.shared
  else none

def read {size : Nat} (cfg : Config) (slot index : Nat) (state : State size) : Option String :=
  match state.plain with
  | none => SharedParentView.read cfg slot index state.shared
  | some _ => none

def taskStep {size : Nat} (cfg : Config) (action : ViewLifetime.Action size) (state : State size) : Option (State size) :=
  (SharedParentView.taskStep cfg action state.shared).map fun shared => { state with shared }

/-- Publish the actual plain payload before releasing the old strong value.
The bounded destructor only observes its own ARRAY element, not this parent. -/
def writePlain {size : Nat} (cfg : Config) (slot : Nat) (plain : Plain) (state : State size) : Option (State size) :=
  (load slot state).bind fun _ =>
    let staged := { state with plain := some plain }
    match state.plain with
    | some _ => some staged
    | none => (ViewLifetime.dropValue cfg (select source state.shared.core)).map fun core =>
        { staged with shared := { state.shared with core := select state.shared.selected.succ core } }

/-- Resolve a real independent strong RHS register. Same-target replacement is
an identity update for this ordinary scalar. Reinstallation requires a fresh
unlocalized donor shape and adds one source owner without consuming the RHS. -/
def writeCopied {size : Nat} (cfg : Config) (destination slot : Nat) (state : State size) : Option (State size) := do
  let _ ← load destination state
  let value ← ArrayLocal.getAt (state.shared.core.tasks state.shared.selected.succ).values slot
  if value = .strong cfg.target ∧ state.shared.core.registry cfg.target = true then
    match state.plain with
    | none => some state
    | some _ =>
        let core ← ViewAdmission.fromStrong cfg state.shared.selected.succ slot (select source state.shared.core)
        some { state with plain := none, shared := { state.shared with core := select state.shared.selected.succ core } }
  else none

/-- Destination authority and the actual RHS load precede the identity update.
No magic, tied STORE or arbitrary assignment hooks are claimed. -/
def writeSelf {size : Nat} (slot : Nat) (state : State size) : Option (State size) :=
  (load slot state).map fun _ => state

def copy {size : Nat} (cfg : Config) (slot : Nat) (state : State size) : Option (State size) :=
  match state.plain with
  | none => (SharedParentView.copy cfg slot state.shared).map fun shared => { state with shared }
  | some _ => none

/-- Plain cells detach without decrementing the tracked ARRAY counter. -/
def dropAliasAt {size : Nat} (cfg : Config) (slot : Nat) (state : State size) : Option (State size) :=
  match state.plain with
  | none => (SharedParentView.dropAliasAt cfg slot state.shared).map fun shared => { state with shared }
  | some _ => do
      let (owner, rest) ← SharedParentView.removeAlias slot state.shared.aliases
      if owner = state.shared.selected then
        let (counter, _) ← OwnershipCounters.release TargetLifetime.encoding state.shared.holders ()
        some { state with
          plain := if rest.isEmpty then none else state.plain
          shared := { state.shared with aliases := rest, holders := counter } }
      else none

theorem task_steps_preserve_validity {size : Nat} (cfg : Config) (state after : State size)
    (action : ViewLifetime.Action size) (valid : Valid cfg state)
    (completed : taskStep cfg action state = some after) : Valid cfg after := by
  unfold taskStep at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨shared, executed, same⟩
  cases same
  cases plain : state.plain with
  | none =>
      change SharedParentView.Valid cfg shared
      exact SharedParentView.task_steps_preserve_shared_parent cfg state.shared shared action
        (by simpa only [Valid, plain] using valid) executed
  | some value =>
      have before : PlainValid cfg state.shared := by simpa only [Valid, plain] using valid
      change PlainValid cfg shared
      unfold SharedParentView.taskStep at executed
      simp only [Option.map_eq_some_iff] at executed
      rcases executed with ⟨core, stepped, same⟩
      cases same
      have safe := every_successful_step_preserves_shared_ownership cfg (SharedParentView.liftAction action) _ core
        (SharedParentView.selecting_preserves_core cfg _ _ before.core) stepped
      have kept := ViewFraming.successful_action_keeps_unselected_context cfg (SharedParentView.liftAction action)
        (select state.shared.selected.succ state.shared.core) core source
        (SharedParentView.source_is_not_a_user_task state.shared.selected) stepped
      exact ⟨SharedParentView.selecting_preserves_core cfg _ _ safe, before.counted, before.nonempty,
        kept ▸ before.stored, kept ▸ before.frames, kept ▸ before.captured, rfl⟩

theorem plain_write_preserves_ownership {size : Nat} (cfg : Config) (state after : State size)
    (slot : Nat) (plain : Plain) (valid : Valid cfg state)
    (completed : writePlain cfg slot plain state = some after) : Valid cfg after := by
  unfold writePlain at completed
  simp only [Option.bind_eq_some_iff] at completed
  rcases completed with ⟨old, loaded, completed⟩
  cases previous : state.plain with
  | some value =>
      simp only [previous, Option.some.injEq] at completed
      cases completed
      simpa only [Valid, previous] using valid
  | none =>
      have before : SharedParentView.Valid cfg state.shared := by simpa only [Valid, previous] using valid
      have nonempty : state.shared.aliases.isEmpty = false := by
        cases aliases : state.shared.aliases with
        | nil => simp only [load, SharedParentView.authorized, aliases, ArrayLocal.getAt, Bool.false_eq_true, ↓reduceIte] at loaded; cases loaded
        | cons head tail => rfl
      have stored : (state.shared.core.tasks source).values = [.strong cfg.target] := by
        simpa only [nonempty, Bool.false_eq_true, ↓reduceIte] using before.stored
      simp only [previous, Option.map_eq_some_iff] at completed
      rcases completed with ⟨core, dropped, same⟩
      cases same
      have safe := dropping_value_preserves_validity cfg _ core
        (SharedParentView.selecting_preserves_core cfg _ source before.core) dropped
      have fields := SharedParentView.dropping_singleton_removes_actual_value cfg
        (select source state.shared.core) core stored dropped
      have noValue := congrArg (fun triple => triple.1) fields
      have frames := congrArg (fun triple => triple.2.1) fields
      have captured := congrArg (fun triple => triple.2.2) fields
      exact ⟨SharedParentView.selecting_preserves_core cfg _ _ safe, before.counted, nonempty,
        noValue, frames.trans before.frames, captured.trans before.captured, rfl⟩

theorem writing_copied_value_preserves_ownership {size : Nat} (cfg : Config) (state after : State size)
    (destination slot : Nat) (valid : Valid cfg state)
    (completed : writeCopied cfg destination slot state = some after) : Valid cfg after := by
  unfold writeCopied at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨old, loaded, value, incoming, completed⟩
  split at completed
  · cases previous : state.plain with
    | none => simp only [previous, Option.some.injEq] at completed; cases completed; exact valid
    | some plain =>
        have before : PlainValid cfg state.shared := by simpa only [Valid, previous] using valid
        simp only [previous, Option.bind_eq_some_iff] at completed
        rcases completed with ⟨core, admitted, same⟩
        cases same
        have safe := ViewAdmission.admission_preserves_shared_ownership cfg _ core state.shared.selected.succ slot
          (SharedParentView.selecting_preserves_core cfg _ source before.core) admitted
        rcases ViewAdmission.successful_admission_uses_actual_donor cfg _ core state.shared.selected.succ slot admitted with
          ⟨shape, _, _, _, _, _, _, result⟩
        refine ⟨SharedParentView.selecting_preserves_core cfg _ _ safe, before.counted, ?_, ?_, ?_, rfl⟩
        · rw [result]
          simp only [ViewAdmission.install, setTask, select, ↓reduceIte, ViewAdmission.admittedTask,
            before.nonempty, Bool.false_eq_true]
        · rw [result]
          simpa only [ViewAdmission.install, setTask, select, ↓reduceIte, ViewAdmission.admittedTask] using before.frames
        · rw [result]
          simpa only [ViewAdmission.install, setTask, select, ↓reduceIte, ViewAdmission.admittedTask] using before.captured
  · cases completed

theorem self_assignment_is_identity {size : Nat} (slot : Nat) (state after : State size)
    (completed : writeSelf slot state = some after) : after = state := by
  unfold writeSelf at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨_, _, same⟩
  exact same.symm

/-- In this singleton-cell model, two resolved aliases denote the same scalar.
Both actual holder-register loads must nevertheless be authorized. -/
def writeAlias {size : Nat} (destination source : Nat) (state : State size) : Option (State size) :=
  (load source state).bind fun _ => writeSelf destination state

theorem alias_assignment_checks_both_registers_and_is_identity {size : Nat}
    (destination source : Nat) (state after : State size)
    (completed : writeAlias destination source state = some after) :
    (∃ value, load source state = some value) ∧
    (∃ value, load destination state = some value) ∧ after = state := by
  unfold writeAlias at completed
  simp only [Option.bind_eq_some_iff] at completed
  rcases completed with ⟨sourceValue, loaded, completed⟩
  have identity := self_assignment_is_identity destination state after completed
  unfold writeSelf at completed
  simp only [Option.map_eq_some_iff] at completed
  rcases completed with ⟨destinationValue, destinationLoaded, _⟩
  exact ⟨⟨sourceValue, loaded⟩, ⟨destinationValue, destinationLoaded⟩, identity⟩


theorem copying_parent_preserves_ownership {size : Nat} (cfg : Config) (state after : State size)
    (slot : Nat) (valid : Valid cfg state) (completed : copy cfg slot state = some after) : Valid cfg after := by
  unfold copy at completed
  cases previous : state.plain with
  | some value => simp only [previous] at completed; cases completed
  | none =>
      have before : SharedParentView.Valid cfg state.shared := by simpa only [Valid, previous] using valid
      simp only [previous, Option.map_eq_some_iff] at completed
      rcases completed with ⟨shared, copied, same⟩
      cases same
      change SharedParentView.Valid cfg shared
      exact SharedParentView.copying_parent_preserves_validity cfg _ shared slot before copied

theorem releasing_alias_preserves_ownership {size : Nat} (cfg : Config) (state after : State size)
    (slot : Nat) (valid : Valid cfg state) (completed : dropAliasAt cfg slot state = some after) : Valid cfg after := by
  unfold dropAliasAt at completed
  cases previous : state.plain with
  | none =>
      have before : SharedParentView.Valid cfg state.shared := by simpa only [Valid, previous] using valid
      simp only [previous, Option.map_eq_some_iff] at completed
      rcases completed with ⟨shared, released, same⟩
      cases same
      change SharedParentView.Valid cfg shared
      exact SharedParentView.alias_release_at_preserves_validity cfg _ shared slot before released
  | some plain =>
      have before : PlainValid cfg state.shared := by simpa only [Valid, previous] using valid
      simp only [previous, Bind.bind, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨⟨owner, rest⟩, removed, completed⟩
      split at completed
      · simp only [Option.bind_eq_some_iff] at completed
        rcases completed with ⟨⟨counter, last⟩, released, same⟩
        cases same
        have removedOne := SharedParentView.removing_alias_loads_and_consumes_one_register slot state.shared.aliases rest owner removed
        have delta := OwnershipCounters.successful_release_decrements_exactly_one_count
          TargetLifetime.encoding state.shared.holders counter () last released
        have counts := delta.2.1 ()
        simp only [↓reduceIte, before.counted] at counts
        have exactCount : OwnershipCounters.get TargetLifetime.encoding counter () = rest.length := by omega
        cases remaining : rest.isEmpty with
        | false =>
            change PlainValid cfg { state.shared with aliases := rest, holders := counter }
            exact ⟨before.core, exactCount, remaining, before.stored, before.frames, before.captured, before.caller⟩
        | true =>
            change SharedParentView.Valid cfg { state.shared with aliases := rest, holders := counter }
            refine ⟨before.core, exactCount, ?_, before.frames, before.captured, before.caller⟩
            simpa only [remaining, ↓reduceIte] using before.stored
      · cases completed

theorem target_count_separates_plain_cell_from_actual_owners {size : Nat} (cfg : Config)
    (state : State size) (valid : Valid cfg state) :
    OwnershipCounters.get TargetLifetime.encoding state.shared.core.targetCounter () =
      (if state.plain.isSome then 0 else if state.shared.aliases.isEmpty then 0 else 1) +
      total (fun task : Fin size => (state.shared.core.tasks task.succ).owners) := by
  cases previous : state.plain with
  | none =>
      have before : SharedParentView.Valid cfg state.shared := by simpa only [Valid, previous] using valid
      simpa only [previous, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
        SharedParentView.parent_cell_contributes_once cfg state.shared before
  | some plain =>
      have before : PlainValid cfg state.shared := by simpa only [Valid, previous] using valid
      rw [before.core.objects, SharedParentView.object_owners_split_cell_from_tasks]
      simp only [previous, Option.isSome_some, ↓reduceIte, ViewLifetime.Task.owners,
        before.stored, before.frames, List.length_nil, Nat.add_zero]

theorem successful_reinstall_adds_exactly_one_owner {size : Nat} (cfg : Config)
    (state after : State size) (destination slot : Nat) (plain : Plain)
    (previous : state.plain = some plain) (valid : Valid cfg state)
    (completed : writeCopied cfg destination slot state = some after) :
    objectOwners after.shared.core = objectOwners state.shared.core + 1 ∧
    after.shared.aliases = state.shared.aliases ∧ after.shared.core.selected = state.shared.selected.succ := by
  have before : PlainValid cfg state.shared := by simpa only [Valid, previous] using valid
  unfold writeCopied at completed
  simp only [Bind.bind, Option.bind_eq_some_iff] at completed
  rcases completed with ⟨old, _, value, _, completed⟩
  split at completed
  · simp only [previous, Option.bind_eq_some_iff] at completed
    rcases completed with ⟨core, admitted, same⟩
    cases same
    rcases ViewAdmission.successful_admission_uses_actual_donor cfg _ core state.shared.selected.succ slot admitted with
      ⟨shape, absent, _, _, _, _, _, result⟩
    rw [result]
    have counts := ViewAdmission.installation_has_exact_inventory_delta cfg
      (select source state.shared.core) shape absent before.frames before.stored
    exact ⟨counts.1, rfl, rfl⟩
  · cases completed


inductive Action (size : Nat) where
  | task (action : ViewLifetime.Action size)
  | plain (slot : Nat) (value : Plain)
  | copied (destination source : Nat)
  | self (slot : Nat)
  | alias (destination source : Nat)
  | copy (slot : Nat)
  | dropAlias (slot : Nat)

def step {size : Nat} (cfg : Config) (action : Action size) (state : State size) : Option (State size) :=
  match action with
  | .task action => taskStep cfg action state
  | .plain slot value => writePlain cfg slot value state
  | .copied destination source => writeCopied cfg destination source state
  | .self slot => writeSelf slot state
  | .alias destination source => writeAlias destination source state
  | .copy slot => copy cfg slot state
  | .dropAlias slot => dropAliasAt cfg slot state

def run {size : Nat} (cfg : Config) : List (Action size) → State size → Option (State size)
  | [], state => some state
  | action :: rest, state => (step cfg action state).bind (run cfg rest)

theorem finite_writable_schedules_preserve_cell_and_view_ownership {size : Nat} (cfg : Config)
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
            | task action => exact task_steps_preserve_validity cfg state next action valid executed
            | plain slot value => exact plain_write_preserves_ownership cfg state next slot value valid executed
            | copied destination slot => exact writing_copied_value_preserves_ownership cfg state next destination slot valid executed
            | self slot => rw [self_assignment_is_identity slot state next executed]; exact valid
            | alias destination source => rw [(alias_assignment_checks_both_registers_and_is_identity destination source state next executed).2.2]; exact valid
            | copy slot => exact copying_parent_preserves_ownership cfg state next slot valid executed
            | dropAlias slot => exact releasing_alias_preserves_ownership cfg state next slot valid executed
          simp only [run, executed, Option.bind_some] at completed
          exact ih next safe completed


end PerlLocal.WritableParentView
