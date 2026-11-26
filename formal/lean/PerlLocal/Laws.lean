import PerlLocal.Model

namespace PerlLocal

theorem write_here (store : Store) (location : Loc) (value : Value) :
    write store location value location = value := by
  simp [write]

theorem write_elsewhere (store : Store) (location other : Loc) (value : Value)
    (different : other ≠ location) :
    write store location value other = store other := by
  simp [write, different]

theorem suspend_keeps_binding (base : Base) (task : Task) (name : Name) :
    lookup base (suspend task) name = lookup base task name := rfl

theorem resume_keeps_binding (base : Base) (task : Task) (name : Name) :
    lookup base (resume task) name = lookup base task name := by
  cases phase : task.phase <;> simp [resume, phase, lookup]

theorem suspension_round_trip (task : Task) :
    resume (suspend task) = { task with phase := .running } := rfl

theorem suspension_preserves_read (base : Base) (memory : Memory) (task : Task)
    (name : Name) :
    observe base memory (resume (suspend task)) name = observe base memory task name := rfl

theorem dynamic_call_inherits_binding (base : Base) (task : Task) (name : Name)
    (body continuation : List Command) :
    lookup base (enterCall task body continuation) name = lookup base task name := rfl

theorem returning_call_restores_caller_binding (base : Base) (task : Task) (name : Name)
    (body continuation : List Command) :
    lookup base (leaveScope (enterCall task body continuation)) name = lookup base task name := rfl

theorem local_selects_next_cell (base : Base) (memory : Memory) (task : Task)
    (name : Name) (value : Value) (body rest : List Command) :
    lookup base (enterLocal memory task name value body rest).2 name = memory.next := by
  simp [lookup, enterLocal, resolve]

theorem local_preserves_other_binding (base : Base) (memory : Memory) (task : Task)
    (name other : Name) (value : Value) (body rest : List Command)
    (different : name ≠ other) :
    lookup base (enterLocal memory task name value body rest).2 other =
      lookup base task other := by
  simp [lookup, enterLocal, resolve, different]

theorem local_preserves_preexisting_reference (memory : Memory) (task : Task)
    (name : Name) (value : Value) (body rest : List Command) (location : Loc)
    (allocated : location < memory.next) :
    (enterLocal memory task name value body rest).1.store location = memory.store location := by
  exact write_elsewhere memory.store memory.next location value (Nat.ne_of_lt allocated)

theorem normal_exit_restores_binding (base : Base) (memory : Memory) (task : Task)
    (name query : Name) (value : Value) (body rest : List Command) :
    lookup base (leaveScope (enterLocal memory task name value body rest).2) query =
      lookup base task query := rfl

/-- Restore an environment against arbitrary post-body memory, not an old heap. -/
theorem restored_scope_keeps_current_store (base : Base) (memory post : Memory)
    (task : Task) (name query : Name) (value : Value) (body rest : List Command) :
    observe base post (leaveScope (enterLocal memory task name value body rest).2) query =
      post.store (lookup base task query) := rfl

theorem exceptional_exit_restores_binding (base : Base) (memory : Memory)
    (task : Task) (name query : Name) (value : Value) (body rest : List Command)
    (reason : Exit) :
    lookup base (unwindOne reason
      (beginUnwind reason (enterLocal memory task name value body rest).2)) query =
      lookup base task query := rfl

theorem unwind_nested (env : Env) (first second : List Frame) :
    restoredEnv env (first ++ second) = restoredEnv (restoredEnv env first) second := by
  induction first generalizing env with
  | nil => rfl
  | cons frame tail ih => simpa [restoredEnv] using ih frame.savedEnv

theorem unwind_does_not_change_captured_references (reason : Exit) (task : Task) :
    (unwindAll reason task).refs = task.refs := rfl

theorem scheduling_preserves_other_task (system : System) (id other : TaskId)
    (different : other ≠ id) :
    (schedule id system).tasks other = system.tasks other := by
  cases transition : step system.base system.memory (system.tasks id) <;>
    simp [schedule, transition, replaceTask, different]

theorem scheduling_preserves_base (system : System) (id : TaskId) :
    (schedule id system).base = system.base := by
  cases transition : step system.base system.memory (system.tasks id) <;>
    simp [schedule, transition]

/-- Structural isolation holds even when tasks intentionally share data cells. -/
theorem scheduling_preserves_other_binding (system : System) (id other : TaskId)
    (name : Name) (different : other ≠ id) :
    lookup (schedule id system).base ((schedule id system).tasks other) name =
      lookup system.base (system.tasks other) name := by
  rw [scheduling_preserves_base, scheduling_preserves_other_task system id other different]

theorem waking_preserves_other_task (system : System) (id other : TaskId)
    (different : other ≠ id) :
    (wake id system).tasks other = system.tasks other := by
  simp [wake, replaceTask, different]

theorem cancellation_preserves_other_task (system : System) (id other : TaskId)
    (different : other ≠ id) :
    (deliverCancel id system).tasks other = system.tasks other := by
  cases phase : (system.tasks id).phase <;>
    simp [deliverCancel, phase, replaceTask, different]

theorem cancellation_delivery_keeps_store (system : System) (id : TaskId) :
    (deliverCancel id system).memory.store = system.memory.store := by
  cases phase : (system.tasks id).phase <;> simp [deliverCancel, phase]

/-- Any finite schedule that excludes a task leaves its complete continuation. -/
theorem other_interleavings_preserve_task (scheduleIds : List TaskId) (system : System)
    (other : TaskId) (excluded : ∀ id ∈ scheduleIds, other ≠ id) :
    (interleave scheduleIds system).tasks other = system.tasks other := by
  induction scheduleIds generalizing system with
  | nil => rfl
  | cons id tail ih =>
      simp only [interleave]
      rw [ih (schedule id system) (by
        intro candidate member
        exact excluded candidate (List.mem_cons_of_mem id member))]
      exact scheduling_preserves_other_task system id other (excluded id (by simp))

/-- A completed step writes only the locations it explicitly reports. -/
theorem step_outside_writes (base : Base) (memory : Memory) (task : Task)
    (transition : Transition) (location : Loc)
    (performed : step base memory task = some transition)
    (untouched : location ∉ transition.writes) :
    transition.memory.store location = memory.store location := by
  cases phase : task.phase with
  | waiting => simp [step, phase] at performed
  | done reason => simp [step, phase] at performed
  | unwinding reason =>
      simp [step, phase] at performed
      subst transition
      rfl
  | running =>
      cases code : task.code with
      | nil =>
          simp [step, phase, code] at performed
          subst transition
          rfl
      | cons instruction rest =>
          cases instruction <;>
            simp only [step, phase, code] at performed
          all_goals
            try (split at performed)
          all_goals
            simp only [Option.some.injEq] at performed
            subst transition
            simp_all [enterLocal, write]

/-- Value isolation needs a disjoint-write condition, unlike binding isolation. -/
theorem other_read_unchanged_when_writes_miss (system : System) (id other : TaskId)
    (name : Name) (transition : Transition) (different : other ≠ id)
    (performed : step system.base system.memory (system.tasks id) = some transition)
    (untouched : lookup system.base (system.tasks other) name ∉ transition.writes) :
    observe (schedule id system).base (schedule id system).memory
      ((schedule id system).tasks other) name =
      observe system.base system.memory (system.tasks other) name := by
  have kept := step_outside_writes system.base system.memory (system.tasks id)
    transition (lookup system.base (system.tasks other) name) performed untouched
  simpa [observe, schedule, performed, replaceTask, different] using kept

/-- One always-installed slot cannot represent two different active locals. -/
theorem single_active_slot_obstruction (first second : Loc) (distinct : first ≠ second) :
    ¬ ∃ current : Loc, current = first ∧ current = second := by
  intro witness
  obtain ⟨current, atFirst, atSecond⟩ := witness
  exact distinct (atFirst.symm.trans atSecond)

end PerlLocal
