import PerlLocal.Laws

namespace PerlLocal

def BoundedEnv (next : Loc) (env : Env) : Prop :=
  ∀ entry ∈ env, entry.2 < next

/-- Binding/root allocation invariant; not a complete Perl heap type system. -/
structure WellFormedBindings (base : Base) (memory : Memory) (task : Task) : Prop where
  baseSlots : ∀ name, base name < memory.next
  active : BoundedEnv memory.next task.env
  saved : ∀ frame ∈ task.frames, BoundedEnv memory.next frame.savedEnv
  captured : ∀ register location, task.refs register = some location → location < memory.next

theorem resolve_is_allocated (base : Base) (env : Env) (next : Loc) (name : Name)
    (baseBound : ∀ query, base query < next) (envBound : BoundedEnv next env) :
    resolve base env name < next := by
  induction env with
  | nil => exact baseBound name
  | cons entry tail ih =>
      simp only [resolve]
      split
      · exact envBound entry (by simp)
      · exact ih (by
          intro pair member
          exact envBound pair (List.mem_cons_of_mem entry member))

theorem next_is_fresh_for_bindings (base : Base) (memory : Memory) (task : Task)
    (wellFormed : WellFormedBindings base memory task) (name : Name) :
    lookup base task name ≠ memory.next := by
  exact Nat.ne_of_lt (resolve_is_allocated base task.env memory.next name
    wellFormed.baseSlots wellFormed.active)

theorem localization_keeps_all_old_resolved_values (base : Base) (memory : Memory)
    (task : Task) (wellFormed : WellFormedBindings base memory task)
    (name query : Name) (value : Value) (body rest : List Command) :
    (enterLocal memory task name value body rest).1.store (lookup base task query) =
      memory.store (lookup base task query) := by
  apply local_preserves_preexisting_reference
  exact resolve_is_allocated base task.env memory.next query
    wellFormed.baseSlots wellFormed.active

theorem enter_local_preserves_binding_allocation (base : Base) (memory : Memory)
    (task : Task) (wellFormed : WellFormedBindings base memory task)
    (name : Name) (value : Value) (body rest : List Command) :
    WellFormedBindings base (enterLocal memory task name value body rest).1
      (enterLocal memory task name value body rest).2 := by
  constructor
  · intro query
    exact Nat.lt_succ_of_lt (wellFormed.baseSlots query)
  · intro entry member
    simp only [enterLocal, List.mem_cons] at member
    rcases member with equal | member
    · subst entry
      exact Nat.lt_succ_self memory.next
    · exact Nat.lt_succ_of_lt (wellFormed.active entry member)
  · intro frame member entry entryMember
    simp only [enterLocal, List.mem_cons] at member
    rcases member with equal | member
    · subst frame
      exact Nat.lt_succ_of_lt (wellFormed.active entry entryMember)
    · exact Nat.lt_succ_of_lt (wellFormed.saved frame member entry entryMember)
  · intro register location captured
    exact Nat.lt_succ_of_lt (wellFormed.captured register location captured)

end PerlLocal
