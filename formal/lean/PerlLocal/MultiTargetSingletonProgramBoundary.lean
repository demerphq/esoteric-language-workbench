import PerlLocal.MultiTargetSingletonProgram

/-! The actual parameterized entry supplies the reference callback boundary.
Outer context holders are already in the projection; no extra roots are added. -/
namespace PerlLocal.MultiTargetSingletonProgramBoundary
open MultiTargetFinalization MultiTargetSingleton MultiTargetSingletonProgram

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def nativeStarted (input : Input) : MixedLifetimeCallbackCursor.Cursor 2 := {
  runtime := runtime config 0 (started input)
  code := [.observe,.clear,.finish]
  ticket := 0
  task := 0 }

theorem actual_started_cursor_is_the_projection (input : Input) :
    cursor config 0 (started input) = some (nativeStarted input) := by
  cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
  all_goals rfl

theorem actual_initial_entry_has_exact_projected_ownership (input : Input) :
    MixedLifetimeFinalizationLaws.FramedOwnership (MultiTargetSingleton.config config) [] (nativeStarted input).runtime := by
  have certificate : (nativeStarted input).runtime.memory.holders =
      OwnershipCounters.fromKeys config.keys (MixedLifetimeFinalization.roots (nativeStarted input).runtime) := by
    cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals rfl
  have counted : ∀ cell, OwnershipCounters.get config.keys (nativeStarted input).runtime.memory.holders cell =
      OwnershipCounters.occurrences cell (MixedLifetimeFinalization.roots (nativeStarted input).runtime) := by
    intro cell
    rw [certificate,OwnershipCounters.initialized_table_is_exact]
  refine ⟨counted,?_,?_,?_,?_⟩
  · intro cell
    change (CellOwners.lookup (nativeStarted input).runtime.memory.cells cell).isSome =
      decide (0 < OwnershipCounters.get config.keys (nativeStarted input).runtime.memory.holders cell)
    rw [counted]
    cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals rcases cell with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | cell))))))) <;> rfl
  · cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals rfl
  · cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals rfl
  · cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals rfl

/-- Full callback admission is proved for the cursor produced by the public
initial execution. It is not supplied as an intermediate endpoint premise. -/
theorem public_initial_execution_supplies_the_full_callback_boundary (input : Input) :
    MixedLifetimeCallbackCursor.FramedWellFormed (MultiTargetSingleton.config config) [] (nativeStarted input) := by
  refine ⟨actual_initial_entry_has_exact_projected_ownership input,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals exact ⟨rfl,rfl,rfl,rfl⟩
  · refine ⟨?_,?_,?_⟩
    · intro who; rfl
    · intro who frame member
      change frame ∈ ([] : List MixedLifetime.Frame) at member
      cases member
    · cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
      all_goals intro who; rfl
  · cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals
      refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
      intro pending impossible
      cases impossible
  · intro identity member
    cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected at member ⊢
    all_goals
      change identity ∈ [0] at member
      change identity < 1
      rcases List.mem_cons.mp member with same | impossible
      · subst identity; decide
      · cases impossible
  · cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals exact ⟨by decide,List.mem_cons_self,rfl⟩
  · change 0 ≤ 3; decide
  · cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals exact ⟨{ identity := 0,task := 0,argument := 7,continuation := none },rfl,rfl,rfl⟩
  · cases input <;> unfold nativeStarted started entered localized ownerSelected peerPopped peerSelected
    all_goals rfl

end PerlLocal.MultiTargetSingletonProgramBoundary
