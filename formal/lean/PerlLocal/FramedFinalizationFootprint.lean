import PerlLocal.FramedFinalizationHandoff

/-! Arena length and child-capability footprints are separate from ownership.
They preserve bounds for nonowning scalar observers even after scalar expiry. -/
namespace PerlLocal.FramedFinalizationFootprint
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackContext MixedLifetimeCallbackCursor
open FramedFinalizationHandoff

theorem active_argument_clear_preserves_context_and_arena_length (cfg : Config)
    (fuel : Nat) (before after : Runtime size) (active : before.active.isSome = true)
    (completed : clearArguments cfg fuel before = some after) :
    Context before after ∧ after.memory.cells.length = before.memory.cells.length := by
  induction fuel generalizing before with
  | zero =>
      simp only [clearArguments] at completed
      split at completed
      · cases completed; exact ⟨context_reflexive after,rfl⟩
      · cases completed
  | succ fuel ih =>
      cases arguments : before.arguments with
      | nil =>
          simp only [clearArguments,arguments] at completed
          cases completed; exact ⟨context_reflexive after,rfl⟩
      | cons cell rest =>
          simp only [clearArguments,arguments,Bind.bind,Option.bind_eq_some_iff] at completed
          obtain ⟨next,released,completed⟩ := completed
          let staged : Runtime size := { before with arguments := rest }
          have stagedContext : Context before staged := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
          have prefixFacts := active_cell_release_preserves_the_callback_context cfg staged next cell active released
          have prefixContext := context_transitive before staged next stagedContext prefixFacts.1
          have nextActive : next.active.isSome = true := by rw [prefixContext.active]; exact active
          have suffix := ih next nextActive completed
          exact ⟨context_transitive before next after prefixContext suffix.1,
            suffix.2.trans prefixFacts.2.2.1⟩

theorem active_argument_leave_preserves_context_and_arena_length (cfg : Config)
    (before after : Runtime size) (active : before.active.isSome = true)
    (completed : leaveArgument cfg before = some after) :
    Context before after ∧ after.memory.cells.length = before.memory.cells.length := by
  cases frames : before.argumentFrames with
  | nil => cases arguments : before.arguments <;> simp only [leaveArgument,frames,arguments] at completed <;> cases completed
  | cons previous saved =>
      cases arguments : before.arguments with
      | nil =>
          simp only [leaveArgument,frames,arguments] at completed
          cases completed
          exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩
      | cons outgoing rest =>
          simp only [leaveArgument,frames,arguments] at completed
          let staged : Runtime size := { before with arguments := previous :: rest,argumentFrames := saved }
          have stagedContext : Context before staged := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
          have prefixFacts := active_cell_release_preserves_the_callback_context cfg staged after outgoing active completed
          exact ⟨context_transitive before staged after stagedContext prefixFacts.1,prefixFacts.2.2.1⟩

theorem active_argument_unwind_preserves_context_and_arena_length (cfg : Config)
    (fuel : Nat) (before after : Runtime size) (active : before.active.isSome = true)
    (completed : unwindArgumentLocals cfg fuel before = some after) :
    Context before after ∧ after.memory.cells.length = before.memory.cells.length := by
  induction fuel generalizing before with
  | zero =>
      simp only [unwindArgumentLocals] at completed
      split at completed
      · cases completed; exact ⟨context_reflexive after,rfl⟩
      · cases completed
  | succ fuel ih =>
      cases frames : before.argumentFrames with
      | nil => simp only [unwindArgumentLocals,frames] at completed; cases completed; exact ⟨context_reflexive after,rfl⟩
      | cons previous saved =>
          simp only [unwindArgumentLocals,frames,Option.bind_eq_some_iff] at completed
          obtain ⟨next,left,completed⟩ := completed
          have prefixFacts := active_argument_leave_preserves_context_and_arena_length cfg before next active left
          have nextActive : next.active.isSome = true := by rw [prefixFacts.1.active]; exact active
          have suffix := ih next nextActive completed
          exact ⟨context_transitive before next after prefixFacts.1 suffix.1,suffix.2.trans prefixFacts.2⟩

theorem no_private_normal_return_preserves_storage_roles_and_selected_task (cfg : Config)
    (before after : Runtime size) (ticket : Ticket size) (active : before.active = some ticket)
    (continuation : ticket.continuation = none)
    (completed : returnFromCallback cfg before = some after) :
    after.memory.cells.length = before.memory.cells.length ∧
      (∀ cell, cell ∈ childCells after.memory → cell ∈ childCells before.memory) ∧
      after.memory.selected = before.memory.selected := by
  have activeFlag : before.active.isSome = true := by rw [active]; rfl
  simp only [returnFromCallback,active,Bind.bind,Option.bind_some] at completed
  split at completed
  · cases completed
  · simp only [Option.bind_eq_some_iff] at completed
    obtain ⟨cleared,clearDone,cell,_invocation,completed⟩ := completed
    split at completed
    · simp only [Option.bind_eq_some_iff] at completed
      obtain ⟨released,dropped,completed⟩ := completed
      have clearFacts := active_argument_clear_preserves_context_and_arena_length cfg _ before cleared activeFlag clearDone
      have clearedActive : cleared.active.isSome = true := by rw [clearFacts.1.active]; exact activeFlag
      let staged : Runtime size := { cleared with invocation := none }
      have dropFacts := active_cell_release_preserves_the_callback_context cfg staged released cell clearedActive dropped
      have storage := actual_completion_without_private_retirement_preserves_guest_storage cfg released after ticket continuation completed
      refine ⟨storage.2.2.2.2.trans (dropFacts.2.2.1.trans clearFacts.2),?_,
        storage.2.1.trans (dropFacts.1.selected.trans clearFacts.1.selected)⟩
      intro query member
      have prior := MixedLifetimeScopes.retired_canonical_inventory_has_no_new_child_capability released.memory after.memory
        storage.1 storage.2.2.1 query member
      rw [unchanged_context_keeps_the_exact_child_inventory staged released dropFacts.1] at prior
      change query ∈ childCells cleared.memory at prior
      rw [unchanged_context_keeps_the_exact_child_inventory before cleared clearFacts.1] at prior
      exact prior
    · cases completed

theorem no_private_unwinding_return_preserves_storage_roles_and_selected_task (cfg : Config)
    (before after : Runtime size) (ticket : Ticket size) (active : before.active = some ticket)
    (continuation : ticket.continuation = none)
    (completed : returnWithArgumentUnwind cfg before = some after) :
    after.memory.cells.length = before.memory.cells.length ∧
      (∀ cell, cell ∈ childCells after.memory → cell ∈ childCells before.memory) ∧
      after.memory.selected = before.memory.selected := by
  simp only [returnWithArgumentUnwind,Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨restored,unwound,completed⟩ := completed
  have activeFlag : before.active.isSome = true := by rw [active]; rfl
  have unwindFacts := active_argument_unwind_preserves_context_and_arena_length cfg _ before restored activeFlag unwound
  have restoredActive : restored.active = some ticket := unwindFacts.1.active.trans active
  have returned := no_private_normal_return_preserves_storage_roles_and_selected_task cfg restored after ticket restoredActive continuation completed
  refine ⟨returned.1.trans unwindFacts.2,?_,returned.2.2.trans unwindFacts.1.selected⟩
  intro cell member
  have prior := returned.2.1 cell member
  rw [unchanged_context_keeps_the_exact_child_inventory before restored unwindFacts.1] at prior
  exact prior

theorem no_private_normal_return_preserves_arena_length_and_reduces_child_roles (cfg : Config)
    (before after : Runtime size) (ticket : Ticket size) (active : before.active = some ticket)
    (continuation : ticket.continuation = none)
    (completed : returnFromCallback cfg before = some after) :
    after.memory.cells.length = before.memory.cells.length ∧
      ∀ cell, cell ∈ childCells after.memory → cell ∈ childCells before.memory := by
  have post := no_private_normal_return_preserves_storage_roles_and_selected_task
    cfg before after ticket active continuation completed
  exact ⟨post.1,post.2.1⟩

theorem no_private_unwinding_return_preserves_arena_length_and_reduces_child_roles (cfg : Config)
    (before after : Runtime size) (ticket : Ticket size) (active : before.active = some ticket)
    (continuation : ticket.continuation = none)
    (completed : returnWithArgumentUnwind cfg before = some after) :
    after.memory.cells.length = before.memory.cells.length ∧
      ∀ cell, cell ∈ childCells after.memory → cell ∈ childCells before.memory := by
  have post := no_private_unwinding_return_preserves_storage_roles_and_selected_task
    cfg before after ticket active continuation completed
  exact ⟨post.1,post.2.1⟩

end PerlLocal.FramedFinalizationFootprint
