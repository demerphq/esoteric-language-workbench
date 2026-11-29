import PerlLocal.MixedLifetimeCallbackCursor
import PerlLocal.MixedLifetimeCallbackPreservation
import PerlLocal.MixedLifetimeCallbackContext
import PerlLocal.MixedLifetimeFinalizationExamples

namespace PerlLocal.MixedLifetimeCallbackCursorExamples
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws
open MixedLifetimeCallbackCursor
open MixedLifetimeExamples (config)
open MixedLifetimeFinalizationExamples
local instance natEquality : BEq Nat := ⟨fun left right => decide (left = right)⟩
local instance natEqualityReflexive : ReflBEq Nat where
  rfl := by intro value; exact decide_eq_true rfl
local instance natEqualityLawful : LawfulBEq Nat where
  rfl := by intro value; exact decide_eq_true rfl
  eq_of_beq := by intro left right same; exact of_decide_eq_true same

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem actual_boundaries_align_ticket_invocation_and_pending_private_retirement (checkpoint : Checkpoint) :
    Aligned config (atCheckpoint checkpoint) := by
  cases checkpoint
  all_goals first
  | exact ⟨rfl,rfl,rfl,rfl⟩
  | (refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
     intro pending same
     cases same <;> exact ⟨rfl,rfl⟩)

theorem actual_boundaries_have_fresh_automatic_history (checkpoint : Checkpoint) :
    FreshHistory (atCheckpoint checkpoint) := by
  have certificate : (atCheckpoint checkpoint).dispatched.all
      (fun identity => decide (identity < (atCheckpoint checkpoint).nextTicket)) = true := by
    cases checkpoint <;> rfl
  intro identity member
  exact of_decide_eq_true (List.all_eq_true.mp certificate identity member)

theorem actual_histories_publish_unique_active_tickets (checkpoint : Checkpoint) :
    PublishedHistory (atCheckpoint checkpoint) := by
  cases checkpoint
  all_goals first
  | (change ([0] : List Nat).Nodup ∧ (0 ∈ [0] ∧ 0 + 1 = 1); decide)
  | (change ([0] : List Nat).Nodup ∧ True; decide)
  | (change ([0,1] : List Nat).Nodup ∧ (1 ∈ [0,1] ∧ 1 + 1 = 2); decide)
  | (change ([0,1] : List Nat).Nodup ∧ True; decide)

theorem actual_boundaries_preserve_argument_and_child_roles (checkpoint : Checkpoint) :
    MixedLifetimeCallbackDomain.Domain config (atCheckpoint checkpoint) := by
  cases checkpoint <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem actual_private_views_match_their_retirement_in_both_directions (checkpoint : Checkpoint) :
    NativeAlignment config (atCheckpoint checkpoint) := by
  refine ⟨?_,?_,?_⟩
  · intro who
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; cases checkpoint <;> rfl
  · intro who frame member
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; cases checkpoint <;> cases member
  · intro who
    have same : who = (0 : Fin 1) := Fin.ext (by omega)
    subst who; cases checkpoint <;> first | rfl | exact ⟨rfl,rfl⟩

def fallback : Cursor 1 := { runtime := initial, code := [], ticket := 0, task := 0 }
def noRescueCode : List Instruction := [.observe, .clear, .finish]
def valueCode : List Instruction := [.observe, .copy, .clear, .finish]
def cellCode : List Instruction := [.observe, .write 2 "changed", .local "local", .clear,
  .leave, .capture, .clear, .finish]

def noRescueStart := (start entered noRescueCode).getD fallback
def valueStart := (start entered valueCode).getD fallback
def cellStart := (start entered cellCode).getD fallback

def noRescueEnd := (MixedLifetimeCallbackCursor.run config (List.replicate 3 .tick) noRescueStart).getD fallback
def valuePrefix := (MixedLifetimeCallbackCursor.run config [.tick, .tick] valueStart).getD fallback
def valueEnd := (MixedLifetimeCallbackCursor.run config [.pause, .resume, .tick, .tick] valuePrefix).getD fallback
def cellPrefix := (MixedLifetimeCallbackCursor.run config (List.replicate 4 .tick) cellStart).getD fallback
def cellEnd := (MixedLifetimeCallbackCursor.run config [.pause, .resume, .tick, .tick, .tick, .tick] cellPrefix).getD fallback

theorem observed_programs_enter_the_actual_callback_cursor :
    start entered noRescueCode = some noRescueStart ∧ start entered valueCode = some valueStart ∧
    start entered cellCode = some cellStart := by exact ⟨rfl,rfl,rfl⟩

theorem pausing_after_value_rescue_resumes_at_clear_without_another_copy :
    MixedLifetimeCallbackCursor.run config [.tick, .tick] valueStart = some valuePrefix ∧
    valuePrefix.next = 2 ∧ (valuePrefix.runtime.memory.tasks 0).copies = [.strong config.target] ∧
    tick config (pause valuePrefix) = none ∧
    MixedLifetimeCallbackCursor.run config [.pause, .resume, .tick, .tick] valuePrefix = some valueEnd ∧
    valueEnd.next = 4 ∧ valueEnd.done = true ∧ valueEnd.runtime = afterValue ∧
    (valueEnd.runtime.memory.tasks 0).copies = [.strong config.target] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pausing_after_local_argument_clear_resumes_at_its_restoration :
    MixedLifetimeCallbackCursor.run config (List.replicate 4 .tick) cellStart = some cellPrefix ∧
    cellPrefix.next = 4 ∧ cellPrefix.runtime = { localizedCleared with awaitingStart := false } ∧
    tick config (pause cellPrefix) = none ∧
    MixedLifetimeCallbackCursor.run config [.pause, .resume, .tick, .tick, .tick, .tick] cellPrefix = some cellEnd ∧
    cellEnd.next = 8 ∧ cellEnd.done = true ∧ cellEnd.runtime = afterCell := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem no_rescue_cursor_reaches_the_atomic_observation_refinement :
    MixedLifetimeCallbackCursor.run config (List.replicate 3 .tick) noRescueStart = some noRescueEnd ∧
    noRescueEnd.runtime = afterNone ∧ noRescueEnd.done = true ∧
    tick config (MixedLifetimeCallbackCursor.resume (pause noRescueEnd)) = none := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem all_three_actual_cursors_start_well_formed :
    WellFormed config noRescueStart ∧ WellFormed config valueStart ∧ WellFormed config cellStart := by
  have ownership := every_executed_callback_boundary_has_exact_ownership .entered
  have aligned := actual_boundaries_align_ticket_invocation_and_pending_private_retirement .entered
  have history := actual_boundaries_have_fresh_automatic_history .entered
  have publication := actual_histories_publish_unique_active_tickets .entered
  have domain := actual_boundaries_preserve_argument_and_child_roles .entered
  have native := actual_private_views_match_their_retirement_in_both_directions .entered
  exact ⟨actual_start_establishes_the_public_callback_boundary config entered noRescueCode noRescueStart ownership aligned history publication domain native (by rfl),
    actual_start_establishes_the_public_callback_boundary config entered valueCode valueStart ownership aligned history publication domain native (by rfl),
    actual_start_establishes_the_public_callback_boundary config entered cellCode cellStart ownership aligned history publication domain native (by rfl)⟩


theorem concrete_runtime_boundary_supplies_cursor_ownership (cursor : Cursor 1) (checkpoint : Checkpoint)
    (runtime : cursor.runtime = { atCheckpoint checkpoint with awaitingStart := false }) (position : cursor.next ≤ cursor.code.length)
    (phase : if cursor.done then cursor.runtime.active = none else
      ∃ ticket, cursor.runtime.active = some ticket ∧ ticket.identity = cursor.ticket ∧ ticket.task = cursor.task) :
    WellFormed config cursor := by
  have ownership := every_executed_callback_boundary_has_exact_ownership checkpoint
  have aligned := actual_boundaries_align_ticket_invocation_and_pending_private_retirement checkpoint
  have history := actual_boundaries_have_fresh_automatic_history checkpoint
  have publication := actual_histories_publish_unique_active_tickets checkpoint
  have domain := actual_boundaries_preserve_argument_and_child_roles checkpoint
  have native := actual_private_views_match_their_retirement_in_both_directions checkpoint
  have ownershipMarked : Ownership config { atCheckpoint checkpoint with awaitingStart := false } :=
    ⟨ownership.counted, ownership.occupied, ownership.objects, ownership.live, ownership.canonical⟩
  have alignedMarked : Aligned config { atCheckpoint checkpoint with awaitingStart := false } := aligned
  have historyMarked : FreshHistory { atCheckpoint checkpoint with awaitingStart := false } := history
  have publicationMarked : PublishedHistory { atCheckpoint checkpoint with awaitingStart := false } := publication
  have domainMarked : MixedLifetimeCallbackDomain.Domain config { atCheckpoint checkpoint with awaitingStart := false } :=
    ⟨domain.admitted, domain.children, domain.separated, domain.readonlyBounded⟩
  have nativeMarked : NativeAlignment config { atCheckpoint checkpoint with awaitingStart := false } :=
    ⟨native.depths, native.targets, native.views⟩
  rw [← runtime] at ownershipMarked alignedMarked historyMarked publicationMarked domainMarked nativeMarked
  exact ⟨ownershipMarked, domainMarked, nativeMarked, alignedMarked, historyMarked, publicationMarked, position, phase, by rw [runtime]⟩

theorem resumed_prefixes_and_completed_cursors_keep_the_full_boundary :
    WellFormed config valuePrefix ∧ WellFormed config cellPrefix ∧
      WellFormed config noRescueEnd ∧ WellFormed config valueEnd ∧ WellFormed config cellEnd := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply concrete_runtime_boundary_supplies_cursor_ownership valuePrefix .valueRescued (by rfl) (by decide)
    exact ⟨{ identity := 0, task := 0, argument := 6, continuation := some { task := 0, cells := [2,3,4] } },rfl,rfl,rfl⟩
  · apply concrete_runtime_boundary_supplies_cursor_ownership cellPrefix .localizedCleared (by rfl) (by decide)
    exact ⟨{ identity := 0, task := 0, argument := 6, continuation := some { task := 0, cells := [2,3,4] } },rfl,rfl,rfl⟩
  · exact concrete_runtime_boundary_supplies_cursor_ownership noRescueEnd .afterNone (by rfl) (by decide) (by rfl)
  · exact concrete_runtime_boundary_supplies_cursor_ownership valueEnd .afterValue (by rfl) (by decide) (by rfl)
  · exact concrete_runtime_boundary_supplies_cursor_ownership cellEnd .afterCell (by rfl) (by decide) (by rfl)


theorem executing_value_rescue_cannot_be_restarted_at_instruction_zero :
    start valuePrefix.runtime valueCode = none ∧
    (valuePrefix.runtime.memory.tasks 0).copies = [.strong config.target] ∧
    start cellPrefix.runtime cellCode = none := by exact ⟨rfl,rfl,rfl⟩


theorem actual_rescue_prefixes_instantiate_universal_callback_ownership :
    Ownership config valuePrefix.runtime ∧ Ownership config cellPrefix.runtime := by
  have starts := all_three_actual_cursors_start_well_formed
  exact ⟨MixedLifetimeCallbackPreservation.every_successful_callback_prefix_before_return_preserves_ownership
      config [.tick,.tick] valueStart valuePrefix starts.2.1.ownership (by rfl) (by rfl),
    MixedLifetimeCallbackPreservation.every_successful_callback_prefix_before_return_preserves_ownership
      config (List.replicate 4 .tick) cellStart cellPrefix starts.2.2.ownership (by rfl) (by rfl)⟩


/-- Target-only accounting intentionally does not classify arbitrary foreign
object edges. Total return must also require the bounded payload domain. -/
def foreignChild : Runtime 1 := { entered with memory := { entered.memory with
  cells := entered.memory.cells.set 2 (some (.strong { index := 32, generation := 1 })) } }

theorem target_ownership_alone_does_not_guarantee_total_callback_return :
    Ownership config foreignChild ∧ returnFromCallback config foreignChild = none ∧
      noStrongPayload (CellOwners.lookup foreignChild.memory.cells 2) = false := by
  have certificate : foreignChild.memory.holders = OwnershipCounters.fromKeys config.keys
      (MixedLifetimeFinalization.roots foreignChild) := by rfl
  have counts : ∀ cell, OwnershipCounters.get config.keys foreignChild.memory.holders cell =
      OwnershipCounters.occurrences cell (MixedLifetimeFinalization.roots foreignChild) := by
    intro cell
    rw [certificate, OwnershipCounters.initialized_table_is_exact]
  refine ⟨⟨counts, ?_, rfl, rfl, rfl⟩, rfl, rfl⟩
  intro cell
  rw [counts]
  rcases cell with _ | (_ | (_ | (_ | (_ | (_ | (_ | cell)))))) <;> rfl


theorem the_supported_callback_domain_rejects_the_foreign_child_control :
    ¬ MixedLifetimeCallbackDomain.Domain config foreignChild := by
  intro domain
  have member : 2 ∈ childCells foreignChild.memory := List.mem_append.mpr (Or.inl List.mem_cons_self)
  have plain := List.all_eq_true.mp domain.children 2 member
  change false = true at plain
  cases plain


def forgottenRetirement : Cursor 1 := { noRescueStart with runtime := { noRescueStart.runtime with
  active := noRescueStart.runtime.active.map (fun ticket => { ticket with continuation := none })
  waiting := none } }

def forgottenAfter : Runtime 1 := (returnFromCallback config forgottenRetirement.runtime).getD initial

theorem lost_retirement_is_rejected_before_native_reentry :
    ¬ WellFormed config forgottenRetirement ∧
      returnFromCallback config forgottenRetirement.runtime = some forgottenAfter ∧
      ¬ MixedLifetime.Valid config forgottenAfter.memory := by
  refine ⟨?_, rfl, ?_⟩
  · intro valid
    have views := valid.native.views 0
    change true = false at views
    cases views
  · intro valid
    have views := valid.views 0
    change true = false at views
    cases views

theorem completed_observation_programs_reenter_the_native_ownership_boundary :
    MixedLifetime.Valid config afterNone.memory ∧ MixedLifetime.Valid config afterValue.memory ∧
      MixedLifetime.Valid config afterCell.memory := by
  have valid := resumed_prefixes_and_completed_cursors_keep_the_full_boundary
  exact ⟨completed_public_callback_has_native_ownership_invariants config noRescueEnd valid.2.2.1 (by rfl),
    completed_public_callback_has_native_ownership_invariants config valueEnd valid.2.2.2.1 (by rfl),
    completed_public_callback_has_native_ownership_invariants config cellEnd valid.2.2.2.2 (by rfl)⟩


theorem actual_rescue_prefixes_instantiate_full_body_preservation :
    WellFormed config valuePrefix ∧ WellFormed config cellPrefix := by
  have starts := all_three_actual_cursors_start_well_formed
  exact ⟨MixedLifetimeCallbackContext.every_successful_body_schedule_preserves_the_public_boundary config
      [.tick,.tick] valueStart valuePrefix starts.2.1 (by rfl) (by rfl),
    MixedLifetimeCallbackContext.every_successful_body_schedule_preserves_the_public_boundary config
      (List.replicate 4 .tick) cellStart cellPrefix starts.2.2 (by rfl) (by rfl)⟩

end PerlLocal.MixedLifetimeCallbackCursorExamples
