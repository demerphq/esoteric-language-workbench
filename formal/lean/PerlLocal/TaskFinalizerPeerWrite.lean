import PerlLocal.TaskFinalizerCapsule

/-! Internal plain-cell publication while a callback is parked. The caller
must separately resolve peer access authority. This kernel cannot dispatch a
second death or overwrite an actual readonly argument scalar. -/
namespace PerlLocal.TaskFinalizerPeerWrite
open TaskFinalizerCapsule MixedLifetimeCallbackCursor MixedLifetimeFinalization
open MixedLifetimeCallbackContext

/-- No native availability check: a peer may act while the owner is parked.
Actual lookup, payload class and shared readonly metadata guard publication. -/
def publish (cell : Nat) (text : String) (before : Packed size) : Option (Packed size) := do
  let old ← CellOwners.lookup before.shared.memory.cells cell
  if MixedLifetime.noStrongPayload (some old) && !(before.shared.readonly.contains cell) then
    some { before with shared := { before.shared with memory := { before.shared.memory with
      cells := before.shared.memory.cells.set cell (some (.text text)) } } }
  else none

theorem actual_guarded_plain_publication_preserves_full_callback_boundary
    (cfg : MixedLifetime.Config) (retained : List Nat) (before : Cursor size)
    (cell : Nat) (old : WeakSlots.Value) (text : String)
    (valid : FramedWellFormed cfg retained before) (ongoing : before.done = false)
    (loaded : CellOwners.lookup before.runtime.memory.cells cell = some old)
    (plain : MixedLifetime.noStrongPayload (some old) = true)
    (allowed : writable before.runtime cell = true) :
    FramedWellFormed cfg retained { before with runtime := { before.runtime with memory := {
      before.runtime.memory with cells := before.runtime.memory.cells.set cell (some (.text text)) } } } := by
  let runtime : Runtime size := { before.runtime with memory := { before.runtime.memory with
    cells := before.runtime.memory.cells.set cell (some (.text text)) } }
  have owned := MixedLifetimeCallbackPreservation.framed_replacing_an_actual_plain_payload_with_text_preserves_ownership
    cfg retained before.runtime cell old text valid.ownership loaded plain
  have context : Context before.runtime runtime := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  have support := guarded_assignment_preserves_every_readonly_payload before.runtime runtime cell (.text text) allowed rfl
  have phase := valid.phase
  simp only [ongoing,Bool.false_eq_true,↓reduceIte] at phase
  obtain ⟨ticket,active,_,_⟩ := phase
  have activeFlag : before.runtime.active.isSome = true := by rw [active]; rfl
  exact ⟨owned,
    MixedLifetimeCallbackDomain.plain_text_assignment_preserves_the_supported_domain cfg before.runtime cell old text valid.domain loaded,
    unchanged_context_preserves_native_view_alignment cfg before.runtime runtime context valid.native,
    framed_retained_body_context_preserves_ticket_alignment cfg retained before.runtime runtime context owned support activeFlag valid.alignment,
    valid.history,valid.publication,valid.position,valid.phase,valid.registered⟩

theorem successful_peer_publication_preserves_the_focused_full_boundary
    (cfg : MixedLifetime.Config) (retained : List Nat) (before after : Packed size)
    (cell : Nat) (text : String)
    (valid : FramedWellFormed cfg retained (focus before.shared before.control))
    (ongoing : before.control.done = false) (completed : publish cell text before = some after) :
    FramedWellFormed cfg retained (focus after.shared after.control) ∧
      after.control = before.control ∧ after.shared.active = before.shared.active ∧
      after.shared.nextTicket = before.shared.nextTicket ∧ roots after = roots before := by
  unfold publish at completed
  simp only [Bind.bind,Option.bind_eq_some_iff] at completed
  obtain ⟨old,loaded,completed⟩ := completed
  split at completed
  · rename_i guarded
    have guards := (Bool.and_eq_true _ _).mp guarded
    have allowed : writable (focus before.shared before.control).runtime cell = true := guards.2
    have post := actual_guarded_plain_publication_preserves_full_callback_boundary cfg retained
      (focus before.shared before.control) cell old text valid ongoing loaded guards.1 allowed
    cases completed
    exact ⟨post,rfl,rfl,rfl,rfl⟩
  · cases completed

theorem an_actual_readonly_cell_cannot_be_published_by_the_peer
    (before : Packed size) (cell : Nat) (text : String)
    (sealedCell : before.shared.readonly.contains cell = true) : publish cell text before = none := by
  unfold publish
  cases loaded : CellOwners.lookup before.shared.memory.cells cell with
  | none => rfl
  | some old => simp only [Bind.bind,Option.bind_some,sealedCell,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte]

end PerlLocal.TaskFinalizerPeerWrite
