import PerlLocal.FramedDefaultCallback

/-! A runtime-free task-owned callback control capsule. Native cursors are
focused adapters over the current shared heap, never stored heap snapshots.
The target episode guard and monotone dispatch frontier stay shared. -/
namespace PerlLocal.TaskFinalizerCapsule
open MixedLifetimeCallbackCursor MixedLifetimeFinalization

structure Shared (size : Nat) where
  memory : MixedLifetime.State size
  active : Option (Ticket size)
  nextTicket : Nat
  readonly : List Nat
  dispatched : List Nat

structure Control (size : Nat) where
  invocation : Option Nat
  arguments : List Nat
  argumentFrames : List Nat
  weakArgument : Option Nat
  waiting : Option (PrivateRetirement size)
  awaitingStart : Bool
  code : List Instruction
  next : Nat
  ticket : Nat
  task : Fin size
  paused : Bool
  done : Bool

/-- Private-retirement metadata does not duplicate cells held by the actual
current native task view. Tickets, code and PC are not additional owners. -/
def Control.roots (control : Control size) : List Nat :=
  control.invocation.toList ++ control.arguments ++ control.argumentFrames

def Shared.fromRuntime (runtime : Runtime size) : Shared size := {
  memory := runtime.memory,active := runtime.active,nextTicket := runtime.nextTicket
  readonly := runtime.readonly,dispatched := runtime.dispatched }

def Control.fromCursor (cursor : Cursor size) : Control size := {
  invocation := cursor.runtime.invocation,arguments := cursor.runtime.arguments
  argumentFrames := cursor.runtime.argumentFrames,weakArgument := cursor.runtime.weakArgument
  waiting := cursor.runtime.waiting,awaitingStart := cursor.runtime.awaitingStart
  code := cursor.code,next := cursor.next,ticket := cursor.ticket,task := cursor.task
  paused := cursor.paused,done := cursor.done }

/-- This adapter selects the capsule owner in the current heap. Scheduler
selection may independently name a peer while the capsule is parked. -/
def focusRuntime (shared : Shared size) (control : Control size) : Runtime size := {
  memory := MixedLifetime.select control.task shared.memory
  active := shared.active,nextTicket := shared.nextTicket
  awaitingStart := control.awaitingStart,invocation := control.invocation
  arguments := control.arguments,argumentFrames := control.argumentFrames
  readonly := shared.readonly,weakArgument := control.weakArgument
  waiting := control.waiting,dispatched := shared.dispatched }

def focus (shared : Shared size) (control : Control size) : Cursor size := {
  runtime := focusRuntime shared control,code := control.code,next := control.next
  ticket := control.ticket,task := control.task,paused := control.paused,done := control.done }

structure Packed (size : Nat) where
  shared : Shared size
  control : Control size

def pack (cursor : Cursor size) : Packed size :=
  { shared := Shared.fromRuntime cursor.runtime,control := Control.fromCursor cursor }

/-- Actual holders, with each continuation-owned occurrence counted once. -/
def roots (packed : Packed size) : List Nat :=
  MixedLifetime.roots packed.shared.memory ++ packed.control.roots

def selectPeer (peer : Fin size) (packed : Packed size) : Packed size :=
  { packed with shared := { packed.shared with memory := MixedLifetime.select peer packed.shared.memory } }

theorem packing_and_owner_focus_recover_the_actual_cursor
    (cursor : Cursor size) (owner : cursor.runtime.memory.selected = cursor.task) :
    focus (pack cursor).shared (pack cursor).control = cursor := by
  cases cursor with
  | mk runtime code next ticket task paused done =>
      cases runtime with
      | mk memory active nextTicket awaitingStart invocation arguments argumentFrames readonly weakArgument waiting dispatched =>
          cases memory
          simp only [pack,Shared.fromRuntime,Control.fromCursor,focus,focusRuntime,MixedLifetime.select] at owner ⊢
          cases owner
          rfl

theorem packing_recovers_each_native_continuation_root_once (cursor : Cursor size) :
    (Control.fromCursor cursor).roots = continuationRoots cursor.runtime := rfl

theorem packed_inventory_is_the_actual_native_inventory (cursor : Cursor size) :
    roots (pack cursor) = MixedLifetimeFinalization.roots cursor.runtime := rfl

theorem focusing_uses_the_current_shared_heap_and_frontier (shared : Shared size) (control : Control size) :
    (focus shared control).runtime.memory.cells = shared.memory.cells ∧
    (focus shared control).runtime.memory.holders = shared.memory.holders ∧
    (focus shared control).runtime.memory.objects = shared.memory.objects ∧
    (focus shared control).runtime.memory.tasks = shared.memory.tasks ∧
    (focus shared control).runtime.active = shared.active ∧
    (focus shared control).runtime.nextTicket = shared.nextTicket ∧
    (focus shared control).runtime.dispatched = shared.dispatched := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem peer_selection_does_not_change_the_focused_owner_or_roots
    (peer : Fin size) (packed : Packed size) :
    focus (selectPeer peer packed).shared (selectPeer peer packed).control = focus packed.shared packed.control ∧
    roots (selectPeer peer packed) = roots packed ∧
    (selectPeer peer packed).shared.memory.selected = peer ∧
    (selectPeer peer packed).control = packed.control := by
  cases packed
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem focused_inventory_is_the_packed_current_inventory (packed : Packed size) :
    MixedLifetimeFinalization.roots (focus packed.shared packed.control).runtime = roots packed := rfl

theorem packing_an_owner_aligned_cursor_preserves_its_full_boundary
    (cfg : MixedLifetime.Config) (retained : List Nat) (cursor : Cursor size)
    (valid : FramedWellFormed cfg retained cursor)
    (owner : cursor.runtime.memory.selected = cursor.task) :
    FramedWellFormed cfg retained (focus (pack cursor).shared (pack cursor).control) := by
  rw [packing_and_owner_focus_recover_the_actual_cursor cursor owner]
  exact valid


theorem equal_retained_multiplicities_preserve_the_full_callback_boundary
    (cfg : MixedLifetime.Config) (before after : List Nat) (cursor : Cursor size)
    (valid : FramedWellFormed cfg before cursor)
    (same : ∀ cell, OwnershipCounters.occurrences cell before = OwnershipCounters.occurrences cell after) :
    FramedWellFormed cfg after cursor := by
  have owned : MixedLifetimeFinalizationLaws.FramedOwnership cfg after cursor.runtime := by
    refine ⟨?_,valid.ownership.occupied,valid.ownership.objects,valid.ownership.live,valid.ownership.canonical⟩
    intro cell
    have counted := valid.ownership.counted cell
    simp only [CounterRelease.occurrences_append,same] at counted ⊢
    exact counted
  exact ⟨owned,valid.domain,valid.native,valid.alignment,valid.history,valid.publication,
    valid.position,valid.phase,valid.registered⟩

end PerlLocal.TaskFinalizerCapsule
