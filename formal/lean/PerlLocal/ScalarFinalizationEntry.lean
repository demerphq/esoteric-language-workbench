import PerlLocal.MixedLifetimeScopes

/-! The first graph boundary intercepts a blessed scalar's actual last holder
before tombstoning. Its binding holder transfers into an explicit target
lease. No payload snapshot, extra referent owner or hidden task capture exists.
Nested callback execution is a subsequent composition obligation. -/
namespace PerlLocal.ScalarFinalizationEntry
open MixedLifetime

structure Result where
  holders : OwnershipCounters.Table
  cells : CellOwners.Cells
  detached : Option WeakSlots.Value
  lease : Option Nat

/-- A last blessed holder moves into the returned target lease. Ordinary
nonfinal drops and unblessed final drops use the original detachment kernel. -/
def release (keys : OwnershipCounters.Encoding Nat) (blessed : Bool)
    (holders : OwnershipCounters.Table) (cell : Nat) (cells : CellOwners.Cells) : Option Result :=
  if blessed ∧ OwnershipCounters.get keys holders cell = 1 then do
    let _ ← CellOwners.lookup cells cell
    some { holders, cells, detached := none, lease := some cell }
  else
    (CellArenaLaws.kernel keys holders cell cells).map fun result =>
      { holders := result.holders, cells := result.storage, detached := result.detached, lease := none }

theorem unblessed_release_is_exactly_the_existing_detachment (keys : OwnershipCounters.Encoding Nat)
    (holders : OwnershipCounters.Table) (cell : Nat) (cells : CellOwners.Cells) :
    release keys false holders cell cells = (CellArenaLaws.kernel keys holders cell cells).map fun result =>
      { holders := result.holders, cells := result.storage, detached := result.detached, lease := none } := by
  simp only [release,Bool.false_eq_true,false_and,↓reduceIte]

theorem last_blessed_release_transfers_the_holder_without_erasing_the_value (keys : OwnershipCounters.Encoding Nat)
    (holders : OwnershipCounters.Table) (cell : Nat) (cells : CellOwners.Cells) (value : WeakSlots.Value)
    (last : OwnershipCounters.get keys holders cell = 1) (loaded : CellOwners.lookup cells cell = some value) :
    release keys true holders cell cells = some { holders, cells, detached := none, lease := some cell } := by
  simp only [release,last,and_self,↓reduceIte,Bind.bind,loaded,Option.bind_some]

theorem nonfinal_blessed_release_uses_the_existing_detachment (keys : OwnershipCounters.Encoding Nat)
    (holders : OwnershipCounters.Table) (cell : Nat) (cells : CellOwners.Cells)
    (nonfinal : OwnershipCounters.get keys holders cell ≠ 1) :
    release keys true holders cell cells = (CellArenaLaws.kernel keys holders cell cells).map fun result =>
      { holders := result.holders, cells := result.storage, detached := result.detached, lease := none } := by
  simp only [release,nonfinal,and_false,↓reduceIte]

structure Phase (size : Nat) where
  memory : State size
  lease : Option Nat
  detached : Option WeakSlots.Value

/-- Restore the actual saved binding before choosing scalar destruction policy.
The lease is an explicit root in this phase, not a guest capture slot. -/
def popHash (cfg : Config) (blessed : Nat → Bool) (state : State size) : Option (Phase size) :=
  match (state.tasks state.selected).pending with
  | .hash previous :: rest => do
      let cell := (state.tasks state.selected).binding
      let restored := MixedLifetimeScopes.prepareHashExit state previous rest
      let result ← release cfg.keys (blessed cell) restored.holders cell restored.cells
      some {
        memory := { restored with cells := result.cells, holders := result.holders }
        lease := result.lease, detached := result.detached }
  | _ => none

def roots (phase : Phase size) : List Nat := MixedLifetime.roots phase.memory ++ phase.lease.toList

theorem unblessed_hash_pop_refines_actual_native_scalar_detachment (cfg : Config)
    (blessed : Nat → Bool) (state : State size) (previous : Nat) (rest : List MixedLifetime.Frame)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest)
    (unmarked : blessed (state.tasks state.selected).binding = false) :
    popHash cfg blessed state =
      (MixedLifetime.detach cfg (state.tasks state.selected).binding
        (MixedLifetimeScopes.prepareHashExit state previous rest)).map fun (memory,detached) =>
          { memory,lease := none,detached } := by
  simp only [popHash,pending,unmarked,unblessed_release_is_exactly_the_existing_detachment,
    MixedLifetimeScopes.prepareHashExit,setTask,Bind.bind]
  unfold MixedLifetime.detach
  change ((CellArenaLaws.kernel cfg.keys state.holders (state.tasks state.selected).binding state.cells).map _).bind _ =
    ((CellArenaLaws.kernel cfg.keys state.holders (state.tasks state.selected).binding state.cells).map _).map _
  cases native : CellArenaLaws.kernel cfg.keys state.holders (state.tasks state.selected).binding state.cells <;> rfl

structure Ownership (cfg : Config) (phase : Phase size) : Prop where
  counted : ∀ cell, OwnershipCounters.get cfg.keys phase.memory.holders cell = OwnershipCounters.occurrences cell (roots phase)
  occupied : CellArenaLaws.Coherent cfg.keys phase.memory.cells phase.memory.holders
  objects : OwnershipCounters.get TargetLifetime.encoding phase.memory.objects () = MixedLifetime.owners cfg phase.memory
  live : phase.memory.registry cfg.target = decide (0 < MixedLifetime.owners cfg phase.memory)
  canonical : phase.memory.canonical.isSome = phase.memory.registry cfg.target

def opened (state : State size) (previous : Nat) (rest : List MixedLifetime.Frame) : Phase size :=
  { memory := MixedLifetimeScopes.prepareHashExit state previous rest
    lease := some (state.tasks state.selected).binding, detached := none }

theorem actual_hash_pop_publishes_the_restored_binding_before_scalar_entry (cfg : Config)
    (blessed : Nat → Bool) (state : State size) (previous : Nat) (rest : List MixedLifetime.Frame)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest)
    (marked : blessed (state.tasks state.selected).binding = true)
    (last : OwnershipCounters.get cfg.keys state.holders (state.tasks state.selected).binding = 1)
    (value : WeakSlots.Value) (loaded : CellOwners.lookup state.cells (state.tasks state.selected).binding = some value) :
    popHash cfg blessed state = some (opened state previous rest) := by
  have transferred := last_blessed_release_transfers_the_holder_without_erasing_the_value cfg.keys state.holders
    (state.tasks state.selected).binding state.cells value last loaded
  simp only [popHash,pending,marked,MixedLifetimeScopes.prepareHashExit,setTask,Bind.bind]
  rw [transferred]
  rfl

theorem moving_the_last_binding_holder_into_the_target_lease_preserves_ownership (cfg : Config)
    (state : State size) (previous : Nat) (rest : List MixedLifetime.Frame) (valid : Valid cfg state)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest) :
    Ownership cfg (opened state previous rest) := by
  have unchanged := MixedLifetimeScopes.hash_pop_removes_no_independent_object_hold cfg state previous rest pending
  refine ⟨?_,valid.occupied,?_,?_,valid.canonical⟩
  · intro query
    have delta := MixedLifetimeScopes.hash_pop_transfers_the_saved_holder state previous rest pending query
    change OwnershipCounters.get cfg.keys state.holders query = _
    rw [valid.counted query]
    simp only [roots,opened,CounterRelease.occurrences_append,Option.toList_some,OwnershipCounters.occurrences,Nat.add_zero]
    exact delta.symm
  · change OwnershipCounters.get TargetLifetime.encoding state.objects () =
      MixedLifetime.owners cfg (MixedLifetimeScopes.prepareHashExit state previous rest)
    rw [unchanged]; exact valid.objects
  · change state.registry cfg.target = decide
      (0 < MixedLifetime.owners cfg (MixedLifetimeScopes.prepareHashExit state previous rest))
    rw [unchanged]; exact valid.live

theorem scalar_entry_keeps_the_current_payload_and_the_single_child_owner (cfg : Config)
    (state : State size) (previous : Nat) (rest : List MixedLifetime.Frame)
    (pending : (state.tasks state.selected).pending = .hash previous :: rest) :
    (opened state previous rest).memory.cells = state.cells ∧
    (opened state previous rest).memory.objects = state.objects ∧
    (opened state previous rest).memory.events = state.events ∧
    MixedLifetime.owners cfg (opened state previous rest).memory = MixedLifetime.owners cfg state ∧
    ((opened state previous rest).memory.tasks state.selected).binding = previous := by
  refine ⟨rfl,rfl,rfl,MixedLifetimeScopes.hash_pop_removes_no_independent_object_hold cfg state previous rest pending,?_⟩
  simp only [opened,MixedLifetimeScopes.prepareHashExit,setTask,↓reduceIte]

end PerlLocal.ScalarFinalizationEntry
