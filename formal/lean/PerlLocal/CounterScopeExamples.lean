import PerlLocal.CounterScopes
import PerlLocal.CounterReleaseExamples

namespace PerlLocal.CounterScopeExamples
open CounterRelease (State Counted bootstrap)
open CounterScopes
open CellPoolExamples (a b object)
open WeakSlots (Value)
set_option maxRecDepth 16384

def layout := CounterReleaseExamples.layout

def initial : State 2 := bootstrap layout CellPoolExamples.initial

def perform (task : Fin 2) (action : CellOwners.Action) (state : State 2) : Option (State 2) :=
  step layout task action (CounterRelease.select task state)

def writeCurrent (task : Fin 2) (value : Value) (state : State 2) : Option (State 2) :=
  perform task (.write (state.pool.tasks task).slot value) state

def writeCaptured (task : Fin 2) (index : Nat) (value : Value) (state : State 2) : Option (State 2) := do
  let location ← CellPoolExamples.capturedLocation task index state.pool
  perform task (.write location value) state

def captureCurrent (source target : Fin 2) (state : State 2) : Option (State 2) :=
  perform target (.capture (state.pool.tasks source).slot) state

def copyCurrent (task : Fin 2) (state : State 2) : Option (State 2) :=
  perform task (.copyValue (state.pool.tasks task).slot) state

/-- Every operation after this one bootstrap uses the counter executor. -/
def selfAssignment : Option (State 2) := do
  let state ← perform a (.enter (.strong object)) initial
  let state ← captureCurrent a a state
  writeCaptured a 0 (.strong object) state

theorem sole_strong_self_assignment_does_not_retire_the_object :
    selfAssignment.map (fun state => state.pool.events) = some [] ∧
    selfAssignment.map (fun state => state.pool.registry object) = some true ∧
    selfAssignment.map (fun state => OwnershipCounters.get layout.objects state.objects object) = some 1 ∧
    selfAssignment.map (fun state => OwnershipCounters.get layout.holders state.holders (state.pool.tasks a).slot) = some 2 := by decide

theorem replacement_is_installed_before_its_destructor_observation :
    (selfAssignment.bind (writeCaptured a 0 (.text "replacement"))).map (fun state => state.pool.events) =
      some [.destroy object (.text "replacement")] := by decide

/-- Establish the weak saved cell while a copied strong value still owns its
referent, then localize another strong value and drop the independent copy. -/
def weakSavedBeforeExit : Option (State 2) := do
  let state ← writeCurrent a (.strong object) initial
  let state ← copyCurrent a state
  let state ← writeCurrent a (.weak object) state
  let state ← perform a (.enter (.strong object)) state
  perform a .dropExternal state

def weakSavedAfterExit : Option (State 2) := weakSavedBeforeExit.bind (perform a .leave)

theorem weak_saved_cell_stays_weak_while_temporary_owns_the_object :
    weakSavedBeforeExit.map (fun state => state.pool.events) = some [] ∧
    weakSavedBeforeExit.map (fun state => OwnershipCounters.get layout.objects state.objects object) = some 1 ∧
    weakSavedBeforeExit.map (fun state => (state.pool.tasks a).saved.head?.bind (CellOwners.lookup state.pool.cells)) = some (some (.weak object)) := by decide

theorem exit_restores_weak_cell_before_final_destruction_then_clears_it :
    weakSavedAfterExit.map (fun state => state.pool.events) = some [.destroy object (.object object true)] ∧
    weakSavedAfterExit.map (fun state => CounterRelease.observeCurrent state.pool a) = some .undef ∧
    weakSavedAfterExit.map (fun state => OwnershipCounters.get layout.objects state.objects object) = some 0 := by decide

def peerRetainedTemporary : Option (State 2) := do
  let state ← perform a (.enter (.strong object)) initial
  let state ← writeCaptured b 0 (.weak object) state
  let state ← captureCurrent a b state
  perform a .leave state

def afterPeerWrite : Option (State 2) := peerRetainedTemporary.bind (writeCaptured b 0 (.text "peer-edit"))

theorem peer_capture_keeps_temporary_alive_after_scope_exit :
    peerRetainedTemporary.map (fun state => state.pool.events) = some [] ∧
    peerRetainedTemporary.map (fun state => (state.pool.tasks a).saved) = some [] ∧
    peerRetainedTemporary.map (fun state => CellPoolExamples.readCapture b 0 state.pool) = some (some (.object object false)) ∧
    peerRetainedTemporary.map (fun state => OwnershipCounters.get layout.objects state.objects object) = some 1 := by decide

theorem peer_alias_write_observes_releasing_task_context :
    afterPeerWrite.map (fun state => state.pool.events) = some [.destroy object (.text "base-b")] ∧
    afterPeerWrite.map (fun state => CellPoolExamples.readCapture b 0 state.pool) = some (some (.text "peer-edit")) ∧
    afterPeerWrite.map (fun state => CellPoolExamples.readCapture b 1 state.pool) = some (some .undef) := by decide

theorem dropping_peer_alias_reclaims_cell_without_a_second_destructor :
    (afterPeerWrite.bind (perform b .dropCapture)).map (fun state => state.pool.events) = some [.destroy object (.text "base-b")] ∧
    (afterPeerWrite.bind (perform b .dropCapture)).map (fun state => CellOwners.lookup state.pool.cells 3) = some none := by decide

/-- Coherent noncanonical saved stack: restoration returns the same current
cell, so one holder remains. The exit delta must count multiplicity. -/
def repeatedSaved : State 2 := bootstrap layout { CellPoolExamples.initial with
  tasks := fun task => if task = a then { slot := 0, saved := [0] } else (CellPoolExamples.initial.tasks task) }

theorem restoring_same_cell_releases_one_holder_without_tombstoning :
    (perform a .leave repeatedSaved).map (fun state => OwnershipCounters.get layout.holders state.holders 0) = some 1 ∧
    (perform a .leave repeatedSaved).map (fun state => CellOwners.lookup state.pool.cells 0) = some (some (.text "base-a")) := by decide

theorem missing_write_and_empty_exit_fail :
    perform a (.write 3 (.text "bad")) initial = none ∧ perform a .leave initial = none := by decide

/-- Finite scalar programs no longer need reference preparation for local
entry, mutation or exit. Bootstrap only the valid initial shared pool. -/
theorem all_scalar_schedules_keep_exact_counts_and_coherent_cells (actions : List (Fin 2 × CellOwners.Action)) :
    ∀ result, run layout actions initial = some result → Counted layout result ∧ CellPool.Coherent result.pool :=
  (finite_scalar_run_refines_reference_and_keeps_exact_counters layout actions initial
    (CounterRelease.bootstrap_counts_all_owners_once layout CellPoolExamples.initial)
    CellPoolExamples.initial_is_coherent).2

end PerlLocal.CounterScopeExamples
