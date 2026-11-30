import PerlLocal.TaskStructuralViewLaws
import PerlLocal.StructuralArrayLifetimeExamples

/-! SV1 witness over actual Runtime 2 operations. Each state has one current
shared arena; the callback snapshot is a proof projection, never a resume handle.
The outer A is retained explicitly in both admitted views. -/
namespace PerlLocal.TaskStructuralViewExamples
open TaskStructuralViews TaskStructuralViewLaws StructuralArrayLifetime
open StructuralArrayLifetimeExamples (config)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def initial : Pool := TaskStructuralViews.bootstrap config
  [some (.weak config.child.target),some (.text "a"),some (.text "b"),some (.strong config.child.target),some (.text "c")]
  [4] [some 1,some 2,some 3]
def watched := (TaskStructuralViews.executeAndDrain config (.observe 2) initial).getD initial
def localized := (TaskStructuralViews.executeAndDrain config (.localize (.fromStart 1) "t") watched).getD initial
def selectedPeer := (TaskStructuralViews.select 1 localized).getD initial
def peerShifted := (TaskStructuralViews.executeAndDrain config .shift selectedPeer).getD initial
def peerWrote := (TaskStructuralViews.executeAndDrain config (.write 0 "B+") peerShifted).getD initial
def resumed := (TaskStructuralViews.select 0 peerWrote).getD initial
def ownShifted := (TaskStructuralViews.executeAndDrain config .shift resumed).getD initial
def restored := (TaskStructuralViews.executeAndDrain config .leave ownShifted).getD initial
def peerResumed := (TaskStructuralViews.select 1 restored).getD initial
def popStage := (publish config .pop peerResumed).getD initial
def childEntered : Execution 2 := (StructuralArrayLifetime.step config (.ready (focus popStage))).getD (.ready (focus initial))
def childCursor : MixedLifetimeCallbackCursor.Cursor 2 := match childEntered with
  | .callback _ cursor => cursor
  | .ready state => { runtime := state.runtime,code := [],ticket := 0,task := state.runtime.memory.selected }
/-- Read-only root/heap projection of the actual callback execution. -/
def callbackSnapshot : Pool := match childEntered with
  | .ready state => commit popStage state
  | .callback context cursor => commit popStage { context,runtime := cursor.runtime }
def completed := (TaskStructuralViews.executeAndDrain config .pop peerResumed).getD initial

def noLocalPeer := (TaskStructuralViews.select 1 initial).getD initial
def noLocalPushed := (TaskStructuralViews.executeAndDrain config (.push "peer") noLocalPeer).getD initial
def noLocalWrote := (TaskStructuralViews.executeAndDrain config (.write 1 "B+") noLocalPushed).getD initial

theorem every_interleaved_operation_uses_its_actual_successful_result :
    TaskStructuralViews.executeAndDrain config (.observe 2) initial = some watched ∧
    TaskStructuralViews.executeAndDrain config (.localize (.fromStart 1) "t") watched = some localized ∧
    TaskStructuralViews.select 1 localized = some selectedPeer ∧
    TaskStructuralViews.executeAndDrain config .shift selectedPeer = some peerShifted ∧
    TaskStructuralViews.executeAndDrain config (.write 0 "B+") peerShifted = some peerWrote ∧
    TaskStructuralViews.select 0 peerWrote = some resumed ∧
    TaskStructuralViews.executeAndDrain config .shift resumed = some ownShifted ∧
    TaskStructuralViews.executeAndDrain config .leave ownShifted = some restored ∧
    TaskStructuralViews.select 1 restored = some peerResumed ∧ publish config .pop peerResumed = some popStage ∧
    StructuralArrayLifetime.step config (.ready (focus popStage)) = some childEntered ∧
    TaskStructuralViews.executeAndDrain config .pop peerResumed = some completed := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem peer_structure_is_private_but_actual_saved_scalar_mutation_is_shared :
    (localized.contexts 0).cells = [some 1,some 5,some 3] ∧
    (peerWrote.contexts 0) = localized.contexts 0 ∧ (peerWrote.contexts 1).cells = [some 2,some 3] ∧
    readSaved peerWrote 0 = some (.text "B+") ∧ readAt peerWrote 1 0 = some (.text "B+") ∧
    (resumed.contexts 0).cells = [some 1,some 5,some 3] ∧ readSaved resumed 0 = some (.text "B+") := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem own_shift_and_exit_keep_the_moved_temporary_and_peer_child :
    (ownShifted.contexts 0).cells = [some 5,some 3] ∧
    (restored.contexts 0).cells = [some 5,some 2] ∧ (restored.contexts 0).pending = [] ∧
    (restored.contexts 1).cells = [some 2,some 3] ∧
    CellOwners.lookup restored.runtime.memory.cells 5 = some (.text "t") ∧
    readAt restored 0 1 = some (.text "B+") ∧
    OwnershipCounters.get config.child.keys restored.runtime.memory.holders 3 = 1 ∧
    OwnershipCounters.get TargetLifetime.encoding restored.runtime.memory.objects () = 1 ∧
    scalarWeakAlive restored 0 = true ∧ objectWeakAlive restored = true ∧ restored.runtime.memory.events = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem two_positional_holders_share_one_occupied_strong_payload :
    OwnershipCounters.get config.child.keys initial.runtime.memory.holders 3 = 2 ∧
    OwnershipCounters.get TargetLifetime.encoding initial.runtime.memory.objects () = 1 ∧
    MixedLifetime.owners config.child initial.runtime.memory = 1 := by
  exact ⟨rfl,rfl,rfl⟩

theorem actual_last_peer_release_enters_the_real_task_one_finalizer :
    (popStage.contexts 1).releases = [3] ∧
    childCursor.task = (1 : Fin 2) ∧ childCursor.runtime.memory.selected = (1 : Fin 2) ∧
    childCursor.runtime.active.map (fun ticket => ticket.task) = some (1 : Fin 2) ∧
    childCursor.runtime.invocation = some 6 ∧
    CellOwners.lookup callbackSnapshot.runtime.memory.cells 3 = none ∧
    scalarWeakAlive callbackSnapshot 0 = false ∧ objectWeakAlive callbackSnapshot = true ∧
    callbackSnapshot.runtime.memory.events = [.destroy config.child.target (.text "c")] ∧
    TaskStructuralViews.select 0 callbackSnapshot = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_completion_retires_the_child_and_keeps_both_views :
    (completed.contexts 0).cells = [some 5,some 2] ∧ (completed.contexts 1).cells = [some 2] ∧
    scalarWeakAlive completed 0 = false ∧ objectWeakAlive completed = false ∧
    completed.runtime.active = none ∧ completed.runtime.memory.canonical = none ∧
    CellOwners.lookup completed.runtime.memory.cells 3 = none ∧
    CellOwners.lookup completed.runtime.memory.cells 4 = none ∧
    CellOwners.lookup completed.runtime.memory.cells 6 = none ∧
    completed.runtime.memory.events = [.destroy config.child.target (.text "c")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem inspected_callback_prefix_reaches_the_actual_completed_shared_runtime :
    StructuralArrayLifetime.drive config 4 childEntered = some (.ready (focus completed)) ∧
    (commit popStage (focus completed)).runtime = completed.runtime ∧
    (commit popStage (focus completed)).contexts 0 = completed.contexts 0 ∧
    (commit popStage (focus completed)).contexts 1 = completed.contexts 1 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem no_local_control_exposes_structural_policy_and_shared_scalar_identity :
    TaskStructuralViews.executeAndDrain config (.push "peer") noLocalPeer = some noLocalPushed ∧
    TaskStructuralViews.executeAndDrain config (.write 1 "B+") noLocalPushed = some noLocalWrote ∧
    (noLocalWrote.contexts 0).pending = [] ∧ (noLocalWrote.contexts 1).pending = [] ∧
    (noLocalWrote.contexts 0).cells = [some 1,some 2,some 3] ∧
    (noLocalWrote.contexts 1).cells = [some 1,some 2,some 3,some 5] ∧
    readAt noLocalWrote 0 1 = some (.text "B+") ∧ readAt noLocalWrote 1 1 = some (.text "B+") := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Checkpoint where
  | initial | watched | localized | selectedPeer | peerShifted | peerWrote | resumed | ownShifted
  | restored | peerResumed | queued | entered | completed | noLocalPeer | noLocalPushed | noLocalWrote

def atCheckpoint : Checkpoint → Pool
  | .initial => initial | .watched => watched | .localized => localized | .selectedPeer => selectedPeer
  | .peerShifted => peerShifted | .peerWrote => peerWrote | .resumed => resumed | .ownShifted => ownShifted
  | .restored => restored | .peerResumed => peerResumed | .queued => popStage | .entered => callbackSnapshot
  | .completed => completed | .noLocalPeer => noLocalPeer | .noLocalPushed => noLocalPushed | .noLocalWrote => noLocalWrote

theorem every_interleaved_boundary_has_exact_global_ownership (checkpoint : Checkpoint) : Owned config (atCheckpoint checkpoint) := by
  have table : (atCheckpoint checkpoint).runtime.memory.holders = OwnershipCounters.fromKeys config.child.keys
      (structuralRoots (atCheckpoint checkpoint) ++ MixedLifetimeFinalization.roots (atCheckpoint checkpoint).runtime) := by
    cases checkpoint <;> rfl
  have counts : ∀ cell, OwnershipCounters.get config.child.keys (atCheckpoint checkpoint).runtime.memory.holders cell =
      OwnershipCounters.occurrences cell (structuralRoots (atCheckpoint checkpoint) ++ MixedLifetimeFinalization.roots (atCheckpoint checkpoint).runtime) := by
    intro cell
    rw [table,OwnershipCounters.initialized_table_is_exact]
  refine ⟨counts,?_,?_,?_,?_⟩
  · intro cell
    rw [counts]
    cases checkpoint <;> (rcases cell with _ | (_ | (_ | (_ | (_ | (_ | (_ | cell)))))) <;> rfl)
  · cases checkpoint <;> rfl
  · cases checkpoint <;> rfl
  · cases checkpoint <;> rfl

end PerlLocal.TaskStructuralViewExamples
