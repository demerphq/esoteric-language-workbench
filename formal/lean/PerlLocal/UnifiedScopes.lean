import PerlLocal.ArrayScopes
import PerlLocal.Callbacks

/-! One authoritative heterogeneous cleanup stack for ordinary hash/array
entries. Legacy hash frames remain empty. Pure successful cleanup preserves
heap contents/supply; unsupported array restoration retains the pending frame.
This does not integrate magic callbacks, holes or cancellation inside callbacks. -/

namespace PerlLocal.UnifiedScopes
open Places AggregateViews MixedPaths

inductive Frame where
  | hash (key : List Bool) (saved : Option Entry)
  | array (object : ObjectId) (selector : ArrayLocal.Selector) (previous : Loc)
  deriving DecidableEq, Repr

inductive Reason where
  | normal
  | thrown (message : String)
  | cancelled
  deriving DecidableEq, Repr

structure State where
  machine : MixedPaths.Machine
  pending : List Frame := []
  restored : List Frame := []
  reason : Reason := .normal
  blocked : Bool := false

def FrameBound (next : Loc) : Frame → Prop
  | .hash _ saved => HashAllocation.OverrideBound next saved
  | .array _ _ previous => previous < next

structure WellFormed (state : State) : Prop where
  machine : MixedPaths.WellFormed state.machine
  legacyEmpty : state.machine.core.state.scope.frames = []
  pending : ∀ frame ∈ state.pending, FrameBound state.machine.core.next frame

def enterHash (encoding : MixedPaths.Encoding) (place : Place) (value : Datum) (state : State) : State :=
  let saved := Views.get state.machine.core.state.scope.view (encoding.entries place)
  let allocated := MixedPaths.allocate value state.machine
  { state with
    machine := { allocated with core := { allocated.core with state := { allocated.core.state with
      scope := { allocated.core.state.scope with
        view := Views.put allocated.core.state.scope.view (encoding.entries place) (.cell state.machine.core.next) } } } }
    pending := .hash (encoding.entries place) saved :: state.pending }

def enterArray (encoding : MixedPaths.Encoding) (object : ObjectId) (selector : ArrayLocal.Selector)
    (value : Datum) (state : State) : Option State := do
  let cells := shape encoding state.machine object
  let index ← ArrayLocal.resolveIndex selector cells.length
  let previous ← ArrayLocal.getAt cells index
  let allocated := MixedPaths.allocate value state.machine
  return { state with
    machine := MixedPaths.setShape encoding allocated object (ArrayLocal.replace cells index state.machine.core.next)
    pending := .array object selector previous :: state.pending }

def restoreFrame (encoding : MixedPaths.Encoding) (frame : Frame) (machine : MixedPaths.Machine) :
    Option MixedPaths.Machine :=
  match frame with
  | .hash key saved => some { machine with core := { machine.core with state := { machine.core.state with
      scope := { machine.core.state.scope with view := HashScopes.restoreKey machine.core.state.scope.view key saved } } } }
  | .array object selector previous => do
      let restored ← ArrayLocal.restore { selector, previous } (shape encoding machine object)
      return MixedPaths.setShape encoding machine object restored

def unwindStep (encoding : MixedPaths.Encoding) (state : State) : State :=
  if state.blocked then state else
    match state.pending with
    | [] => state
    | frame :: rest => match restoreFrame encoding frame state.machine with
      | none => { state with blocked := true }
      | some machine => { state with machine, pending := rest, restored := state.restored ++ [frame] }

def unwind : Nat → MixedPaths.Encoding → State → State
  | 0, _, state => state
  | fuel + 1, encoding, state => unwind fuel encoding (unwindStep encoding state)

theorem frame_bound_monotone (small large : Loc) (frame : Frame) (bound : small ≤ large)
    (allocated : FrameBound small frame) : FrameBound large frame := by
  cases frame with
  | hash key saved => exact HashAllocation.override_bound_monotone small large saved bound allocated
  | array object selector previous => exact Nat.lt_of_lt_of_le allocated bound

def captureCell (location : Loc) (state : State) : State :=
  { state with machine := { state.machine with core := { state.machine.core with
      captured := location :: state.machine.core.captured } } }

theorem capturing_allocated_cell_preserves_allocation (location : Loc) (state : State)
    (well : WellFormed state) (allocated : location < state.machine.core.next) : WellFormed (captureCell location state) := by
  constructor
  · constructor
    · constructor
      · exact well.machine.core.base
      · exact well.machine.core.view
      · exact well.machine.core.saved
      · intro root member
        simp only [captureCell, List.mem_cons] at member
        rcases member with equal | member
        · subst root; exact allocated
        · exact well.machine.core.captured root member
    · exact well.machine.base
    · exact well.machine.views
  · exact well.legacyEmpty
  · exact well.pending

def captureHash (encoding : MixedPaths.Encoding) (object : ObjectId) (key : String) (state : State) : State :=
  match entry state.machine.core.state.heap encoding.entries state.machine.core.state.scope.view (.hashElement object key) with
  | .cell location => captureCell location state
  | _ => state

theorem hash_capture_preserves_allocation (encoding : MixedPaths.Encoding) (object : ObjectId) (key : String)
    (state : State) (well : WellFormed state) : WellFormed (captureHash encoding object key state) := by
  cases selected : entry state.machine.core.state.heap encoding.entries state.machine.core.state.scope.view (.hashElement object key) with
  | absent => simpa [captureHash, selected] using well
  | object id => simpa [captureHash, selected] using well
  | cell location =>
      simp only [captureHash, selected]
      apply capturing_allocated_cell_preserves_allocation location state well
      simpa [selected, HashAllocation.EntryBound] using
        HashAllocation.effective_entry_is_allocated state.machine.core encoding.entries (.hashElement object key) well.machine.core

def captureArray (encoding : MixedPaths.Encoding) (object : ObjectId) (selector : ArrayLocal.Selector)
    (state : State) : Option State := do
  let cells := shape encoding state.machine object
  let index ← ArrayLocal.resolveIndex selector cells.length
  let location ← ArrayLocal.getAt cells index
  return captureCell location state

theorem array_capture_preserves_allocation (encoding : MixedPaths.Encoding) (object : ObjectId)
    (selector : ArrayLocal.Selector) (state result : State) (well : WellFormed state)
    (captured : captureArray encoding object selector state = some result) : WellFormed result := by
  cases index : ArrayLocal.resolveIndex selector (shape encoding state.machine object).length with
  | none => simp [captureArray, index] at captured
  | some position =>
      cases previous : ArrayLocal.getAt (shape encoding state.machine object) position with
      | none => simp [captureArray, index, previous] at captured
      | some location =>
          simp [captureArray, index, previous] at captured
          subst result
          exact capturing_allocated_cell_preserves_allocation location state well
            (selected_shape_is_allocated encoding state.machine object well.machine location
              (ArrayScopes.get_at_returns_member _ _ _ previous))

def writeCaptured (index : Nat) (value : Datum) (state : State) : State :=
  { state with machine := { state.machine with
      core := HashAllocation.writeCaptured index value state.machine.core } }

theorem captured_write_preserves_allocation (index : Nat) (value : Datum) (state : State)
    (well : WellFormed state) : WellFormed (writeCaptured index value state) := by
  cases found : state.machine.core.captured[index]? with
  | none => simpa [writeCaptured, HashAllocation.writeCaptured, found] using well
  | some location =>
      simp only [writeCaptured, HashAllocation.writeCaptured, found]
      exact ⟨⟨⟨well.machine.core.base, well.machine.core.view, well.machine.core.saved,
        well.machine.core.captured⟩, well.machine.base, well.machine.views⟩, well.legacyEmpty, well.pending⟩

theorem hash_entry_preserves_allocation (encoding : MixedPaths.Encoding) (place : Place)
    (value : Datum) (state : State) (well : WellFormed state) : WellFormed (enterHash encoding place value state) := by
  have allocated := allocation_preserves_all_array_roots state.machine value well.machine
  constructor
  · constructor
    · constructor
      · exact allocated.core.base
      · exact HashAllocation.put_preserves_view_bound _ _ _ _ allocated.core.view (Nat.lt_succ_self _)
      · exact allocated.core.saved
      · exact allocated.core.captured
    · exact allocated.base
    · exact allocated.views
  · exact well.legacyEmpty
  · intro frame member
    simp only [enterHash, List.mem_cons] at member
    rcases member with equal | member
    · subst frame
      exact HashAllocation.override_bound_monotone _ _ _ (Nat.le_succ _)
        (well.machine.core.view (encoding.entries place))
    · exact frame_bound_monotone _ _ frame (Nat.le_succ _) (well.pending frame member)

theorem array_entry_preserves_allocation (encoding : MixedPaths.Encoding) (object : ObjectId)
    (selector : ArrayLocal.Selector) (value : Datum) (state result : State) (well : WellFormed state)
    (entered : enterArray encoding object selector value state = some result) : WellFormed result := by
  cases index : ArrayLocal.resolveIndex selector (shape encoding state.machine object).length with
  | none => simp [enterArray, index] at entered
  | some position =>
      cases previous : ArrayLocal.getAt (shape encoding state.machine object) position with
      | none => simp [enterArray, index, previous] at entered
      | some location =>
          simp [enterArray, index, previous] at entered
          subst result
          have old := selected_shape_is_allocated encoding state.machine object well.machine
          have prior := old location (ArrayScopes.get_at_returns_member _ _ _ previous)
          constructor
          · apply setting_bounded_shape_preserves_allocation
            · exact allocation_preserves_all_array_roots state.machine value well.machine
            · exact ArrayScopes.replacement_keeps_allocation _ _ _ _
                (shape_bound_monotone _ _ _ (Nat.le_succ _) old) (Nat.lt_succ_self _)
          · exact well.legacyEmpty
          · intro frame member
            simp only [List.mem_cons] at member
            rcases member with equal | member
            · subst frame; exact Nat.lt_succ_of_lt prior
            · exact frame_bound_monotone _ _ frame (Nat.le_succ _) (well.pending frame member)

theorem restoring_frame_keeps_heap_supply_and_legacy (encoding : MixedPaths.Encoding) (frame : Frame)
    (machine result : MixedPaths.Machine) (restored : restoreFrame encoding frame machine = some result) :
    result.core.state.heap = machine.core.state.heap ∧ result.core.next = machine.core.next ∧
      result.core.state.scope.frames = machine.core.state.scope.frames := by
  cases frame with
  | hash key saved => simp [restoreFrame] at restored; subst result; exact ⟨rfl, rfl, rfl⟩
  | array object selector previous =>
      cases outcome : ArrayLocal.restore { selector, previous } (shape encoding machine object) with
      | none => simp [restoreFrame, outcome] at restored
      | some cells => simp [restoreFrame, outcome] at restored; subst result; exact ⟨rfl, rfl, rfl⟩

theorem restoring_frame_preserves_allocation (encoding : MixedPaths.Encoding) (frame : Frame)
    (machine result : MixedPaths.Machine) (well : MixedPaths.WellFormed machine)
    (bound : FrameBound machine.core.next frame) (restored : restoreFrame encoding frame machine = some result) :
    MixedPaths.WellFormed result := by
  cases frame with
  | hash key saved =>
      simp [restoreFrame] at restored
      subst result
      constructor
      · constructor
        · exact well.core.base
        · cases saved with
          | none => exact HashAllocation.erase_preserves_view_bound _ _ _ well.core.view
          | some value => exact HashAllocation.put_preserves_view_bound _ _ _ _ well.core.view bound
        · exact well.core.saved
        · exact well.core.captured
      · exact well.base
      · exact well.views
  | array object selector previous =>
      cases index : ArrayLocal.resolveIndex selector (shape encoding machine object).length with
      | none => simp [restoreFrame, ArrayLocal.restore, index] at restored
      | some position =>
          simp [restoreFrame, ArrayLocal.restore, index] at restored
          subst result
          exact setting_bounded_shape_preserves_allocation encoding machine object _ well
            (ArrayScopes.replacement_keeps_allocation _ _ _ _
              (selected_shape_is_allocated encoding machine object well) bound)

theorem unwind_step_preserves_allocation (encoding : MixedPaths.Encoding) (state : State)
    (well : WellFormed state) : WellFormed (unwindStep encoding state) := by
  cases blocked : state.blocked with
  | true => simpa [unwindStep, blocked] using well
  | false =>
      cases pending : state.pending with
      | nil => simpa [unwindStep, blocked, pending] using well
      | cons frame rest =>
          cases restored : restoreFrame encoding frame state.machine with
          | none =>
              simp only [unwindStep, blocked, Bool.false_eq_true, ite_false, pending, restored]
              exact ⟨well.machine, well.legacyEmpty, fun older member =>
                well.pending older (by rw [pending]; exact member)⟩
          | some machine =>
              have kept := restoring_frame_keeps_heap_supply_and_legacy encoding frame state.machine machine restored
              simp only [unwindStep, blocked, Bool.false_eq_true, ite_false, pending, restored]
              constructor
              · exact restoring_frame_preserves_allocation encoding frame state.machine machine well.machine
                  (well.pending frame (by simp [pending])) restored
              · exact kept.2.2.trans well.legacyEmpty
              · intro older member
                rw [kept.2.1]
                exact well.pending older (by rw [pending]; exact List.mem_cons_of_mem _ member)

theorem finite_unwind_preserves_allocation (encoding : MixedPaths.Encoding) (fuel : Nat)
    (state : State) (well : WellFormed state) : WellFormed (unwind fuel encoding state) := by
  induction fuel generalizing state with
  | zero => exact well
  | succ fuel ih => exact ih _ (unwind_step_preserves_allocation encoding state well)

theorem unwind_step_keeps_current_heap_and_supply (encoding : MixedPaths.Encoding) (state : State) :
    (unwindStep encoding state).machine.core.state.heap = state.machine.core.state.heap ∧
      (unwindStep encoding state).machine.core.next = state.machine.core.next := by
  cases blocked : state.blocked with
  | true => simp [unwindStep, blocked]
  | false =>
      cases pending : state.pending with
      | nil => simp [unwindStep, blocked, pending]
      | cons frame rest =>
          cases restored : restoreFrame encoding frame state.machine with
          | none => simp [unwindStep, blocked, pending, restored]
          | some machine =>
              simpa [unwindStep, blocked, pending, restored] using
                (restoring_frame_keeps_heap_supply_and_legacy encoding frame state.machine machine restored).imp_right
                  (fun kept => kept.1)

theorem finite_unwind_keeps_current_heap_and_supply (encoding : MixedPaths.Encoding) (fuel : Nat) (state : State) :
    (unwind fuel encoding state).machine.core.state.heap = state.machine.core.state.heap ∧
      (unwind fuel encoding state).machine.core.next = state.machine.core.next := by
  induction fuel generalizing state with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
      have later := ih (unwindStep encoding state)
      have first := unwind_step_keeps_current_heap_and_supply encoding state
      exact ⟨later.1.trans first.1, later.2.trans first.2⟩

/-- Actual successful restorations append exactly the popped heterogeneous
frame. Unsupported restoration preserves both the trace and pending stack. -/
theorem unwind_step_preserves_frame_history (encoding : MixedPaths.Encoding) (state : State) :
    (unwindStep encoding state).restored ++ (unwindStep encoding state).pending = state.restored ++ state.pending := by
  cases blocked : state.blocked with
  | true => simp [unwindStep, blocked]
  | false =>
      cases pending : state.pending with
      | nil => simp [unwindStep, blocked, pending]
      | cons frame rest =>
          cases result : restoreFrame encoding frame state.machine <;>
            simp [unwindStep, blocked, pending, result, List.append_assoc]

theorem finite_unwind_preserves_frame_history (encoding : MixedPaths.Encoding) (fuel : Nat) (state : State) :
    (unwind fuel encoding state).restored ++ (unwind fuel encoding state).pending = state.restored ++ state.pending := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih => exact (ih _).trans (unwind_step_preserves_frame_history encoding state)

theorem unwind_step_extends_actual_trace (encoding : MixedPaths.Encoding) (state : State) :
    ∃ completed, (unwindStep encoding state).restored = state.restored ++ completed := by
  cases blocked : state.blocked with
  | true => exact ⟨[], by simp [unwindStep, blocked]⟩
  | false =>
      cases pending : state.pending with
      | nil => exact ⟨[], by simp [unwindStep, blocked, pending]⟩
      | cons frame rest =>
          cases result : restoreFrame encoding frame state.machine with
          | none => exact ⟨[], by simp [unwindStep, blocked, pending, result]⟩
          | some machine => exact ⟨[frame], by simp [unwindStep, blocked, pending, result]⟩

theorem finite_unwind_extends_actual_trace (encoding : MixedPaths.Encoding) (fuel : Nat) (state : State) :
    ∃ completed, (unwind fuel encoding state).restored = state.restored ++ completed := by
  induction fuel generalizing state with
  | zero => exact ⟨[], by simp [unwind]⟩
  | succ fuel ih =>
      obtain ⟨later, remaining⟩ := ih (unwindStep encoding state)
      obtain ⟨first, step⟩ := unwind_step_extends_actual_trace encoding state
      exact ⟨first ++ later, by rw [unwind, remaining, step, List.append_assoc]⟩

theorem partial_unwind_splits_actual_prefix_and_pending_suffix (encoding : MixedPaths.Encoding)
    (fuel : Nat) (state : State) :
    ∃ completed, (unwind fuel encoding state).restored = state.restored ++ completed ∧
      state.pending = completed ++ (unwind fuel encoding state).pending := by
  obtain ⟨completed, trace⟩ := finite_unwind_extends_actual_trace encoding fuel state
  have history := finite_unwind_preserves_frame_history encoding fuel state
  rw [trace, List.append_assoc] at history
  exact ⟨completed, trace, (List.append_cancel_left history).symm⟩

theorem completed_unwind_has_actual_lifo_history (encoding : MixedPaths.Encoding) (fuel : Nat) (state : State)
    (initial : state.restored = []) (terminal : (unwind fuel encoding state).pending = []) :
    (unwind fuel encoding state).restored = state.pending := by
  simpa [initial, terminal] using finite_unwind_preserves_frame_history encoding fuel state

theorem unwind_step_preserves_exit_reason (encoding : MixedPaths.Encoding) (state : State) :
    (unwindStep encoding state).reason = state.reason := by
  cases blocked : state.blocked <;> simp [unwindStep, blocked]
  cases pending : state.pending with
  | nil => simp
  | cons frame rest => cases result : restoreFrame encoding frame state.machine <;> simp [result]

theorem finite_unwind_preserves_exit_reason (encoding : MixedPaths.Encoding) (fuel : Nat) (state : State) :
    (unwind fuel encoding state).reason = state.reason := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih => exact (ih _).trans (unwind_step_preserves_exit_reason encoding state)

/-- Unsupported restoration is absorbing: later ticks cannot retry it or skip
the failed frame. This is a model boundary, not a Perl exception claim. -/
theorem blocked_unwind_keeps_entire_state (encoding : MixedPaths.Encoding) (fuel : Nat) (state : State)
    (blocked : state.blocked = true) : unwind fuel encoding state = state := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simpa [unwind, unwindStep, blocked] using ih

theorem unwind_has_pending_suffix_or_is_blocked (encoding : MixedPaths.Encoding) (fuel : Nat) (state : State) :
    (unwind fuel encoding state).blocked = true ∨
      (unwind fuel encoding state).pending = state.pending.drop fuel := by
  induction fuel generalizing state with
  | zero => exact .inr rfl
  | succ fuel ih =>
      cases blocked : state.blocked with
      | true => exact .inl (by rw [blocked_unwind_keeps_entire_state encoding _ state blocked]; exact blocked)
      | false =>
          cases pending : state.pending with
          | nil =>
              obtain stopped | remaining := ih state
              · exact .inl (by simpa [unwind, unwindStep, blocked, pending] using stopped)
              · exact .inr (by simpa [unwind, unwindStep, blocked, pending] using remaining)
          | cons frame rest =>
              cases restored : restoreFrame encoding frame state.machine with
              | none =>
                  exact .inl (by
                    simp only [unwind, unwindStep, blocked, Bool.false_eq_true, ite_false, pending, restored]
                    rw [blocked_unwind_keeps_entire_state encoding fuel _ rfl])
              | some machine =>
                  obtain stopped | remaining := ih { state with
                    machine, pending := rest, restored := state.restored ++ [frame] }
                  · exact .inl (by simpa [unwind, unwindStep, blocked, pending, restored] using stopped)
                  · exact .inr (by simpa [unwind, unwindStep, blocked, pending, restored] using remaining)

def unwindTo (depth : Nat) (encoding : MixedPaths.Encoding) (state : State) : State :=
  unwind (state.pending.length - depth) encoding state

/-- A modeled catch boundary retains the still-active outer frames. Delivery
and source catch elaboration are separate from this checked depth operation. -/
theorem successful_unwind_to_depth_keeps_outer_frames (depth : Nat) (encoding : MixedPaths.Encoding)
    (state : State) (within : depth ≤ state.pending.length)
    (supported : (unwindTo depth encoding state).blocked = false) :
    (unwindTo depth encoding state).pending = state.pending.drop (state.pending.length - depth) ∧
      (unwindTo depth encoding state).pending.length = depth := by
  obtain stopped | remaining := unwind_has_pending_suffix_or_is_blocked encoding (state.pending.length - depth) state
  · change (unwind (state.pending.length - depth) encoding state).blocked = false at supported
    rw [supported] at stopped
    contradiction
  · refine ⟨remaining, ?_⟩
    change (unwind (state.pending.length - depth) encoding state).pending.length = depth
    rw [remaining, List.length_drop]
    omega

structure Scheduled where
  work : State
  paused : Bool := false

def act (encoding : MixedPaths.Encoding) (action : Callbacks.Action) (scheduled : Scheduled) : Scheduled :=
  match action with
  | .pause => { scheduled with paused := true }
  | .resume => { scheduled with paused := false }
  | .tick => if scheduled.paused then scheduled else { scheduled with work := unwindStep encoding scheduled.work }

def actions : List Callbacks.Action → MixedPaths.Encoding → Scheduled → Scheduled
  | [], _, scheduled => scheduled
  | action :: rest, encoding, scheduled => actions rest encoding (act encoding action scheduled)

theorem suspension_preserves_actual_unwind (encoding : MixedPaths.Encoding)
    (schedule : List Callbacks.Action) (scheduled : Scheduled) :
    (actions schedule encoding scheduled).work =
      unwind (Callbacks.activeTicks schedule scheduled.paused) encoding scheduled.work := by
  induction schedule generalizing scheduled with
  | nil => rfl
  | cons action rest ih =>
      cases action with
      | pause => simpa [actions, act, Callbacks.activeTicks] using ih { scheduled with paused := true }
      | resume => simpa [actions, act, Callbacks.activeTicks] using ih { scheduled with paused := false }
      | tick =>
          cases paused : scheduled.paused with
          | true => simpa [actions, act, Callbacks.activeTicks, paused] using ih scheduled
          | false =>
              simpa [actions, act, Callbacks.activeTicks, paused, Nat.one_add, unwind] using
                ih { scheduled with work := unwindStep encoding scheduled.work }

theorem suspended_completed_unwind_has_actual_lifo_history (encoding : MixedPaths.Encoding)
    (schedule : List Callbacks.Action) (state : State) (initial : state.restored = [])
    (terminal : (actions schedule encoding { work := state }).work.pending = []) :
    (actions schedule encoding { work := state }).work.restored = state.pending := by
  have erased := suspension_preserves_actual_unwind encoding schedule { work := state }
  rw [erased] at terminal ⊢
  exact completed_unwind_has_actual_lifo_history encoding _ state initial terminal

theorem suspended_unwind_preserves_allocation (encoding : MixedPaths.Encoding)
    (schedule : List Callbacks.Action) (state : State) (well : WellFormed state) :
    WellFormed (actions schedule encoding { work := state }).work := by
  rw [suspension_preserves_actual_unwind]
  exact finite_unwind_preserves_allocation encoding _ state well

end PerlLocal.UnifiedScopes
