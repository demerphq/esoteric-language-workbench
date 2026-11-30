import PerlLocal.StructuralArrayCleanupTotality

/-! Guest publication is distinct from queued cleanup. These kernels lift
actual ownership laws using source-derived metadata and role facts, never an
assumed endpoint layout. Unsupported source operations remain explicit. -/
namespace PerlLocal.StructuralArrayGuestPublication
open StructuralArrayLifetime StructuralArrayLifetimeLaws StructuralArrayExecutionInvariant
open MixedLifetimeFinalizationLaws MixedLifetimeCallbackDomain MixedLifetimeCallbackCursor

theorem unchanged_runtime_publication_preserves_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (before after : State size) (valid : Ready cfg before retained)
    (ownership : FramedOwnership cfg.child (retained ++ after.context.roots) after.runtime)
    (runtime : after.runtime = before.runtime) (object : after.context.object = before.context.object)
    (aliases : 0 < after.context.aliases)
    (frames : after.context.pending.all (fun frame => match frame with
      | .array target _ _ => decide (target = after.context.object) | .hash _ => false) = true)
    (observer : (match after.context.scalarObserver with
      | none => true | some cell => decide (cell < after.runtime.memory.cells.length)) = true) : Ready cfg after retained := by
  have counts : ∀ cell, OwnershipCounters.occurrences cell after.context.roots =
      OwnershipCounters.occurrences cell before.context.roots := by
    intro cell
    have old := valid.ownership.counted cell
    have next := ownership.counted cell
    rw [runtime] at next
    simp only [CounterRelease.occurrences_append] at old next
    omega
  have layout : AdmittedLayout cfg after := by
    refine ⟨?_,aliases,frames,?_,observer⟩
    · rw [object]; exact valid.layout.distinct
    · apply List.all_eq_true.mpr
      intro outer member
      have nonzero : OwnershipCounters.occurrences outer after.context.roots ≠ 0 := by
        intro zero
        exact (OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero member
      have positive : 0 < OwnershipCounters.occurrences outer before.context.roots := by rw [← counts]; omega
      have previous := OwnershipCounters.positive_occurrences_witness_membership outer before.context.roots positive
      have separated := List.all_eq_true.mp valid.layout.separated outer previous
      rw [runtime]
      exact separated
  refine ⟨ownership,?_,?_,?_,?_,?_,?_,?_,layout⟩
  all_goals rw [runtime]
  · exact valid.domain
  · exact valid.native
  · exact valid.alignment
  · exact valid.inactive
  · exact valid.registered
  · exact valid.history
  · exact valid.publication

theorem text_cell_publication_preserves_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (before after : State size) (text : String) (valid : Ready cfg before retained)
    (ownership : FramedOwnership cfg.child (retained ++ after.context.roots) after.runtime)
    (runtime : after.runtime = { before.runtime with memory := { before.runtime.memory with
      cells := before.runtime.memory.cells ++ [some (.text text)]
      holders := OwnershipCounters.acquire cfg.child.keys before.runtime.memory.holders before.runtime.memory.cells.length } })
    (object : after.context.object = before.context.object) (aliases : 0 < after.context.aliases)
    (frames : after.context.pending.all (fun frame => match frame with
      | .array target _ _ => decide (target = after.context.object) | .hash _ => false) = true)
    (observer : after.context.scalarObserver = before.context.scalarObserver) : Ready cfg after retained := by
  have sameRoots : MixedLifetimeFinalization.roots after.runtime = MixedLifetimeFinalization.roots before.runtime := by rw [runtime]; rfl
  have children : MixedLifetime.childCells after.runtime.memory = MixedLifetime.childCells before.runtime.memory := by rw [runtime]; rfl
  have counts : ∀ cell, OwnershipCounters.occurrences cell after.context.roots =
      OwnershipCounters.occurrences cell before.context.roots + if cell = before.runtime.memory.cells.length then 1 else 0 := by
    intro cell
    have old := valid.ownership.counted cell
    have next := ownership.counted cell
    simp only [CounterRelease.occurrences_append] at next
    rw [sameRoots,runtime,OwnershipCounters.acquiring_updates_exactly_one_count] at next
    simp only [CounterRelease.occurrences_append] at old
    omega
  have domain : Domain cfg.child after.runtime := by
    apply fresh_scalar_publication_preserves_the_supported_domain cfg.child before.runtime after.runtime (.text text) valid.domain
      (by rw [runtime]) rfl children
    · intro cell member
      rw [runtime] at member
      exact Or.inl member
    · intro cell member
      rw [runtime] at member
      exact Or.inl member
  have layout : AdmittedLayout cfg after := by
    refine ⟨?_,aliases,frames,?_,?_⟩
    · rw [object]; exact valid.layout.distinct
    · apply List.all_eq_true.mpr
      intro outer member
      apply List.all_eq_true.mpr
      intro child childMember
      rw [children] at childMember
      by_cases fresh : outer = before.runtime.memory.cells.length
      · subst outer
        have bounded := a_plain_child_is_inside_the_existing_arena cfg.child before.runtime valid.domain child childMember
        exact decide_eq_true (Nat.ne_of_gt bounded)
      · have nonzero : OwnershipCounters.occurrences outer after.context.roots ≠ 0 := by
          intro zero
          exact (OwnershipCounters.occurrences_zero_iff_absent _ _).mp zero member
        have positive : 0 < OwnershipCounters.occurrences outer before.context.roots := by
          have delta := counts outer
          simp only [fresh,↓reduceIte,Nat.add_zero] at delta
          omega
        have previous := OwnershipCounters.positive_occurrences_witness_membership outer before.context.roots positive
        exact List.all_eq_true.mp (List.all_eq_true.mp valid.layout.separated outer previous) child childMember
    · rw [observer]
      cases observed : before.context.scalarObserver with
      | none => rfl
      | some cell =>
          have bounded := valid.layout.observerBounded
          rw [observed] at bounded
          have old : cell < before.runtime.memory.cells.length := of_decide_eq_true bounded
          change decide (cell < after.runtime.memory.cells.length) = true
          rw [runtime,List.length_append,List.length_singleton]
          exact decide_eq_true (Nat.lt_succ_of_lt old)
  refine ⟨ownership,domain,?_,?_,?_,?_,?_,?_,layout⟩
  · rw [runtime]
    exact ⟨valid.native.depths,valid.native.targets,valid.native.views⟩
  · have aligned := valid.alignment
    simp only [Aligned,valid.inactive] at aligned
    simp only [Aligned,runtime,valid.inactive]
    exact aligned
  · rw [runtime]; exact valid.inactive
  · rw [runtime]; exact valid.registered
  · rw [runtime]; exact valid.history
  · rw [runtime]; exact valid.publication

theorem available_guest_state_has_no_pending_cleanup (state : State size) (ready : available state = true) :
    state.context.releases = [] := by
  simp only [available,Bool.and_eq_true] at ready
  exact List.isEmpty_iff.mp ready.1.2

theorem actual_text_push_publishes_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before after : State size)
    (text : String) (valid : Ready cfg before retained) (completed : push cfg text before = some after) : Ready cfg after retained := by
  have owned := actual_text_push_preserves_relative_ownership cfg before after text valid.ownership completed
  unfold push at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨memory,freshened,same⟩ := completed
    cases same
    rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication cfg.child before.runtime.memory memory (.text text) freshened] at owned ⊢
    refine text_cell_publication_preserves_ready cfg before _ text valid owned ?_ rfl valid.layout.retained valid.layout.frames rfl
    rfl
  · cases completed

theorem actual_text_local_entry_publishes_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before after : State size)
    (selector : ArrayLocal.Selector) (text : String) (valid : Ready cfg before retained)
    (completed : enter cfg selector text before = some after) : Ready cfg after retained := by
  have owned := actual_text_local_entry_preserves_relative_ownership cfg before after selector text valid.ownership completed
  unfold enter at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨index,_resolved,selected,_loaded,completed⟩ := completed
    cases selected with
    | none => cases completed
    | some previous =>
        simp only [Option.bind_eq_some_iff] at completed
        obtain ⟨value,_occupied,memory,freshened,same⟩ := completed
        cases same
        rw [MixedLifetimePreservation.fresh_cell_is_the_only_storage_publication cfg.child before.runtime.memory memory (.text text) freshened] at owned ⊢
        refine text_cell_publication_preserves_ready cfg before _ text valid owned ?_ rfl valid.layout.retained ?_ rfl
        · rfl
        · exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true rfl,valid.layout.frames⟩
  · cases completed

theorem actual_outer_alias_publishes_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before : State size)
    (valid : Ready cfg before retained) : Ready cfg (aliasOuter before) retained := by
  exact unchanged_runtime_publication_preserves_ready cfg before (aliasOuter before) valid
    (outer_aliases_preserve_relative_ownership cfg before valid.ownership) rfl rfl
    (Nat.zero_lt_succ _) valid.layout.frames valid.layout.observerBounded

theorem actual_scalar_observation_publishes_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before after : State size)
    (index : Nat) (valid : Ready cfg before retained) (completed : observeScalar index before = some after) : Ready cfg after retained := by
  unfold observeScalar at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨selected,_position,completed⟩ := completed
    cases selected with
    | none => cases completed
    | some cell =>
        simp only [Option.bind_eq_some_iff] at completed
        obtain ⟨value,loaded,same⟩ := completed
        cases same
        refine unchanged_runtime_publication_preserves_ready cfg before _ valid valid.ownership rfl rfl
          valid.layout.retained valid.layout.frames ?_
        exact decide_eq_true (CellOwners.occupied_location_is_within_table _ cell value loaded)
  · cases completed

theorem actual_shift_publishes_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before after : State size)
    (valid : Ready cfg before retained) (completed : shift cfg before = some after) : Ready cfg after retained := by
  unfold shift at completed
  split at completed
  · rename_i ready
    have empty := available_guest_state_has_no_pending_cleanup before ready
    cases cells : before.context.cells with
    | nil => simp only [cells] at completed; cases completed; exact valid
    | cons head tail =>
        simp only [cells] at completed
        cases completed
        have owned := a_published_head_removal_still_has_exact_relative_ownership cfg before head tail valid.ownership ready empty cells
        exact unchanged_runtime_publication_preserves_ready cfg before _ valid owned rfl rfl
          valid.layout.retained valid.layout.frames valid.layout.observerBounded
  · cases completed

theorem actual_pop_publishes_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before after : State size)
    (valid : Ready cfg before retained) (completed : pop cfg before = some after) : Ready cfg after retained := by
  have execution := completed
  unfold pop at completed
  split at completed
  · rename_i ready
    have owned := actual_pop_preserves_relative_ownership cfg before after valid.ownership ready
      (available_guest_state_has_no_pending_cleanup before ready) execution
    cases removed : removeLast before.context.cells with
    | none => simp only [removed] at completed; cases completed; exact valid
    | some pair =>
        obtain ⟨front,last⟩ := pair
        simp only [removed] at completed
        cases completed
        exact unchanged_runtime_publication_preserves_ready cfg before _ valid owned rfl rfl
          valid.layout.retained valid.layout.frames valid.layout.observerBounded
  · cases completed

theorem actual_prefix_splice_publishes_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before after : State size)
    (count : Nat) (valid : Ready cfg before retained) (completed : splicePrefix cfg count before = some after) : Ready cfg after retained := by
  have execution := completed
  unfold splicePrefix at completed
  split at completed
  · rename_i ready
    have owned := actual_prefix_splice_preserves_relative_ownership cfg count before after valid.ownership ready
      (available_guest_state_has_no_pending_cleanup before ready) execution
    cases completed
    exact unchanged_runtime_publication_preserves_ready cfg before _ valid owned rfl rfl
      valid.layout.retained valid.layout.frames valid.layout.observerBounded
  · cases completed

theorem actual_clear_publishes_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before after : State size)
    (valid : Ready cfg before retained) (completed : clear cfg before = some after) : Ready cfg after retained := by
  have execution := completed
  unfold clear at completed
  split at completed
  · rename_i ready
    have owned := actual_clear_preserves_relative_ownership cfg before after valid.ownership ready
      (available_guest_state_has_no_pending_cleanup before ready) execution
    cases completed
    exact unchanged_runtime_publication_preserves_ready cfg before _ valid owned rfl rfl
      valid.layout.retained valid.layout.frames valid.layout.observerBounded
  · cases completed

theorem actual_resolved_leave_publishes_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config) (before after : State size)
    (valid : Ready cfg before retained) (completed : leave cfg before = some after) : Ready cfg after retained := by
  have execution := completed
  unfold leave at completed
  split at completed
  · rename_i ready
    have empty := available_guest_state_has_no_pending_cleanup before ready
    cases stack : before.context.pending with
    | nil => simp only [stack] at completed; cases completed
    | cons frame rest =>
        cases frame with
        | hash previous => simp only [stack] at completed; cases completed
        | array target selector previous =>
            simp only [stack] at completed
            split at completed
            · rename_i correct
              simp only [Bind.bind,Option.bind_eq_some_iff] at completed
              obtain ⟨index,resolved,same⟩ := completed
              have matching : before.context.pending = .array before.context.object selector previous :: rest := by
                simpa only [correct] using stack
              have owned := actual_resolved_restoration_preserves_relative_ownership cfg before after selector previous index rest
                valid.ownership ready empty matching resolved execution
              have frames := valid.layout.frames
              rw [matching] at frames
              have remaining := ((Bool.and_eq_true _ _).mp frames).2
              cases same
              exact unchanged_runtime_publication_preserves_ready cfg before _ valid owned rfl rfl
                valid.layout.retained remaining valid.layout.observerBounded
            · cases completed
  · cases completed

/-- The admitted ordinary structural subset. Scalar capture/drop remains a
separate API; this command set does not imply general Perl lvalue coverage. -/
inductive Command where
  | localize (selector : ArrayLocal.Selector) (text : String)
  | push (text : String)
  | leave | shift | pop | splice (count : Nat) | clear | alias | observe (index : Nat)

def executeGuest (cfg : StructuralArrayLifetime.Config) (command : Command) (state : State size) : Option (State size) :=
  if available state then match command with
    | .localize selector text => enter cfg selector text state
    | .push text => push cfg text state
    | .leave => leave cfg state
    | .shift => shift cfg state
    | .pop => pop cfg state
    | .splice count => splicePrefix cfg count state
    | .clear => clear cfg state
    | .alias => some (aliasOuter state)
    | .observe index => observeScalar index state
  else none

theorem every_successful_guest_publication_preserves_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (command : Command) (before after : State size) (valid : Ready cfg before retained)
    (completed : executeGuest cfg command before = some after) : Ready cfg after retained := by
  unfold executeGuest at completed
  split at completed
  · cases command with
    | localize selector text => exact actual_text_local_entry_publishes_ready cfg before after selector text valid completed
    | push text => exact actual_text_push_publishes_ready cfg before after text valid completed
    | leave => exact actual_resolved_leave_publishes_ready cfg before after valid completed
    | shift => exact actual_shift_publishes_ready cfg before after valid completed
    | pop => exact actual_pop_publishes_ready cfg before after valid completed
    | splice count => exact actual_prefix_splice_publishes_ready cfg before after count valid completed
    | clear => exact actual_clear_publishes_ready cfg before after valid completed
    | alias => cases completed; exact actual_outer_alias_publishes_ready cfg before valid
    | observe index => exact actual_scalar_observation_publishes_ready cfg before after index valid completed
  · cases completed

def executeAndDrain (cfg : StructuralArrayLifetime.Config) (command : Command) (state : State size) : Option (State size) :=
  (executeGuest cfg command state).bind (finish cfg)

theorem successful_guest_publication_has_total_valid_cleanup {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (command : Command) (before published : State size) (valid : Ready cfg before retained)
    (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (publication : executeGuest cfg command before = some published) :
    ∃ after, executeAndDrain cfg command before = some after ∧ Ready cfg after retained ∧ after.context.releases = [] := by
  have ready := every_successful_guest_publication_preserves_ready cfg command before published valid publication
  obtain ⟨after,completed,post,empty⟩ := StructuralArrayCleanupTotality.actual_finish_is_total_from_admitted_ready cfg published ready defaultCode
  refine ⟨after,?_,post,empty⟩
  simp only [executeAndDrain,publication,Option.bind_some,completed]

def runGuestProgram (cfg : StructuralArrayLifetime.Config) : List Command → State size → Option (State size)
  | [],state => some state
  | command :: rest,state => (executeAndDrain cfg command state).bind (runGuestProgram cfg rest)

/-- Dynamic semantic admission checks only guest publication support. It does
not assume that finish succeeds; that fact is supplied by the drain theorem. -/
def AdmittedProgram (cfg : StructuralArrayLifetime.Config) : List Command → State size → Prop
  | [],_ => True
  | command :: rest,state => ∃ published, executeGuest cfg command state = some published ∧
      AdmittedProgram cfg rest ((finish cfg published).getD published)

theorem admitted_finite_guest_program_is_total_and_returns_ready {retained : List Nat} (cfg : StructuralArrayLifetime.Config)
    (commands : List Command) (before : State size) (valid : Ready cfg before retained)
    (quiet : before.context.releases = []) (defaultCode : cfg.callback = [.observe,.clear,.finish])
    (admitted : AdmittedProgram cfg commands before) :
    ∃ after, runGuestProgram cfg commands before = some after ∧ Ready cfg after retained ∧ after.context.releases = [] := by
  induction commands generalizing before with
  | nil => exact ⟨before,rfl,valid,quiet⟩
  | cons command rest ih =>
      obtain ⟨published,publication,restAdmitted⟩ := admitted
      have ready := every_successful_guest_publication_preserves_ready cfg command before published valid publication
      obtain ⟨next,finished,nextReady,nextQuiet⟩ := StructuralArrayCleanupTotality.actual_finish_is_total_from_admitted_ready cfg published ready defaultCode
      rw [finished] at restAdmitted
      obtain ⟨after,executed,afterReady,afterQuiet⟩ := ih next nextReady nextQuiet restAdmitted
      refine ⟨after,?_,afterReady,afterQuiet⟩
      simp only [runGuestProgram,executeAndDrain,publication,Option.bind_some,finished]
      exact executed

end PerlLocal.StructuralArrayGuestPublication
