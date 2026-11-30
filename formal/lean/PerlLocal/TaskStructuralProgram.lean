import PerlLocal.TaskStructuralPublication

/-! Finite quiescent task interleavings derive their invariant from an initial
pool. Admission checks guest publication support, never cleanup success. -/
namespace PerlLocal.TaskStructuralProgram
open TaskStructuralViews TaskStructuralCleanup TaskStructuralPublication StructuralArrayLifetime

inductive Action where
  | guest (command : TaskStructuralViews.Command)
  | select (who : Fin 2)

def execute (cfg : Config) : Action → Pool → Option Pool
  | .guest command,pool => TaskStructuralViews.executeAndDrain cfg command pool
  | .select who,pool => TaskStructuralViews.select who pool

def run (cfg : Config) : List Action → Pool → Option Pool
  | [],pool => some pool
  | action :: rest,pool => (execute cfg action pool).bind (run cfg rest)

/-- Actual publication support may depend on current shape and occupancy.
No driver success, endpoint validity or heap snapshot is an admission premise. -/
def Admitted (cfg : Config) : List Action → Pool → Prop
  | [],_ => True
  | .guest command :: rest,pool =>
      (∃ published, publish cfg command pool = some published) ∧
      Admitted cfg rest ((execute cfg (.guest command) pool).getD pool)
  | .select who :: rest,pool => Admitted cfg rest ((execute cfg (.select who) pool).getD pool)

theorem admitted_finite_interleaving_is_total_and_preserves_full_pool_readiness
    (cfg : Config) (actions : List Action) (before : Pool) (valid : ReadyPool cfg before)
    (quiet : (focus before).context.releases = [])
    (defaultCode : cfg.callback = [.observe,.clear,.finish]) (admitted : Admitted cfg actions before) :
    ∃ after, run cfg actions before = some after ∧ ReadyPool cfg after ∧
      (focus after).context.releases = [] ∧ Owned cfg after := by
  induction actions generalizing before with
  | nil =>
      exact ⟨before,rfl,valid,quiet,
        (global_ownership_is_focused_ownership_with_actual_peer_occurrences cfg before).mpr valid.focused.ownership⟩
  | cons action rest ih =>
      have nextExists : ∃ next, execute cfg action before = some next ∧ ReadyPool cfg next ∧
          (focus next).context.releases = [] ∧ Admitted cfg rest next := by
        cases action with
        | guest command =>
            obtain ⟨⟨published,publication⟩,suffix⟩ := admitted
            obtain ⟨next,executed,ready,empty,_⟩ :=
              successful_guest_publication_has_total_protected_pool_cleanup cfg command before published valid defaultCode publication
            change execute cfg (.guest command) before = some next at executed
            change Admitted cfg rest ((execute cfg (.guest command) before).getD before) at suffix
            rw [executed] at suffix
            exact ⟨next,executed,ready,empty,suffix⟩
        | select who =>
            obtain ⟨next,switched,ready,empty,_⟩ :=
              admitted_quiescent_switch_is_total_and_preserves_full_pool_readiness cfg who before valid quiet
            change execute cfg (.select who) before = some next at switched
            change Admitted cfg rest ((execute cfg (.select who) before).getD before) at admitted
            rw [switched] at admitted
            exact ⟨next,switched,ready,empty,admitted⟩
      obtain ⟨next,executed,ready,empty,suffix⟩ := nextExists
      obtain ⟨after,restExecuted,post,afterQuiet,owned⟩ := ih next ready empty suffix
      refine ⟨after,?_,post,afterQuiet,owned⟩
      simp only [run,executed,Option.bind_some]
      exact restExecuted

end PerlLocal.TaskStructuralProgram
