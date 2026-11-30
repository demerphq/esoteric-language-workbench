import PerlLocal.ReferentDispatch

/-! Operational compatibility with the existing actual singleton dispatcher.
The keyed table need not have the same representation in a later target pool. -/
namespace PerlLocal.ReferentDispatchSingleton
open MixedLifetimeFinalization

def dispatch (cfg : MixedLifetime.Config) (value : WeakSlots.Value) (runtime : Runtime size) : Option (Runtime size) := do
  let result ← ReferentDispatch.release TargetLifetime.encoding
    (fun handle => if handle = cfg.target then some () else none) (fun _ => runtime.active.isSome) value runtime.memory.objects
  let updated := { runtime with memory := { runtime.memory with objects := result.objects } }
  match result.action with
  | .begin _ => beginEpisode cfg updated
  | _ => some updated

theorem the_keyed_singleton_adapter_is_the_existing_actual_dispatcher
    (cfg : MixedLifetime.Config) (value : WeakSlots.Value) (runtime : Runtime size) :
    dispatch cfg value runtime = MixedLifetimeFinalization.dispatch cfg value runtime := by
  cases value with
  | undef | text _ | weak _ => rfl
  | strong handle =>
      by_cases same : handle = cfg.target
      · simp only [dispatch,ReferentDispatch.release,MixedLifetimeFinalization.dispatch,same,↓reduceIte,Bind.bind,Option.bind_some]
        cases released : OwnershipCounters.release TargetLifetime.encoding runtime.memory.objects () with
        | none => simp only [released,Option.bind_none]
        | some pair =>
            rcases pair with ⟨counter,last⟩
            cases last <;> cases active : runtime.active.isSome <;>
              simp only [released,Option.bind_some,active,Bool.false_eq_true,↓reduceIte]
      · simp only [dispatch,ReferentDispatch.release,MixedLifetimeFinalization.dispatch,same,↓reduceIte,Bind.bind,Option.bind_none]

/-- Actual scalar detachment is shared unchanged; the compatibility equation
covers missing/invalid failures as well as nonfinal, suppression and begin. -/
def dropCell (cfg : MixedLifetime.Config) (cell : Nat) (runtime : Runtime size) : Option (Runtime size) := do
  let (memory,old) ← MixedLifetime.detach cfg cell runtime.memory
  let updated := { runtime with memory }
  match old with
  | none => some updated
  | some value => dispatch cfg value updated

theorem the_singleton_drop_adapter_commutes_with_actual_scalar_detachment
    (cfg : MixedLifetime.Config) (cell : Nat) (runtime : Runtime size) :
    dropCell cfg cell runtime = MixedLifetimeFinalization.dropCell cfg cell runtime := by
  simp only [dropCell,MixedLifetimeFinalization.dropCell,the_keyed_singleton_adapter_is_the_existing_actual_dispatcher]
  rfl

end PerlLocal.ReferentDispatchSingleton
