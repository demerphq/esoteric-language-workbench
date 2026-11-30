import PerlLocal.MixedLifetimeFinalization

/-! A keyed referent-owner decrement and per-target episode decision. Scalar
detachment supplies the actual removed value; this kernel creates no extra
payload owner and does not allocate a callback argument by itself. -/
namespace PerlLocal.ReferentDispatch

inductive Action (Key : Type) where
  | keep
  | suppressed (target : Key)
  | begin (target : Key)

structure Result (Key : Type) where
  objects : OwnershipCounters.Table
  action : Action Key

/-- Resolve the complete strong handle, decrement its counter and consult only
that resolved target's guard. Other active targets cannot suppress this one. -/
def release (encoding : OwnershipCounters.Encoding Key) (resolve : WeakSlots.Handle → Option Key)
    (active : Key → Bool) (value : WeakSlots.Value) (objects : OwnershipCounters.Table) : Option (Result Key) :=
  match value with
  | .strong handle => do
      let target ← resolve handle
      let (objects,last) ← OwnershipCounters.release encoding objects target
      some { objects,action := if last then if active target then .suppressed target else .begin target else .keep }
  | _ => some { objects,action := .keep }

theorem unresolved_strong_handles_fail_before_any_result
    (encoding : OwnershipCounters.Encoding Key) (resolve : WeakSlots.Handle → Option Key)
    (active : Key → Bool) (objects : OwnershipCounters.Table) (handle : WeakSlots.Handle)
    (missing : resolve handle = none) : release encoding resolve active (.strong handle) objects = none := by
  simp only [release,missing,Bind.bind,Option.bind_none]

theorem a_resolved_last_owner_starts_only_its_own_inactive_episode
    (encoding : OwnershipCounters.Encoding Key) (resolve : WeakSlots.Handle → Option Key)
    (active : Key → Bool) (objects after : OwnershipCounters.Table) (handle : WeakSlots.Handle) (target : Key)
    (resolved : resolve handle = some target)
    (released : OwnershipCounters.release encoding objects target = some (after,true))
    (inactive : active target = false) :
    release encoding resolve active (.strong handle) objects = some { objects := after,action := .begin target } := by
  simp only [release,resolved,released,Bind.bind,Option.bind_some,inactive,Bool.false_eq_true,↓reduceIte]

theorem an_existing_episode_suppresses_only_its_own_automatic_redispatch
    (encoding : OwnershipCounters.Encoding Key) (resolve : WeakSlots.Handle → Option Key)
    (active : Key → Bool) (objects after : OwnershipCounters.Table) (handle : WeakSlots.Handle) (target : Key)
    (resolved : resolve handle = some target)
    (released : OwnershipCounters.release encoding objects target = some (after,true))
    (ongoing : active target = true) :
    release encoding resolve active (.strong handle) objects = some { objects := after,action := .suppressed target } := by
  simp only [release,resolved,released,Bind.bind,Option.bind_some,ongoing,↓reduceIte]

theorem successful_strong_dispatch_decrements_only_the_resolved_object [DecidableEq Key]
    (encoding : OwnershipCounters.Encoding Key) (resolve : WeakSlots.Handle → Option Key)
    (active : Key → Bool) (objects : OwnershipCounters.Table) (handle : WeakSlots.Handle) (target : Key)
    (result : Result Key) (resolved : resolve handle = some target)
    (completed : release encoding resolve active (.strong handle) objects = some result) :
    ∀ query, OwnershipCounters.get encoding result.objects query + (if query = target then 1 else 0) =
      OwnershipCounters.get encoding objects query := by
  simp only [release,resolved,Bind.bind,Option.bind_some,Option.bind_eq_some_iff] at completed
  obtain ⟨⟨counter,last⟩,released,completed⟩ := completed
  cases completed
  exact (OwnershipCounters.successful_release_decrements_exactly_one_count encoding objects counter target last released).2.1


theorem guards_for_other_targets_cannot_change_the_resolved_release
    (encoding : OwnershipCounters.Encoding Key) (resolve : WeakSlots.Handle → Option Key)
    (first second : Key → Bool) (objects : OwnershipCounters.Table) (handle : WeakSlots.Handle) (target : Key)
    (resolved : resolve handle = some target) (same : first target = second target) :
    release encoding resolve first (.strong handle) objects = release encoding resolve second (.strong handle) objects := by
  simp only [release,resolved,Bind.bind,Option.bind_some]
  cases released : OwnershipCounters.release encoding objects target with
  | none => rfl
  | some pair =>
      rcases pair with ⟨counter,last⟩
      simp only [Option.bind_some,same]

theorem a_nonfinal_owner_release_needs_no_callback_slot_or_guard_change
    (encoding : OwnershipCounters.Encoding Key) (resolve : WeakSlots.Handle → Option Key)
    (active : Key → Bool) (objects after : OwnershipCounters.Table) (handle : WeakSlots.Handle) (target : Key)
    (resolved : resolve handle = some target)
    (released : OwnershipCounters.release encoding objects target = some (after,false)) :
    release encoding resolve active (.strong handle) objects = some { objects := after,action := .keep } := by
  simp only [release,resolved,released,Bind.bind,Option.bind_some,Bool.false_eq_true,↓reduceIte]

end PerlLocal.ReferentDispatch
