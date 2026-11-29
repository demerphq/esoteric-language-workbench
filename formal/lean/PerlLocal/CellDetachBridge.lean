import PerlLocal.CounterRelease
import PerlLocal.HolderDetach

/-! Whole-result refinement of the existing scalar release kernel through the
shared detach-then-dispatch interface. Scalar destructor context remains in
CounterRelease; container callers can use their own referent finalizer. -/
namespace PerlLocal.CellDetachBridge

def release {size : Nat} (layout : CounterRelease.Layout) (task : Fin size)
    (cell : CellOwners.Loc) (state : CounterRelease.State size) : Option (CounterRelease.State size) :=
  (HolderDetach.release layout.holders state.holders cell state.pool.cells
    CellOwners.lookup (fun cells location => cells.set location none)).bind fun result =>
    let updated := { state with holders := result.holders, pool := { state.pool with cells := result.storage } }
    match result.detached with
    | none => some updated
    | some value => CounterRelease.releaseValue layout task value updated

theorem scalar_release_is_exactly_detach_then_dispatch {size : Nat}
    (layout : CounterRelease.Layout) (task : Fin size) (cell : CellOwners.Loc)
    (state : CounterRelease.State size) :
    release layout task cell state = CounterRelease.releaseCell layout task cell state := by
  unfold release HolderDetach.release CounterRelease.releaseCell
  cases released : OwnershipCounters.release layout.holders state.holders cell with
  | none => rfl
  | some pair =>
      rcases pair with ⟨holders, last⟩
      cases last with
      | false => rfl
      | true =>
          cases loaded : CellOwners.lookup state.pool.cells cell with
          | none => simp only [Bind.bind, Option.bind, ↓reduceIte, loaded, Option.map]
          | some value => simp only [Bind.bind, Option.bind, ↓reduceIte, loaded, Option.map]

end PerlLocal.CellDetachBridge
