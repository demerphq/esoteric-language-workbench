import Std

/-! Continuation selection is independent of the *kind* and size of view.
This does not assert that every Perl localizer has already been virtualized.
The pool retains all live continuations; switching does not destroy them. -/

namespace PerlLocal.Switching

structure Continuation (View Cleanup Code : Type) where
  view : View
  cleanup : List Cleanup
  code : Code

structure Machine (View Cleanup Code Event : Type) where
  pool : Nat → Continuation View Cleanup Code
  selected : Nat
  providerEvents : List Event

def select (id : Nat) (machine : Machine View Cleanup Code Event) :
    Machine View Cleanup Code Event := { machine with selected := id }

def switches : List Nat → Machine View Cleanup Code Event → Machine View Cleanup Code Event
  | [], machine => machine
  | id :: rest, machine => switches rest (select id machine)

/-- Cost in a handle-based RAM model: one selector write per switch.
Pool access, localizer work, OS scheduling and GC are separate operations. -/
def switchWork : List Nat → Nat
  | [] => 0
  | _ :: rest => 1 + switchWork rest

theorem selection_keeps_all_views (machine : Machine View Cleanup Code Event) (id other : Nat) :
    ((select id machine).pool other).view = (machine.pool other).view := rfl

theorem selection_keeps_pending_cleanups (machine : Machine View Cleanup Code Event)
    (id other : Nat) :
    ((select id machine).pool other).cleanup = (machine.pool other).cleanup := rfl

theorem selection_runs_no_provider_callbacks (machine : Machine View Cleanup Code Event) (id : Nat) :
    (select id machine).providerEvents = machine.providerEvents := rfl

theorem arbitrary_switches_preserve_continuations
    (ids : List Nat) (machine : Machine View Cleanup Code Event) :
    (switches ids machine).pool = machine.pool := by
  induction ids generalizing machine with
  | nil => rfl
  | cons id rest ih => simpa [switches, select] using ih (select id machine)

theorem arbitrary_switches_run_no_callbacks
    (ids : List Nat) (machine : Machine View Cleanup Code Event) :
    (switches ids machine).providerEvents = machine.providerEvents := by
  induction ids generalizing machine with
  | nil => rfl
  | cons id rest ih => simpa [switches, select] using ih (select id machine)

theorem switch_work_independent_of_view_size (ids : List Nat) :
    switchWork ids = ids.length := by
  induction ids with
  | nil => rfl
  | cons id rest ih => simp [switchWork, ih, Nat.add_comm]

end PerlLocal.Switching
