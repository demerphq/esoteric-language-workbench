import PerlLocal.Lifetime

/-! Weak values retain generation-tagged handles while buried in local frames.
Observation after retirement refines eager clearing without a frame walk.
Object retirement is justified only by the bounded direct-owner operations;
no global async object-owner invariant or writable saved-cell alias is implied. -/
namespace PerlLocal.WeakSlots

structure Handle where
  index : Nat
  generation : Nat
  deriving DecidableEq, Repr

inductive Value where
  | undef
  | text (value : String)
  | strong (handle : Handle)
  | weak (handle : Handle)
  deriving DecidableEq, Repr

inductive Observed where
  | undef
  | text (value : String)
  | object (handle : Handle) (weak : Bool)
  deriving DecidableEq, Repr

abbrev Registry := Handle → Bool

def observe (registry : Registry) : Value → Observed
  | .undef => .undef
  | .text value => .text value
  | .strong handle => .object handle false
  | .weak handle => if registry handle then .object handle true else .undef

def retire (registry : Registry) (handle : Handle) : Registry :=
  fun query => if query = handle then false else registry query

def publish (registry : Registry) (handle : Handle) : Registry :=
  fun query => if query = handle then true else registry query

def clearWeak (dying : Handle) : Observed → Observed
  | .object handle true => if handle = dying then .undef else .object handle true
  | value => value

def copyValue (registry : Registry) : Value → Value
  | .weak handle => if registry handle then .strong handle else .undef
  | value => value

theorem retirement_observation_refines_eager_clear (registry : Registry) (dying : Handle) (value : Value) :
    observe (retire registry dying) value = clearWeak dying (observe registry value) := by
  cases value with
  | undef => rfl
  | text value => rfl
  | strong handle => rfl
  | weak handle =>
      by_cases same : handle = dying
      · subst handle; cases live : registry dying <;> simp [observe, retire, clearWeak, live]
      · cases live : registry handle <;> simp [observe, retire, clearWeak, live, same]

theorem retirement_refines_clearing_arbitrarily_many_slots (registry : Registry) (dying : Handle) (slots : List Value) :
    slots.map (observe (retire registry dying)) = (slots.map (observe registry)).map (clearWeak dying) := by
  induction slots with
  | nil => rfl
  | cons value rest ih => simp only [List.map_cons, retirement_observation_refines_eager_clear, ih]

theorem unrelated_generation_is_unchanged (registry : Registry) (dying other : Handle) (distinct : other ≠ dying) :
    observe (retire registry dying) (.weak other) = observe registry (.weak other) := by
  simp only [observe, retire, ite_eq_right distinct]

theorem publishing_a_new_generation_cannot_revive_old_weak (registry : Registry) (old fresh : Handle)
    (distinct : old ≠ fresh) : observe (publish (retire registry old) fresh) (.weak old) = .undef := by
  simp only [observe, publish, retire, ite_eq_right distinct, Bool.false_eq_true, ↓reduceIte]

theorem reusing_index_with_different_generation_is_distinct (index old fresh : Nat) (changed : old ≠ fresh) :
    ({ index, generation := old } : Handle) ≠ { index, generation := fresh } := by
  intro same
  exact changed (congrArg Handle.generation same)

theorem copying_live_weak_creates_strong_value (registry : Registry) (handle : Handle) (live : registry handle = true) :
    copyValue registry (.weak handle) = .strong handle := by simp only [copyValue, live, ↓reduceIte]

theorem copying_expired_weak_creates_undef (registry : Registry) (handle : Handle) (expired : registry handle = false) :
    copyValue registry (.weak handle) = .undef := by simp only [copyValue, expired, Bool.false_eq_true, ↓reduceIte]

inductive Event where
  | output (value : String)
  | destroy (handle : Handle) (visible : Observed)
  deriving DecidableEq, Repr

structure State where
  registry : Registry
  slot : Value
  saved : List Value := []
  owners : List Value := []
  events : List Event := []

def owns (handle : Handle) : Value → Nat
  | .strong value => if value = handle then 1 else 0
  | _ => 0

def count (handle : Handle) : List Value → Nat
  | [] => 0
  | value :: rest => owns handle value + count handle rest

def strongCount (state : State) (handle : Handle) : Nat := count handle (state.slot :: (state.saved ++ state.owners))

/-- Destructor observation sees the restored weak slot while its generation
is still visible. Retirement then invalidates observations, not raw frame tags. -/
def release (old : Value) (state : State) : State := match old with
  | .strong handle => if strongCount state handle = 0 then {
      state with registry := retire state.registry handle, events := state.events ++ [.destroy handle (observe state.registry state.slot)] }
    else state
  | _ => state

def enterLocal (value : Value) (state : State) : State :=
  { state with slot := value, saved := state.slot :: state.saved }

def leaveLocal (state : State) : Option State := match state.saved with
  | [] => none
  | old :: rest => some (release state.slot { state with slot := old, saved := rest })

def dropOwner (state : State) : Option State := match state.owners with
  | [] => none
  | old :: rest => some (release old { state with owners := rest })

def emit (value : String) (state : State) : State := { state with events := state.events ++ [.output value] }

theorem saved_weak_value_is_transferred_without_strengthening (state : State) (handle : Handle) (value : Value)
    (weak : state.slot = .weak handle) :
    (enterLocal value state).saved = .weak handle :: state.saved ∧
    (enterLocal value state).events = state.events := by exact ⟨by rw [enterLocal, weak], rfl⟩

theorem saved_weak_owner_contribution_is_zero (handle target : Handle) : owns target (.weak handle) = 0 := rfl

theorem entry_preserves_existing_weak_tag (state : State) (value : Value) :
    (enterLocal value state).saved.head? = some state.slot := rfl

theorem exit_observes_live_saved_weak_before_last_release (state : State) (handle : Handle) (rest : List Value)
    (saved : state.saved = .weak handle :: rest) (temporary : state.slot = .strong handle)
    (live : state.registry handle = true) (lastOwner : strongCount { state with slot := .weak handle, saved := rest } handle = 0) :
    leaveLocal state = some { state with slot := .weak handle, saved := rest, registry := retire state.registry handle, events := state.events ++ [.destroy handle (.object handle true)] } := by
  simp only [leaveLocal, saved, release, temporary, lastOwner, observe, live, ↓reduceIte]

/-- Retiring a generation changes no raw slot/frame/owner payload. The liveness
registry is the only semantic location changed apart from the event log. -/
theorem release_keeps_raw_frames_and_slots (state : State) (old : Value) :
    (release old state).slot = state.slot ∧ (release old state).saved = state.saved ∧
      (release old state).owners = state.owners := by
  cases old with
  | undef => exact ⟨rfl, rfl, rfl⟩
  | text value => exact ⟨rfl, rfl, rfl⟩
  | weak handle => exact ⟨rfl, rfl, rfl⟩
  | strong handle => simp only [release]; split <;> exact ⟨rfl, rfl, rfl⟩

structure World where
  registry : Registry
  frames : Nat → List Value
  selected : Nat := 0

def retireWorld (handle : Handle) (world : World) : World := { world with registry := retire world.registry handle }
def select (task : Nat) (world : World) : World := { world with selected := task }

theorem retirement_keeps_every_task_frame (world : World) (handle : Handle) (task : Nat) :
    (retireWorld handle world).frames task = world.frames task := rfl

theorem retirement_changes_only_observation_of_dead_weaks (world : World) (handle : Handle) (task : Nat) :
    ((retireWorld handle world).frames task).map (observe (retireWorld handle world).registry) =
      ((world.frames task).map (observe world.registry)).map (clearWeak handle) :=
  retirement_refines_clearing_arbitrarily_many_slots world.registry handle (world.frames task)

theorem selection_changes_no_weak_liveness_or_raw_frame (world : World) (task peer : Nat) :
    (select task world).registry = world.registry ∧ (select task world).frames peer = world.frames peer := by exact ⟨rfl, rfl⟩

/-- Count-only bridge for the preceding strong-value ledger. This does not
claim full transition/refcount equivalence for weak observers or aliases. -/
def embedStrong : Lifetime.Value → Value
  | .text value => .text value
  | .object identity => .strong { index := identity, generation := 0 }

theorem embedded_value_keeps_its_owner_count (value : Lifetime.Value) (identity : Nat) :
    owns { index := identity, generation := 0 } (embedStrong value) = Lifetime.owns identity value := by
  cases value with
  | text value => rfl
  | object object => simp [embedStrong, owns, Lifetime.owns]

theorem embedded_owner_list_preserves_multiplicity (values : List Lifetime.Value) (identity : Nat) :
    count { index := identity, generation := 0 } (values.map embedStrong) = Lifetime.count identity values := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp only [List.map_cons, count, Lifetime.count, embedded_value_keeps_its_owner_count, ih]

end PerlLocal.WeakSlots
