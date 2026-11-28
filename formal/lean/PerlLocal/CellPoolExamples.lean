import PerlLocal.CellPool

namespace PerlLocal.CellPoolExamples
open WeakSlots (Handle Value Observed Event)
open CellPool
set_option maxRecDepth 16384

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal
local instance finEquality : BEq (Fin 2) := ⟨fun left right => decide (left = right)⟩

def a : Fin 2 := 0
def b : Fin 2 := 1
def object : Handle := { index := 0, generation := 1 }

def initial : Pool 2 where
  cells := [some (.text "base-a"), some (.text "base-b"), some .undef]
  registry := fun handle => if handle = object then true else false
  tasks := fun task => if task = a then { slot := 0 } else { slot := 1, captured := [2] }
  selected := a

def step (task : Fin 2) (action : CellOwners.Action) (pool : Pool 2) : Option (Pool 2) :=
  execute action (select task pool)

def capturedLocation (task : Fin 2) (index : Nat) (pool : Pool 2) : Option Nat := (pool.tasks task).captured[index]?

def readCapture (task : Fin 2) (index : Nat) (pool : Pool 2) : Option Observed := do
  let location ← capturedLocation task index pool
  return CellOwners.observeCell (snapshot pool task) location

/-- Resolve the sending task's current binding, rather than substituting the
expected fresh numeric cell ID in the receiving capture. -/
def shared : Option (Pool 2) := do
  let pool ← step a (.enter (.strong object)) initial
  let observer ← capturedLocation b 0 pool
  let .strong handle ← CellOwners.lookup pool.cells (pool.tasks a).slot | none
  let pool ← step b (.write observer (.weak handle)) pool
  shareCurrent a b (select b pool)

def copyLocation (valueOwner : Fin 2) (pool : Pool 2) : Option Nat :=
  if valueOwner = a then some (pool.tasks valueOwner).slot else capturedLocation valueOwner 0 pool

def suspended (valueOwner : Fin 2) : Option (Pool 2) := do
  let pool ← shared
  let location ← copyLocation valueOwner pool
  let pool ← step valueOwner (.copyValue location) pool
  step a .leave pool

def afterCellRelease (valueOwner : Fin 2) : Option (Pool 2) := do
  let pool ← suspended valueOwner
  step b .dropCapture pool

def final (valueOwner : Fin 2) : Option (Pool 2) := do
  let pool ← afterCellRelease valueOwner
  step valueOwner .dropExternal pool

def resumedWeakRead (pool : Pool 2) : Option Observed := readCapture b 0 (select b pool)

def visible : Observed → String
  | .undef => "undef"
  | .text value => value
  | .object _ _ => "object"

def effects (pool : Pool 2) : List String := pool.events.map fun event => match event with
  | .output value => value
  | .destroy _ value => "destroy/visible=" ++ visible value

theorem peer_alias_retains_the_released_temporary :
    [a, b].all (fun owner => ((suspended owner).map fun pool =>
      (pool.tasks a).saved.isEmpty && (effects pool).isEmpty &&
      (readCapture b 0 pool == some (.object object false)) && (strongCount pool object == 2)).getD false) = true := by decide

theorem cell_alias_drop_keeps_an_independent_value_owner :
    [a, b].all (fun owner => ((afterCellRelease owner).map fun pool =>
      (CellOwners.lookup pool.cells 3 == none) && (effects pool).isEmpty &&
      (strongCount pool object == 1) && (readCapture b 0 pool == some (.object object true))).getD false) = true := by decide

theorem final_release_observes_the_executing_tasks_binding :
    (final a).map effects = some ["destroy/visible=base-a"] ∧
    (final b).map effects = some ["destroy/visible=base-b"] := by decide

theorem suspended_peer_reads_shared_weak_retirement :
    [a, b].all (fun owner => ((final owner).map fun pool =>
      (pool.registry object == false) && (strongCount pool object == 0) &&
      (resumedWeakRead pool == some .undef) && (pool.selected == owner)).getD false) = true := by decide

theorem local_drop_cannot_consume_a_peers_register :
    (suspended a).bind (step b .dropExternal) = none ∧
    (suspended a).bind (step a .dropCapture) = none := by decide

/-- No cell IDs are hardcoded in the mutation/capture/read paths. Numeric
IDs above are postconditions about this closed fixture's allocation sequence. -/
def AllCoherent (result : Option (Pool 2)) : Prop := ∀ pool, result = some pool → Coherent pool

theorem initial_is_coherent : Coherent initial := by
  intro location
  cases location with
  | zero =>
      constructor
      · intro occupied; exact ⟨a, by decide⟩
      · intro held; exact ⟨.text "base-a", rfl⟩
  | succ location =>
      cases location with
      | zero =>
          constructor
          · intro occupied; exact ⟨b, by decide⟩
          · intro held; exact ⟨.text "base-b", rfl⟩
      | succ location =>
          cases location with
          | zero =>
              constructor
              · intro occupied; exact ⟨b, by decide⟩
              · intro held; exact ⟨.undef, rfl⟩
          | succ location =>
              constructor
              · rintro ⟨value, occupied⟩
                change (none : Option Value) = some value at occupied
                cases occupied
              · rintro ⟨task, held⟩
                have members : task = a ∨ task = b := by
                  cases task with
                  | mk value bound =>
                      cases value with
                      | zero => exact Or.inl (by apply Fin.ext; rfl)
                      | succ value =>
                          cases value with
                          | zero => exact Or.inr (by apply Fin.ext; rfl)
                          | succ value =>
                              have large : 2 ≤ Nat.succ (Nat.succ value) :=
                                Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le value))
                              exact False.elim ((Nat.not_lt_of_ge large) bound)
                rcases members with same | same
                · subst task
                  change Nat.succ (Nat.succ (Nat.succ location)) ∈ [0] at held
                  have impossible := List.mem_singleton.mp held
                  cases impossible
                · subst task
                  change Nat.succ (Nat.succ (Nat.succ location)) ∈ [1, 2] at held
                  rcases List.mem_cons.mp held with one | tail
                  · have impossible := Nat.succ.inj one
                    cases impossible
                  · have two := List.mem_singleton.mp tail
                    have impossible := Nat.succ.inj (Nat.succ.inj two)
                    cases impossible

theorem step_preserves_coherence (task : Fin 2) (action : CellOwners.Action) (pool result : Pool 2)
    (well : Coherent pool) (executed : step task action pool = some result) : Coherent result :=
  actual_task_step_preserves_global_cell_ownership task action (select task pool) result well executed

theorem bind_preserves_coherence (source : Option (Pool 2)) (next : Pool 2 → Option (Pool 2))
    (safeSource : AllCoherent source) (safeNext : ∀ pool, Coherent pool → AllCoherent (next pool)) :
    AllCoherent (source.bind next) := by
  intro result executed
  cases selected : source with
  | none => simp only [selected, Option.bind_none] at executed; cases executed
  | some pool =>
      simp only [selected, Option.bind_some] at executed
      exact safeNext pool (safeSource pool selected) result executed

theorem resolved_value_bind_preserves_coherence (source : Option α) (next : α → Option (Pool 2))
    (safeNext : ∀ value, AllCoherent (next value)) : AllCoherent (source.bind next) := by
  intro result executed
  cases selected : source with
  | none => simp only [selected, Option.bind_none] at executed; cases executed
  | some value =>
      simp only [selected, Option.bind_some] at executed
      exact safeNext value result executed

theorem shared_setup_is_coherent : AllCoherent shared := by
  unfold shared
  apply bind_preserves_coherence
  · intro result executed
    exact step_preserves_coherence a _ initial result initial_is_coherent executed
  · intro pool well
    apply resolved_value_bind_preserves_coherence
    intro observer
    cases contents : CellOwners.lookup pool.cells (pool.tasks a).slot with
    | none => intro result failed; cases failed
    | some value =>
        cases value with
        | undef => intro result failed; cases failed
        | text value => intro result failed; cases failed
        | weak handle => intro result failed; cases failed
        | strong handle =>
            apply bind_preserves_coherence
            · intro result executed
              exact step_preserves_coherence b _ pool result well executed
            · intro pool well result shared
              exact sharing_current_cell_preserves_global_ownership (select b pool) result a b well shared

theorem suspended_execution_is_coherent (valueOwner : Fin 2) : AllCoherent (suspended valueOwner) := by
  unfold suspended
  apply bind_preserves_coherence _ _ shared_setup_is_coherent
  intro pool well
  apply resolved_value_bind_preserves_coherence
  intro location
  apply bind_preserves_coherence
  · intro result executed
    exact step_preserves_coherence valueOwner _ pool result well executed
  · intro pool well result executed
    exact step_preserves_coherence a _ pool result well executed

theorem after_cell_release_is_coherent (valueOwner : Fin 2) : AllCoherent (afterCellRelease valueOwner) := by
  unfold afterCellRelease
  apply bind_preserves_coherence _ _ (suspended_execution_is_coherent valueOwner)
  intro pool well result executed
  exact step_preserves_coherence b _ pool result well executed

theorem final_execution_is_coherent (valueOwner : Fin 2) : AllCoherent (final valueOwner) := by
  unfold final
  apply bind_preserves_coherence _ _ (after_cell_release_is_coherent valueOwner)
  intro pool well result executed
  exact step_preserves_coherence valueOwner _ pool result well executed

/-- Counterexample: ignoring peer VALUE owners preserves cell topology but
retires the object while the other task still owns a copied strong value. -/
def wronglyIgnoringPeerValues : Option (Pool 2) := do
  let pool ← suspended a
  let result ← CellOwners.execute .dropCapture { snapshot pool b with ambientValues := [] }
  return commit b result pool

theorem peer_value_summary_is_required_beyond_cell_topology :
    wronglyIgnoringPeerValues.map (fun pool => strongCount pool object) = some 1 ∧
    wronglyIgnoringPeerValues.map (fun pool => pool.registry object) = some false ∧
    wronglyIgnoringPeerValues.map effects = some ["destroy/visible=base-b"] ∧
    wronglyIgnoringPeerValues.bind resumedWeakRead = some .undef := by decide

theorem defective_peer_value_accounting_still_passes_cell_topology : AllCoherent wronglyIgnoringPeerValues := by
  unfold wronglyIgnoringPeerValues
  apply bind_preserves_coherence _ _ (suspended_execution_is_coherent a)
  intro pool well
  intro result executed
  change (CellOwners.execute .dropCapture { snapshot pool b with ambientValues := [] }).bind
    (fun next => some (commit b next pool)) = some result at executed
  cases stepped : CellOwners.execute .dropCapture { snapshot pool b with ambientValues := [] } with
  | none => simp only [stepped, Option.bind_none] at executed; cases executed
  | some next =>
      simp only [stepped, Option.bind_some, Option.some.injEq] at executed
      subst result
      have kernelWell : CellOwners.Coherent { snapshot pool b with ambientValues := [] } :=
        (snapshot_coherence_iff_global_coherence pool b).mpr well
      have resultWell := CellOwners.actual_operation_preserves_cell_ownership .dropCapture _ next kernelWell stepped
      have retained := CellOwners.actual_operation_keeps_peer_summaries .dropCapture _ next stepped
      exact committing_preserves_topology_from_cell_holders pool b next resultWell retained.1

end PerlLocal.CellPoolExamples
