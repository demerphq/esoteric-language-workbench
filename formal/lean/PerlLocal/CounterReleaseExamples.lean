import PerlLocal.CounterRelease
import PerlLocal.CellPoolExamples

namespace PerlLocal.CounterReleaseExamples
open WeakSlots (Handle)
open CounterRelease
set_option maxRecDepth 16384

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

/-- Unary keys keep this closed fixture transparent, not a recommended runtime
encoding. Production bounds are conditional on the actual encoding width/cost. -/
def holderEncoding : OwnershipCounters.Encoding Nat where
  key location := List.replicate location false
  injective := by
    intro first last same
    have lengths := congrArg List.length same
    simpa only [List.length_replicate] using lengths

def bits (wanted : Bool) : List Bool → Nat
  | [] => 0
  | bit :: rest => (if bit = wanted then 1 else 0) + bits wanted rest

theorem bits_append (wanted : Bool) (first last : List Bool) :
    bits wanted (first ++ last) = bits wanted first + bits wanted last := by
  induction first with
  | nil => simp only [List.nil_append, bits, Nat.zero_add]
  | cons bit rest ih => simp only [List.cons_append, bits, ih, Nat.add_assoc]

theorem bits_replicate (wanted bit : Bool) (count : Nat) :
    bits wanted (List.replicate count bit) = if bit = wanted then count else 0 := by
  induction count with
  | zero => by_cases same : bit = wanted <;> simp only [List.replicate_zero, bits, same, ↓reduceIte]
  | succ count ih =>
      by_cases same : bit = wanted
      · subst bit
        simp only [List.replicate_succ, bits, ih, ↓reduceIte]
        omega
      · simp only [List.replicate_succ, bits, ih, same, ↓reduceIte]

def objectKey (handle : Handle) : List Bool := List.replicate handle.index false ++ List.replicate handle.generation true

theorem object_key_is_injective : Function.Injective objectKey := by
  intro first last same
  have indices := congrArg (bits false) same
  have generations := congrArg (bits true) same
  simp only [objectKey, bits_append, bits_replicate, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, Nat.add_zero, Nat.zero_add] at indices generations
  cases first
  cases last
  cases indices
  cases generations
  rfl

def layout : Layout := { holders := holderEncoding, objects := { key := objectKey, injective := object_key_is_injective } }

def initial (valueOwner : Fin 2) : Option (State 2) := (CellPoolExamples.suspended valueOwner).map (bootstrap layout)

def actions (valueOwner : Fin 2) : List (Fin 2 × Action) := [
  (CellPoolExamples.b, .dropCapture), (valueOwner, .dropValue)]

def final (valueOwner : Fin 2) : Option (State 2) := (initial valueOwner).bind (run layout (actions valueOwner))

theorem both_value_owners_match_scanning_reference_effects :
    (final CellPoolExamples.a).map (fun state => CellPoolExamples.effects state.pool) = some ["destroy/visible=base-a"] ∧
    (final CellPoolExamples.b).map (fun state => CellPoolExamples.effects state.pool) = some ["destroy/visible=base-b"] := by decide

theorem both_value_owners_leave_peer_weak_observer_expired :
    [CellPoolExamples.a, CellPoolExamples.b].all (fun owner => ((final owner).map fun state =>
      (CellPoolExamples.resumedWeakRead state.pool == some .undef) &&
      (OwnershipCounters.get layout.objects state.objects CellPoolExamples.object == 0) &&
      (OwnershipCounters.get layout.holders state.holders 3 == 0)).getD false) = true := by decide

theorem absent_counter_release_fails : OwnershipCounters.release holderEncoding .empty 3 = none := rfl

theorem preparation_counts_one_cell_content_and_one_copied_value :
    (initial CellPoolExamples.a).map (fun state => OwnershipCounters.get layout.holders state.holders 3) = some 1 ∧
    (initial CellPoolExamples.a).map (fun state => OwnershipCounters.get layout.objects state.objects CellPoolExamples.object) = some 2 := by decide

theorem every_final_counter_is_exact_and_topology_is_coherent (valueOwner : Fin 2) :
    ∀ result, final valueOwner = some result → Counted layout result ∧ CellPool.Coherent result.pool := by
  intro result finished
  cases prepared : CellPoolExamples.suspended valueOwner with
  | none => simp only [final, initial, prepared, Option.map_none, Option.bind_none] at finished; cases finished
  | some pool =>
      simp only [final, initial, prepared, Option.map_some, Option.bind_some] at finished
      have well := CellPoolExamples.suspended_execution_is_coherent valueOwner pool prepared
      exact (finite_release_run_refines_reference_and_keeps_exact_counters layout (actions valueOwner)
        (bootstrap layout pool) (bootstrap_counts_all_owners_once layout pool) well).2 result finished

def reversedActions (valueOwner : Fin 2) : List (Fin 2 × Action) := [
  (valueOwner, .dropValue), (CellPoolExamples.b, .dropCapture)]

def reversedFinal (valueOwner : Fin 2) : Option (State 2) :=
  (initial valueOwner).bind (run layout (reversedActions valueOwner))

theorem value_then_alias_release_erases_both_counts_and_expires_weak :
    [CellPoolExamples.a, CellPoolExamples.b].all (fun owner => ((reversedFinal owner).map fun state =>
      decide (CellPoolExamples.effects state.pool = ["destroy/visible=base-b"]) &&
      (CellPoolExamples.resumedWeakRead state.pool == some .undef) &&
      (CellOwners.lookup state.pool.cells 3 == none) &&
      (OwnershipCounters.get layout.objects state.objects CellPoolExamples.object == 0) &&
      (OwnershipCounters.get layout.holders state.holders 3 == 0)).getD false) = true := by decide

/-- Prepare a second real capture through the reference kernel, then count it.
Only preparation uses the scanning executor. -/
def duplicated : Option (State 2) := do
  let pool ← CellPoolExamples.suspended CellPoolExamples.a
  let location ← CellPoolExamples.capturedLocation CellPoolExamples.b 0 pool
  let pool ← CellPoolExamples.step CellPoolExamples.b (.capture location) pool
  return bootstrap layout pool

theorem duplicate_holders_do_not_duplicate_cell_content_owners :
    duplicated.map (fun state => OwnershipCounters.get layout.holders state.holders 3) = some 2 ∧
    duplicated.map (fun state => OwnershipCounters.get layout.objects state.objects CellPoolExamples.object) = some 2 ∧
    (duplicated.bind (step layout CellPoolExamples.b .dropCapture)).map (fun state =>
      OwnershipCounters.get layout.objects state.objects CellPoolExamples.object) = some 2 := by decide

/-- Deliberately violate Counted after dropping the independent copied value.
The last-cell path must reject object-count underflow instead of destroying. -/
def malformedObjectCounter : Option (State 2) := do
  let state ← initial CellPoolExamples.a
  let state ← step layout CellPoolExamples.a .dropValue state
  return { state with objects := .empty }

theorem last_cell_release_rejects_an_absent_object_counter :
    malformedObjectCounter.isSome = true ∧
    malformedObjectCounter.bind (step layout CellPoolExamples.b .dropCapture) = none := by decide

end PerlLocal.CounterReleaseExamples
