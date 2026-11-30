import PerlLocal.Views

/-! Incremental ownership counters over concrete radix tables. Zero release
fails; one-to-zero erases the entry and reports last. Encoding/integer costs
and finite counter overflow remain separate from key-path node costs. -/
namespace PerlLocal.OwnershipCounters

structure Encoding (Key : Type) where
  key : Key → List Bool
  injective : Function.Injective key

abbrev Table := Views.Tree Nat

def get (encoding : Encoding Key) (table : Table) (key : Key) : Nat :=
  (Views.get table (encoding.key key)).getD 0

def acquire (encoding : Encoding Key) (table : Table) (key : Key) : Table :=
  Views.put table (encoding.key key) (get encoding table key + 1)

def release (encoding : Encoding Key) (table : Table) (key : Key) : Option (Table × Bool) :=
  match get encoding table key with
  | 0 => none
  | 1 => some (Views.erase table (encoding.key key), true)
  | count + 2 => some (Views.put table (encoding.key key) (count + 1), false)

def occurrences [DecidableEq Key] (query : Key) : List Key → Nat
  | [] => 0
  | key :: rest => (if query = key then 1 else 0) + occurrences query rest

def fromKeys (encoding : Encoding Key) (keys : List Key) : Table :=
  keys.foldl (acquire encoding) .empty

theorem acquiring_updates_exactly_one_count [DecidableEq Key] (encoding : Encoding Key) (table : Table) (key query : Key) :
    get encoding (acquire encoding table key) query = get encoding table query + if query = key then 1 else 0 := by
  by_cases same : query = key
  · subst query; simp only [get, acquire, Views.get_put_here, Option.getD_some, ↓reduceIte]
  · have different : encoding.key key ≠ encoding.key query := fun equal => same (encoding.injective equal).symm
    simp only [acquire, get, Views.get_put_elsewhere _ _ _ _ different, ite_eq_right same, Nat.add_zero]

theorem releasing_zero_fails (encoding : Encoding Key) (table : Table) (key : Key) (zero : get encoding table key = 0) :
    release encoding table key = none := by simp only [release, zero]

theorem successful_release_decrements_exactly_one_count [DecidableEq Key] (encoding : Encoding Key)
    (table after : Table) (key : Key) (last : Bool) (released : release encoding table key = some (after, last)) :
    0 < get encoding table key ∧
    (∀ query, get encoding after query + (if query = key then 1 else 0) = get encoding table query) ∧
    (last = true ↔ get encoding table key = 1) := by
  cases observed : get encoding table key with
  | zero => simp only [release, observed] at released; cases released
  | succ count =>
      cases count with
      | zero =>
          simp only [release, observed, Option.some.injEq, Prod.mk.injEq] at released
          rcases released with ⟨same, flag⟩
          subst after; subst last
          refine ⟨by omega, ?_, by simp only⟩
          intro query
          by_cases sameKey : query = key
          · subst query
            simp only [get, Views.erased_key_falls_through, Option.getD_none, ↓reduceIte]
            exact observed.symm
          · have different : encoding.key key ≠ encoding.key query := fun equal => sameKey (encoding.injective equal).symm
            simp only [get, Views.erasing_keeps_other_lookup _ _ _ different, ite_eq_right sameKey, Nat.add_zero]
      | succ count =>
          simp only [release, observed, Option.some.injEq, Prod.mk.injEq] at released
          rcases released with ⟨same, flag⟩
          subst after; subst last
          have notOne : count + 1 + 1 ≠ 1 := by omega
          refine ⟨by omega, ?_, by simp only [Bool.false_eq_true, notOne, iff_self]⟩
          intro query
          by_cases sameKey : query = key
          · subst query
            simp only [get, Views.get_put_here, Option.getD_some, ↓reduceIte]
            exact observed.symm
          · have different : encoding.key key ≠ encoding.key query := fun equal => sameKey (encoding.injective equal).symm
            simp only [get, Views.get_put_elsewhere _ _ _ _ different, ite_eq_right sameKey, Nat.add_zero]

theorem initialization_fold_counts_occurrences [DecidableEq Key] (encoding : Encoding Key)
    (keys : List Key) (table : Table) (query : Key) :
    get encoding (keys.foldl (acquire encoding) table) query = get encoding table query + occurrences query keys := by
  induction keys generalizing table with
  | nil => simp only [List.foldl_nil, occurrences, Nat.add_zero]
  | cons key rest ih =>
      simp only [List.foldl_cons, ih, acquiring_updates_exactly_one_count, occurrences]
      omega

theorem initialized_table_is_exact [DecidableEq Key] (encoding : Encoding Key) (keys : List Key) (query : Key) :
    get encoding (fromKeys encoding keys) query = occurrences query keys := by
  unfold fromKeys
  rw [initialization_fold_counts_occurrences]
  simp only [get, Views.get, Option.getD_none, Nat.zero_add]

def acquireCost (encoding : Encoding Key) (table : Table) (key : Key) : Nat :=
  Views.getCost table (encoding.key key) + Views.newNodes table (encoding.key key)

def releaseCost (encoding : Encoding Key) (table : Table) (key : Key) : Nat :=
  Views.getCost table (encoding.key key) + match get encoding table key with
    | 0 => 0
    | 1 => Views.eraseCost table (encoding.key key)
    | _ + 2 => Views.newNodes table (encoding.key key)

theorem acquire_uses_at_most_two_key_paths (encoding : Encoding Key) (table : Table) (key : Key) :
    acquireCost encoding table key ≤ 2 * ((encoding.key key).length + 1) := by
  have lookup := Views.lookup_visits_at_most_key_path table (encoding.key key)
  have update := Views.put_only_copies_key_path table (encoding.key key)
  simp only [acquireCost]
  omega

theorem release_uses_at_most_two_key_paths (encoding : Encoding Key) (table : Table) (key : Key) :
    releaseCost encoding table key ≤ 2 * ((encoding.key key).length + 1) := by
  have lookup := Views.lookup_visits_at_most_key_path table (encoding.key key)
  have erase := Views.erase_visits_at_most_key_path table (encoding.key key)
  have update := Views.put_only_copies_key_path table (encoding.key key)
  cases observed : get encoding table key with
  | zero => simp only [releaseCost, observed]; omega
  | succ count => cases count with
    | zero => simp only [releaseCost, observed]; omega
    | succ count => simp only [releaseCost, observed]; omega

theorem release_fails_exactly_at_zero (encoding : Encoding Key) (table : Table) (key : Key) :
    release encoding table key = none ↔ get encoding table key = 0 := by
  cases observed : get encoding table key with
  | zero => simp only [release, observed, iff_self]
  | succ count => cases count <;> simp only [release, observed, reduceCtorEq]

theorem occurrences_zero_iff_absent [DecidableEq Key] (query : Key) (keys : List Key) :
    occurrences query keys = 0 ↔ query ∉ keys := by
  induction keys with
  | nil => simp only [occurrences, List.not_mem_nil, not_false_eq_true, iff_self]
  | cons key rest ih =>
      by_cases same : query = key
      · subst key
        have nonzero : 1 + occurrences query rest ≠ 0 := by omega
        simp only [occurrences, eq_self, ↓reduceIte, List.mem_cons, true_or, not_true_eq_false, nonzero, iff_self]
      · simp only [occurrences, same, ↓reduceIte, Nat.zero_add, List.mem_cons, false_or, ih]

theorem positive_occurrences_witness_membership [DecidableEq Key] (query : Key) (keys : List Key)
    (positive : 0 < occurrences query keys) : query ∈ keys := by
  induction keys with
  | nil => cases positive
  | cons key rest ih =>
      by_cases same : query = key
      · subst key; exact List.mem_cons_self
      · have tailPositive : 0 < occurrences query rest := by
          simp only [occurrences,same,↓reduceIte,Nat.zero_add] at positive
          exact positive
        exact List.mem_cons_of_mem key (ih tailPositive)

end PerlLocal.OwnershipCounters
