import PerlLocal.WeakSlots
import PerlLocal.Views

/-! Concrete live-generation table. One generation per physical object index;
retiring a stale generation cannot erase its live replacement. Fresh generation
selection and finite generation exhaustion remain allocator obligations. -/
namespace PerlLocal.WeakRegistry
open WeakSlots
abbrev Encoding := Nat → List Bool
abbrev Table := Views.Tree Nat

def registry (encoding : Encoding) (table : Table) : Registry := fun handle =>
  match Views.get table (encoding handle.index) with
  | none => false
  | some generation => decide (generation = handle.generation)

def retireTable (encoding : Encoding) (table : Table) (handle : Handle) : Table :=
  match Views.get table (encoding handle.index) with
  | none => table
  | some generation => if generation = handle.generation then Views.erase table (encoding handle.index) else table

/-- Publication succeeds only into an unoccupied live-generation slot. The
caller must additionally supply a never-reused generation for this index. -/
def publishTable (encoding : Encoding) (table : Table) (handle : Handle) : Option Table :=
  match Views.get table (encoding handle.index) with
  | none => some (Views.put table (encoding handle.index) handle.generation)
  | some _ => none

theorem retirement_implements_abstract_registry (encoding : Encoding) (injective : Function.Injective encoding)
    (table : Table) (handle : Handle) :
    registry encoding (retireTable encoding table handle) = WeakSlots.retire (registry encoding table) handle := by
  funext query
  by_cases sameIndex : query.index = handle.index
  · cases selected : Views.get table (encoding handle.index) with
    | none => simp [registry, retireTable, selected, sameIndex, WeakSlots.retire]
    | some generation =>
        by_cases matching : generation = handle.generation
        · by_cases same : query = handle
          · subst query; simp [registry, retireTable, selected, matching, WeakSlots.retire, Views.erased_key_falls_through]
          · have differentGeneration : generation ≠ query.generation := by
              intro equal
              have handles : query = handle := by
                cases query; cases handle
                simp_all
              exact same handles
            have distinct : handle.generation ≠ query.generation := matching ▸ differentGeneration
            simp [registry, retireTable, selected, matching, sameIndex, WeakSlots.retire, same,
              distinct, Views.erased_key_falls_through]
        · by_cases same : query = handle
          · subst query; simp [registry, retireTable, selected, matching, WeakSlots.retire]
          · simp [registry, retireTable, selected, matching, WeakSlots.retire, same]
  · have differentKey : encoding handle.index ≠ encoding query.index := fun equal => sameIndex (injective equal).symm
    have differentHandle : query ≠ handle := fun equal => sameIndex (congrArg Handle.index equal)
    cases selected : Views.get table (encoding handle.index) with
    | none => simp [registry, retireTable, selected, WeakSlots.retire, differentHandle]
    | some generation =>
        by_cases matching : generation = handle.generation <;>
          simp [registry, retireTable, selected, matching, WeakSlots.retire, differentHandle,
            Views.erasing_keeps_other_lookup _ _ _ differentKey]

theorem registry_retirement_refines_eager_slot_clear (encoding : Encoding) (injective : Function.Injective encoding)
    (table : Table) (handle : Handle) (slots : List Value) :
    slots.map (observe (registry encoding (retireTable encoding table handle))) =
      (slots.map (observe (registry encoding table))).map (clearWeak handle) := by
  rw [retirement_implements_abstract_registry encoding injective table handle]
  exact retirement_refines_clearing_arbitrarily_many_slots _ _ _

theorem delayed_old_retirement_keeps_replacement (encoding : Encoding) (table : Table) (index old fresh : Nat)
    (changed : old ≠ fresh) (current : Views.get table (encoding index) = some fresh) :
    retireTable encoding table { index, generation := old } = table := by
  have distinct : fresh ≠ old := Ne.symm changed
  simp only [retireTable, current, ite_eq_right distinct]

theorem occupied_index_rejects_publication (encoding : Encoding) (table : Table) (handle : Handle) (current : Nat)
    (occupied : Views.get table (encoding handle.index) = some current) : publishTable encoding table handle = none := by
  simp only [publishTable, occupied]

theorem publishing_new_generation_does_not_revive_old (encoding : Encoding) (table : Table) (index old fresh : Nat)
    (changed : old ≠ fresh) (vacant : Views.get table (encoding index) = none) :
    (publishTable encoding table { index, generation := fresh }).map
      (fun table => observe (registry encoding table) (.weak { index, generation := old })) = some .undef := by
  have distinct : fresh ≠ old := Ne.symm changed
  simp [publishTable, vacant, registry, observe, Views.get_put_here, distinct]

def retireCost (encoding : Encoding) (table : Table) (handle : Handle) : Nat :=
  Views.getCost table (encoding handle.index) +
    match Views.get table (encoding handle.index) with
    | none => 0
    | some generation => if generation = handle.generation then Views.eraseCost table (encoding handle.index) else 0

theorem retirement_visits_at_most_two_key_paths (encoding : Encoding) (table : Table) (handle : Handle) :
    retireCost encoding table handle ≤ 2 * ((encoding handle.index).length + 1) := by
  have lookup := Views.lookup_visits_at_most_key_path table (encoding handle.index)
  have erase := Views.erase_visits_at_most_key_path table (encoding handle.index)
  cases selected : Views.get table (encoding handle.index) with
  | none => simp only [retireCost, selected]; omega
  | some generation =>
      by_cases matching : generation = handle.generation <;>
        simp only [retireCost, selected, matching, ↓reduceIte] <;> omega

theorem weak_lookup_visits_at_most_one_key_path (encoding : Encoding) (table : Table) (handle : Handle) :
    Views.getCost table (encoding handle.index) ≤ (encoding handle.index).length + 1 :=
  Views.lookup_visits_at_most_key_path table (encoding handle.index)

end PerlLocal.WeakRegistry
