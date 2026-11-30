import PerlLocal.MultiTargetRequest

/-! The actual shared plain-scalar replacement used by reply. It changes
payloads visible through aliases, without changing scalar or strong ownership. -/
namespace PerlLocal.MultiTargetPlainWrite
open MultiTargetFinalization MultiTargetGuestGuards MultiTargetGuestPeers
set_option autoImplicit false

local instance natEqualityIsReflexive : ReflBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
local instance natEqualityIsLawful : LawfulBEq Nat where
  rfl := by intro identity; exact decide_eq_true rfl
  eq_of_beq := by intro left right equal; exact of_decide_eq_true equal

def written (cell : Nat) (text : String) (before : State) : State :=
  { before with cells := before.cells.set cell (some (.text text)) }

theorem plain_scalar_replacement_keeps_every_handle_owner_count
    (before : State) (cell : Nat) (old : WeakSlots.Value) (text : String)
    (loaded : CellOwners.lookup before.cells cell = some old)
    (plain : MixedLifetime.noStrongPayload (some old) = true) :
    ∀ handle, CellOwners.cellCount handle (written cell text before).cells = CellOwners.cellCount handle before.cells := by
  intro handle
  have changed := CellOwners.replacing_cell_changes_only_its_value_ownership before.cells cell old (some (.text text)) handle loaded
  cases old with
  | strong target => cases plain
  | undef | text previous | weak target =>
    simpa only [written,CellOwners.entryOwns,WeakSlots.owns,Nat.add_zero] using changed.symm

theorem plain_scalar_replacement_is_visible_through_every_identity_alias
    (before : State) (cell : Nat) (old : WeakSlots.Value) (text : String)
    (loaded : CellOwners.lookup before.cells cell = some old) :
    (∀ alias, alias = cell → CellOwners.lookup (written cell text before).cells alias = some (.text text)) ∧
      ∀ other, other ≠ cell → CellOwners.lookup (written cell text before).cells other = CellOwners.lookup before.cells other := by
  have inside := CellOwners.occupied_location_is_within_table before.cells cell old loaded
  refine ⟨?_,?_⟩
  · intro alias same
    subst alias
    exact CellOwners.lookup_set_here before.cells cell (some (.text text)) inside
  · intro other different
    exact CellOwners.lookup_set_elsewhere before.cells cell other (some (.text text)) (Ne.symm different)

theorem admitted_plain_replacement_keeps_current_capsule_association
    (cfg : Config) (before : State) (cell : Nat) (old : WeakSlots.Value) (text : String)
    (who : Fin 2) (cap : Capsule)
    (loaded : CellOwners.lookup before.cells cell = some old)
    (plain : MixedLifetime.noStrongPayload (some old) = true)
    (associated : MultiTargetCallback.associated cfg before who cap = true) :
    MultiTargetCallback.associated cfg (written cell text before) who cap = true := by
  have original := associated
  unfold MultiTargetCallback.associated at original ⊢
  cases active : (before.rows cap.target).active with
  | none => rw [active] at original; cases original
  | some ticket =>
    simp only [active,Bool.and_eq_true] at original
    have strong := (of_decide_eq_true original.1.1).2.2.2.2.2
    have different : cell ≠ ticket.argument := by
      intro same
      rw [same,strong] at loaded
      cases loaded
      cases plain
    have unchanged := CellOwners.lookup_set_elsewhere before.cells cell ticket.argument (some (.text text)) different
    have actualActive : ((written cell text before).rows cap.target).active = some ticket := active
    rw [actualActive]
    change (decide (ticket.identity = cap.control.ticket ∧ cap.control.code = [.observe,.clear,.finish] ∧
        ticket.task = who ∧ cap.control.task = who ∧ cap.control.invocation = some ticket.argument ∧
        CellOwners.lookup (before.cells.set cell (some (.text text))) ticket.argument = some (.strong (cfg.handles cap.target))) &&
      !writable before ticket.argument && !cap.control.done) = true
    rw [unchanged]
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr original.1,original.2⟩

theorem admitted_plain_replacement_preserves_complete_storage_ownership
    (cfg : Config) (before : State) (cell : Nat) (old : WeakSlots.Value) (text : String)
    (owned : MultiTargetInvariant.Ownership cfg before)
    (loaded : CellOwners.lookup before.cells cell = some old)
    (plain : MixedLifetime.noStrongPayload (some old) = true) :
    MultiTargetInvariant.Ownership cfg (written cell text before) := by
  have counts := plain_scalar_replacement_keeps_every_handle_owner_count before cell old text loaded plain
  refine ⟨owned.counted,?_,?_,?_,owned.canonical⟩
  · exact CellArenaLaws.occupied_replacement_keeps_scalar_occupancy cfg.keys before.cells before.holders cell old (.text text) owned.occupied loaded
  · intro target
    rw [counts]
    exact owned.objects target
  · intro target
    rw [counts]
    exact owned.live target

theorem admitted_plain_replacement_preserves_complete_domain
    (cfg : Config) (before : State) (cell : Nat) (old : WeakSlots.Value) (text : String)
    (domain : MultiTargetInvariant.domain cfg before = true)
    (loaded : CellOwners.lookup before.cells cell = some old) :
    MultiTargetInvariant.domain cfg (written cell text before) = true := by
  have original := domain
  simp only [MultiTargetInvariant.domain,Bool.and_eq_true] at original ⊢
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,original.2⟩
  · exact CellArenaLaws.occupied_replacement_preserves_scalar_admission before.cells cell old (.text text) _ loaded rfl original.1.1.1.1 rfl
  · apply List.all_eq_true.mpr
    intro target member
    apply List.all_eq_true.mpr
    intro child childMember
    have actualPlain := List.all_eq_true.mp (List.all_eq_true.mp original.1.1.1.2 target member) child childMember
    change MixedLifetime.noStrongPayload (CellOwners.lookup (before.cells.set cell (some (.text text))) child) = true
    by_cases same : child = cell
    · subst child
      have inside := CellOwners.occupied_location_is_within_table before.cells cell old loaded
      rw [CellOwners.lookup_set_here _ _ _ inside]
      rfl
    · rw [CellOwners.lookup_set_elsewhere _ _ _ _ (Ne.symm same)]
      exact actualPlain
  · simpa only [written,List.length_set] using original.1.1.2
  · apply List.all_eq_true.mpr
    intro task member
    have oldTask := List.all_eq_true.mp original.1.2 task member
    simp only [Bool.and_eq_true] at oldTask ⊢
    have growth : before.cells.length ≤ (written cell text before).cells.length := by
      simp only [written,List.length_set,Nat.le_refl]
    exact ⟨⟨⟨⟨allocated_observer_bounds_survive_arena_growth before _ _ growth oldTask.1.1.1.1,
      oldTask.1.1.1.2⟩,allocated_observer_bounds_survive_arena_growth before _ _ growth oldTask.1.1.2⟩,
      oldTask.1.2⟩,oldTask.2⟩

theorem admitted_plain_replacement_preserves_both_directions_of_guard_authorization
    (cfg : Config) (before : State) (cell : Nat) (old : WeakSlots.Value) (text : String)
    (valid : MultiTargetInvariant.Valid cfg before)
    (loaded : CellOwners.lookup before.cells cell = some old)
    (plain : MixedLifetime.noStrongPayload (some old) = true) :
    MultiTargetInvariant.guardsAndCapsules cfg (written cell text before) = true := by
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨((Bool.and_eq_true _ _).mp valid.guards).1,?_⟩
  apply List.all_eq_true.mpr
  intro who _member
  have slot : ((written cell text before).tasks who).callback = (before.tasks who).callback := rfl
  rw [slot]
  cases callback : (before.tasks who).callback with
  | none => rfl
  | some cap =>
    have original := valid_source_supplies_each_actual_capsule_contract cfg before who cap valid callback
    have associated := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp original).1).1).1
    have preserved := admitted_plain_replacement_keeps_current_capsule_association cfg before cell old text who cap loaded plain associated
    have growth : before.cells.length ≤ (written cell text before).cells.length := by
      simp only [written,List.length_set,Nat.le_refl]
    exact unchanged_capsule_contract_survives_with_current_association cfg before _ who cap original preserved growth rfl rfl

theorem admitted_plain_replacement_preserves_complete_current_state_validity
    (cfg : Config) (before : State) (cell : Nat) (old : WeakSlots.Value) (text : String)
    (valid : MultiTargetInvariant.Valid cfg before)
    (loaded : CellOwners.lookup before.cells cell = some old)
    (plain : MixedLifetime.noStrongPayload (some old) = true) :
    MultiTargetInvariant.Valid cfg (written cell text before) :=
  ⟨admitted_plain_replacement_preserves_complete_storage_ownership cfg before cell old text valid.ownership loaded plain,
    admitted_plain_replacement_preserves_both_directions_of_guard_authorization cfg before cell old text valid loaded plain,
    admitted_plain_replacement_preserves_complete_domain cfg before cell old text valid.domain loaded,
    valid.peers,valid.scheduler,valid.publication,valid.history⟩

end PerlLocal.MultiTargetPlainWrite
