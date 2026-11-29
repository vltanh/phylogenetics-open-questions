module

public import EntryRepair.Equivalence

@[expose] public section

set_option autoImplicit false

namespace EntryRepair

variable {R C A P : Type}

def ConsistentPartition (M : Matrix R C A) (side : R → P) : Prop :=
  ∀ r s c a b, M r c = some a → M s c = some b → side r = side s → a = b

theorem fits_consistent (M : Matrix R C A) (side : R → P) (hap : P → C → A)
    (fits : Fits M side hap) : ConsistentPartition M side := by
  intro r s c a b ha hb hs
  calc
    a = hap (side r) c := (fits r c a ha).symm
    _ = hap (side s) c := by rw [hs]
    _ = b := fits s c b hb

/-- The familiar pairwise row-conflict condition and the assembly semantics agree.
No restriction on the positions of missing cells is used. -/
theorem consistent_iff_fits [Inhabited A] (M : Matrix R C A) (side : R → P) :
    ConsistentPartition M side ↔ ∃ hap : P → C → A, Fits M side hap := by
  classical
  constructor
  · intro consistent
    let hap : P → C → A := fun p c =>
      if h : ∃ a, ∃ r, side r = p ∧ M r c = some a then Classical.choose h else default
    refine ⟨hap, ?_⟩
    intro r c a ha
    have existsAllele : ∃ b, ∃ s, side s = side r ∧ M s c = some b := ⟨a,r,rfl,ha⟩
    simp only [hap, dite_eq_left existsAllele]
    obtain ⟨s, hs, hb⟩ := Classical.choose_spec existsAllele
    exact consistent s r c _ a hb ha hs
  · rintro ⟨hap, fits⟩
    exact fits_consistent M side hap fits

abbrev Vertex (R C : Type) := Sum R (R × C)

/-- A simple undirected graph: row anchors join their observed entries, and
opposite alleles in a column join each other. Missing-cell vertices are isolated. -/
def GraphAdj (M : Matrix R C Bool) : Vertex R C → Vertex R C → Prop
  | .inl _, .inl _ => False
  | .inl r, .inr (s,c) => r = s ∧ (M s c).isSome = true
  | .inr (r,c), .inl s => r = s ∧ (M r c).isSome = true
  | .inr (r,c), .inr (s,d) =>
      c = d ∧ ∃ a b, M r c = some a ∧ M s c = some b ∧ a ≠ b

def TwoColorable (M : Matrix R C Bool) : Prop :=
  ∃ color : Vertex R C → Bool, ∀ u v, GraphAdj M u v → color u ≠ color v

def Survives (mask : R → C → Bool) : Vertex R C → Prop
  | .inl _ => True
  | .inr (r,c) => mask r c = false

/-- Erasing cells performs exactly the advertised induced-graph operation;
all row anchors survive, and deleted cell vertices become isolated. -/
theorem erase_graph_induced (M : Matrix R C Bool) (mask : R → C → Bool)
    (u v : Vertex R C) :
    GraphAdj (erase M mask) u v ↔
      GraphAdj M u v ∧ Survives mask u ∧ Survives mask v := by
  classical
  cases u with
  | inl r =>
    cases v with
    | inl s => simp [GraphAdj]
    | inr sc =>
      rcases sc with ⟨s,c⟩
      cases h : mask s c <;> simp [GraphAdj, erase, Survives, h]
  | inr rc =>
    rcases rc with ⟨r,c⟩
    cases v with
    | inl s =>
      cases h : mask r c <;> simp [GraphAdj, erase, Survives, h]
    | inr sd =>
      rcases sd with ⟨s,d⟩
      by_cases hc : c = d
      · subst d
        cases hr : mask r c <;> cases hs : mask s c <;>
          simp [GraphAdj, erase, Survives, hr, hs]
      · simp [GraphAdj, hc]

theorem graphAdj_symmetric (M : Matrix R C Bool) :
    ∀ u v, GraphAdj M u v → GraphAdj M v u := by
  intro u v h
  cases u with
  | inl r =>
    cases v with
    | inl s => exact False.elim h
    | inr sc =>
      rcases sc with ⟨s,c⟩
      rcases h with ⟨rfl,h⟩
      exact ⟨rfl,h⟩
  | inr rc =>
    rcases rc with ⟨r,c⟩
    cases v with
    | inl s =>
      rcases h with ⟨rfl,h⟩
      exact ⟨rfl,h⟩
    | inr sd =>
      rcases sd with ⟨s,d⟩
      rcases h with ⟨rfl,a,b,ha,hb,hab⟩
      exact ⟨rfl,b,a,hb,ha,Ne.symm hab⟩

theorem graphAdj_irreflexive (M : Matrix R C Bool) :
    ∀ u, ¬ GraphAdj M u u := by
  intro u
  cases u with
  | inl r => exact id
  | inr rc =>
    rintro ⟨_,a,b,ha,hb,hab⟩
    exact hab (Option.some.inj (ha.symm.trans hb))

private theorem bool_eq_of_common_opposite (a b x y : Bool)
    (ha : a ≠ x) (hb : b ≠ y) (hxy : x = y) : a = b := by
  subst y
  cases x <;> cases a <;> cases b <;> first | rfl | contradiction

theorem twoColorable_iff_partition (M : Matrix R C Bool) :
    TwoColorable M ↔ ∃ side : R → Bool, ConsistentPartition M side := by
  constructor
  · rintro ⟨color, proper⟩
    refine ⟨fun r => color (.inl r), ?_⟩
    intro r s c a b ha hb hs
    by_cases hab : a = b
    · exact hab
    apply False.elim
    have hra : GraphAdj M (.inr (r,c)) (.inl r) := ⟨rfl, by simp [ha]⟩
    have hsb : GraphAdj M (.inr (s,c)) (.inl s) := ⟨rfl, by simp [hb]⟩
    have hconf : GraphAdj M (.inr (r,c)) (.inr (s,c)) := ⟨rfl,a,b,ha,hb,hab⟩
    exact (proper _ _ hconf)
      (bool_eq_of_common_opposite _ _ _ _ (proper _ _ hra) (proper _ _ hsb) hs)
  · rintro ⟨side, consistent⟩
    let color : Vertex R C → Bool := fun u => match u with
      | .inl r => side r
      | .inr (r,_) => !(side r)
    refine ⟨color, ?_⟩
    intro u v hadj
    cases u with
    | inl r =>
      cases v with
      | inl s => exact False.elim hadj
      | inr sc =>
        rcases sc with ⟨s,c⟩
        rcases hadj with ⟨rfl,_⟩
        simp [color]
    | inr rc =>
      rcases rc with ⟨r,c⟩
      cases v with
      | inl s =>
        rcases hadj with ⟨rfl,_⟩
        simp [color]
      | inr sd =>
        rcases sd with ⟨s,d⟩
        rcases hadj with ⟨_,a,b,ha,hb,hab⟩
        have sides : side r ≠ side s := fun h => hab (consistent r s c a b ha hb h)
        simpa [color] using sides

/-- Exact correctness of the cell-deletion graph reduction. The graph of the
erased matrix is the original graph with selected cell vertices isolated;
anchors are protected. Isolated vertices do not affect two-colorability. -/
theorem erased_graph_iff_assembly (M : Matrix R C Bool) (mask : R → C → Bool) :
    TwoColorable (erase M mask) ↔
      ∃ side : R → Bool, ∃ hap : Bool → C → Bool, Fits (erase M mask) side hap := by
  rw [twoColorable_iff_partition]
  constructor
  · rintro ⟨side, consistent⟩
    exact ⟨side, (consistent_iff_fits _ side).mp consistent⟩
  · rintro ⟨side, hap, fits⟩
    exact ⟨side, fits_consistent _ side hap fits⟩

/-- A budget-preserving protected-vertex bipartization formulation. -/
theorem removal_budget_iff_graph (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C Bool) (budget : Nat) :
    RemovalBudget cells weight M Bool budget ↔
      ∃ mask : R → C → Bool, TwoColorable (erase M mask) ∧
        cost cells weight M (erase M mask) ≤ budget := by
  constructor
  · rintro ⟨mask, side, hap, fits, bound⟩
    exact ⟨mask, (erased_graph_iff_assembly M mask).mpr ⟨side,hap,fits⟩, bound⟩
  · rintro ⟨mask, graph, bound⟩
    obtain ⟨side,hap,fits⟩ := (erased_graph_iff_assembly M mask).mp graph
    exact ⟨mask,side,hap,fits,bound⟩

end EntryRepair
