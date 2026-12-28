module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic

/-! Exact enumeration by inclusion--exclusion, for all cardinalities. -/

@[expose] public section

namespace TripletCount

variable {C : Type*} [DecidableEq C]

/-- Expand a union of witness events. Forcing a witness adjoins its cords to the
current forced set. The subtraction removes the intersection with the remaining events. -/
def localSum : List (Finset C) → (Finset C → ℤ) → Finset C → ℤ
  | [], _, _ => 0
  | w :: ws, f, u => f (u ∪ w) + localSum ws f u - localSum ws f (u ∪ w)

/-- Number of size-k choices extending the forced set, expressed as a binomial. -/
def extensions (p : Finset C) (k : ℕ) (u : Finset C) : ℤ :=
  if u ⊆ p ∧ u.card ≤ k then Nat.choose (p.card - u.card) (k - u.card) else 0

/-- Each row of the input lists the possible witnesses for one internal vertex. -/
def formula (p : Finset C) (k : ℕ) (rows : List (List (Finset C))) : Finset C → ℤ :=
  rows.foldr localSum (extensions p k)

def HasWitness (row : List (Finset C)) (s : Finset C) : Prop :=
  ∃ w ∈ row, w ⊆ s

def Meets (rows : List (List (Finset C))) (s : Finset C) : Prop :=
  ∀ row ∈ rows, HasWitness row s

noncomputable def indicatorSum (pool : Finset (Finset C)) (P : Finset C → Prop)
    (u : Finset C) : ℤ := by
  classical
  exact ∑ s ∈ pool, if u ⊆ s ∧ P s then (1 : ℤ) else 0

private theorem localSum_indicator (pool : Finset (Finset C)) (P : Finset C → Prop)
    (row : List (Finset C)) (u : Finset C) :
    localSum row (indicatorSum pool P) u =
    indicatorSum pool (fun s => HasWitness row s ∧ P s) u := by
  classical
  induction row generalizing u with
  | nil => simp [localSum, indicatorSum, HasWitness]
  | cons w ws ih =>
    rw [localSum, ih, ih]
    unfold indicatorSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    have hw : HasWitness (w :: ws) s ↔ w ⊆ s ∨ HasWitness ws s := by
      simp [HasWitness]
    simp only [hw]
    by_cases hu : u ⊆ s <;> by_cases h : w ⊆ s <;>
      by_cases hr : HasWitness ws s <;> by_cases hp : P s <;>
      simp [hu, h, hr, hp]

private theorem extensions_eq_indicator (p : Finset C) (k : ℕ) (u : Finset C) :
    extensions p k u = indicatorSum (p.powersetCard k) (fun _ => True) u := by
  classical
  have hi : indicatorSum (p.powersetCard k) (fun _ => True) u =
      (((p.powersetCard k).filter (u ⊆ ·)).card : ℤ) := by
    simp [indicatorSum]
  rw [hi]
  by_cases h : u ⊆ p ∧ u.card ≤ k
  · simp [extensions, h, Finset.card_filter_powersetCard_subset u p k h.1 h.2]
  · have empty : (p.powersetCard k).filter (u ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hs, hus⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsp, hsk⟩ := Finset.mem_powersetCard.mp hs
      exact h ⟨hus.trans hsp, hsk ▸ Finset.card_le_card hus⟩
    simp [extensions, h, empty]

theorem formula_correct (p : Finset C) (k : ℕ) (rows : List (List (Finset C)))
    (u : Finset C) :
    formula p k rows u = indicatorSum (p.powersetCard k) (Meets rows) u := by
  classical
  induction rows generalizing u with
  | nil =>
    have hm : Meets ([] : List (List (Finset C))) = fun _ => True := by
      funext s
      simp [Meets]
    rw [hm]
    exact extensions_eq_indicator p k u
  | cons row rows ih =>
    change localSum row (formula p k rows) u = _
    rw [show formula p k rows = indicatorSum (p.powersetCard k) (Meets rows) from funext ih]
    rw [localSum_indicator]
    congr 1
    funext s
    simp [Meets]


noncomputable section
open Classical
attribute [local instance] propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An unrooted phylogenetic tree, given by its underlying finite graph. A
vertex serves as its own label. The theorem applies under every relabelling. -/
structure BinaryTree (V : Type*) [Fintype V] where
  graph : SimpleGraph V
  tree : graph.IsTree
  degrees : ∀ v, graph.degree v = 1 ∨ graph.degree v = 3
  threeLeaves : 3 ≤ (Finset.univ.filter (fun v => graph.degree v = 1)).card

def leafSet (T : BinaryTree V) : Finset V :=
  Finset.univ.filter fun v => T.graph.degree v = 1

def internalSet (T : BinaryTree V) : Finset V :=
  Finset.univ.filter fun v => T.graph.degree v = 3

def pairPool (T : BinaryTree V) : Finset (Finset V) :=
  (leafSet T).powersetCard 2

/-- In a tree the shortest path between any two vertices is unique. Each
equality expresses that v lies on that path. -/
def AtMedian (T : BinaryTree V) (v a b c : V) : Prop :=
  let d := T.graph.dist
  d a b = d a v + d v b ∧ d a c = d a v + d v c ∧ d b c = d b v + d v c

def SupportsAt (T : BinaryTree V) (v : V) (t : V × V × V) : Prop :=
  let (a, b, c) := t
  a ∈ leafSet T ∧ b ∈ leafSet T ∧ c ∈ leafSet T ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ AtMedian T v a b c

def triangle (t : V × V × V) : Finset (Finset V) :=
  let (a, b, c) := t
  {{a, b}, {a, c}, {b, c}}

def vertexRows (T : BinaryTree V) : List (List (Finset (Finset V))) :=
  (internalSet T).toList.map fun v =>
    ((Finset.univ.filter (SupportsAt T v)).image triangle).toList

/-- Geometric triplet-cover definition, including the universe of permitted cords. -/
def IsCover (T : BinaryTree V) (E : Finset (Finset V)) : Prop :=
  E ⊆ pairPool T ∧
    ∀ v ∈ internalSet T, ∃ t, SupportsAt T v t ∧ triangle t ⊆ E

private theorem meets_vertexRows (T : BinaryTree V) (E : Finset (Finset V)) :
    Meets (vertexRows T) E ↔
    ∀ v ∈ internalSet T, ∃ t, SupportsAt T v t ∧ triangle t ⊆ E := by
  simp [Meets, HasWitness, vertexRows]

/-- The binomial inclusion-exclusion formula's value at cardinality k. -/
def sizeFormula (T : BinaryTree V) (k : ℕ) : ℤ :=
  formula (pairPool T) k (vertexRows T) ∅

theorem sizeFormula_correct (T : BinaryTree V) (k : ℕ) :
    sizeFormula T k = ((((pairPool T).powersetCard k).filter (IsCover T)).card : ℤ) := by
  rw [sizeFormula, formula_correct]
  unfold indicatorSum
  have h := Finset.sum_congr (s₁ := (pairPool T).powersetCard k)
    (s₂ := (pairPool T).powersetCard k) (M := ℤ) rfl
    (g := fun s => if IsCover T s then 1 else 0)
    (f := fun s => if (∅ : Finset (Finset V)) ⊆ s ∧ Meets (vertexRows T) s then 1 else 0)
    (fun s hs => by
      have hsub := (Finset.mem_powersetCard.mp hs).1
      simp [IsCover, hsub, meets_vertexRows])
  rw [h]
  simp

def IsMinimumCover (T : BinaryTree V) (E : Finset (Finset V)) : Prop :=
  IsCover T E ∧ ∀ F, IsCover T F → E.card ≤ F.card

/-- Read off the least cardinality with a nonzero coefficient. Returns zero
if no cover exists, making the counting identity independent of existence. -/
def minimumFormula (T : BinaryTree V) : ℤ :=
  let sizes := (Finset.range ((pairPool T).card + 1)).filter fun k => sizeFormula T k ≠ 0
  if h : sizes.Nonempty then sizeFormula T (sizes.min' h) else 0

private theorem size_nonzero (T : BinaryTree V) (k : ℕ) :
    sizeFormula T k ≠ 0 ↔ ∃ E, IsCover T E ∧ E.card = k := by
  rw [sizeFormula_correct]
  simp only [Nat.cast_ne_zero, Finset.card_ne_zero,
    Finset.Nonempty, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨E, ⟨_, h⟩, hc⟩
    exact ⟨E, hc, h⟩
  · rintro ⟨E, hc, h⟩
    exact ⟨E, ⟨hc.1, h⟩, hc⟩

/-- Count the graph-theoretically defined minimum triplet covers of an
arbitrary finite binary tree by binomial coefficients and integer arithmetic. -/
theorem minimumFormula_correct (T : BinaryTree V) :
    minimumFormula T = ((((pairPool T).powerset).filter (IsMinimumCover T)).card : ℤ) := by
  let sizes := (Finset.range ((pairPool T).card + 1)).filter fun k => sizeFormula T k ≠ 0
  have hmem (k : ℕ) : k ∈ sizes ↔ ∃ E, IsCover T E ∧ E.card = k := by
    rw [show k ∈ sizes ↔ _ from Finset.mem_filter, size_nonzero]
    constructor
    · exact And.right
    · rintro ⟨E, hc, rfl⟩
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hc.1)), E, hc, rfl⟩
  change (if h : sizes.Nonempty then sizeFormula T (sizes.min' h) else 0) = _
  split_ifs with h
  · rw [sizeFormula_correct]
    congr 2
    ext E
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset,
      IsMinimumCover]
    obtain ⟨F, hF, hsize⟩ := (hmem _).1 (Finset.min'_mem sizes h)
    constructor
    · rintro ⟨⟨hs, hk⟩, hc⟩
      refine ⟨hs, hc, fun G hG => ?_⟩
      rw [hk]
      exact Finset.min'_le _ _ ((hmem _).2 ⟨G, hG, rfl⟩)
    · rintro ⟨hs, hc, hleast⟩
      refine ⟨⟨hs, le_antisymm ?_ ?_⟩, hc⟩
      · exact hsize ▸ hleast F hF
      · exact Finset.min'_le _ _ ((hmem _).2 ⟨E, hc, rfl⟩)
  · have hempty : ((pairPool T).powerset.filter (IsMinimumCover T)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro E hE
      exact h ⟨E.card, (hmem _).2 ⟨E, (Finset.mem_filter.mp hE).2.1, rfl⟩⟩
    simp [hempty]

end
end TripletCount
