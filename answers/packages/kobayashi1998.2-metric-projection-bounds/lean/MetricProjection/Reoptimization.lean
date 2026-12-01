module

public import MetricProjection.ReoptimizationDefs
public import MetricProjection.Grid
public import MetricProjection.Hypermetric

@[expose] public section

namespace MetricProjection

open scoped BigOperators

theorem serialAlignment_aligns {n : ℕ} {α : Type} (S : Fin n → List α) :
    Aligns S (serialAlignment S) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [serialAlignment, row, List.filterMap_map, Function.comp_def, canonicalIndex]
    · simpa [serialAlignment, row, List.filterMap_map, Function.comp_def] using
        ih (fun j : Fin n => S j.succ) j

theorem prepend_aligns {I α : Type} (c : I → Option α) {S : I → List α}
    {A : Alignment I α} (hA : Aligns S A) : Aligns (prependRows c S) (c :: A) := by
  intro i
  have hi := hA i
  cases hc : c i <;> simp [row, prependRows, hc] at hi ⊢ <;> exact hi

theorem spCost_nonneg {I α : Type} [Fintype I] [LinearOrder I]
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    (A : Alignment I α) : 0 ≤ spCost δ A := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · unfold pairCost
    apply List.sum_nonneg
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    exact hδ _ _
  · exact le_rfl

theorem alignmentValues_nonempty {n : ℕ} {α : Type}
    (δ : Option α → Option α → ℚ) (S : Fin n → List α) :
    (alignmentValues δ S).Nonempty :=
  ⟨_, serialAlignment S, serialAlignment_aligns S, rfl⟩

theorem alignmentValues_bddBelow {n : ℕ} {α : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    (S : Fin n → List α) : BddBelow (alignmentValues δ S) := by
  refine ⟨0, ?_⟩
  rintro r ⟨A, _, rfl⟩
  exact_mod_cast spCost_nonneg hδ A

theorem alignmentInfimum_le {n : ℕ} {α : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {S : Fin n → List α} {A : Alignment (Fin n) α} (hA : Aligns S A) :
    alignmentInfimum δ S ≤ (spCost δ A : ℝ) := by
  exact csInf_le (alignmentValues_bddBelow hδ S) ⟨A, hA, rfl⟩

/-- Exact projected suffix optima obey the Bellman inequality, without assuming
an attained minimum. This uses actual alignments, not an external heuristic axiom. -/
theorem alignmentInfimum_consistent {n : ℕ} {α : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    (c : Fin n → Option α) (S : Fin n → List α) :
    alignmentInfimum δ (prependRows c S) ≤
      (pairTotal (columnVector δ c) : ℝ) + alignmentInfimum δ S := by
  have H : alignmentInfimum δ (prependRows c S) -
      (pairTotal (columnVector δ c) : ℝ) ≤ alignmentInfimum δ S := by
    apply le_csInf (alignmentValues_nonempty δ S)
    rintro r ⟨A, hA, rfl⟩
    have h := alignmentInfimum_le hδ (prepend_aligns c hA)
    rw [spCost_cons] at h
    simp only [Rat.cast_add] at h
    change alignmentInfimum δ (prependRows c S) ≤
      (pairTotal (columnVector δ c) : ℝ) + (spCost δ A : ℝ) at h
    linarith
  linarith

theorem pairTotal_add {n : ℕ} (x y : Fin n → Fin n → ℚ) :
    pairTotal (fun i j => x i j + y i j) = pairTotal x + pairTotal y := by
  simp only [pairTotal, ite_add_zero, Finset.sum_add_distrib]

theorem pairTotal_nonneg {n : ℕ} {x : Fin n → Fin n → ℚ}
    (hx : ∀ i j, 0 ≤ x i j) : 0 ≤ pairTotal x := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact hx i j
  · exact le_rfl

theorem projectedTotal_add {n k : ℕ} (f : Fin k → Fin n)
    (x y : Fin n → Fin n → ℚ) :
    projectedTotal f (fun i j => x i j + y i j) =
      projectedTotal f x + projectedTotal f y := by
  simp only [projectedTotal, ite_add_zero, Finset.sum_add_distrib]

theorem projectedTotal_pairCost {n k : ℕ} {α : Type}
    (δ : Option α → Option α → ℚ) (f : Fin k → Fin n)
    (A : Alignment (Fin n) α) :
    projectedTotal f (pairCost δ A) = spCost δ (project f A) := by
  simp only [projectedTotal, spCost, pairCost_project]

theorem closed_pairCost {n : ℕ} {α : Type}
    {δ : Option α → Option α → ℚ} {C : (Fin n → Fin n → ℚ) → Prop}
    (hC : ColumnClosed δ C) (A : Alignment (Fin n) α) : C (pairCost δ A) := by
  induction A with
  | nil =>
    have he : pairCost δ ([] : Alignment (Fin n) α) = fun _ _ => 0 := by
      funext i j
      simp [pairCost]
    rw [he]
    exact hC.zero
  | cons c A ih =>
    have he : pairCost δ (c :: A) =
        fun i j => columnVector δ c i j + pairCost δ A i j := by
      funext i j
      exact pairCost_cons δ c A i j
    rw [he]
    exact hC.add (columnVector δ c) (pairCost δ A) (hC.column c) ih

theorem pairCost_full_feasible {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n)
    {S : Fin n → List α} {A : Alignment (Fin n) α} (hA : Aligns S A) :
    FullProjectionFeasible δ C k f S (pairCost δ A) := by
  refine ⟨closed_pairCost hC A, ?_⟩
  intro p
  rw [projectedTotal_pairCost]
  exact alignmentInfimum_le hδ (project_aligns (f p) hA)

theorem relaxationValues_nonempty {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α) :
    (relaxationValues δ C k f S).Nonempty :=
  ⟨_, pairCost δ (serialAlignment S),
    pairCost_full_feasible hδ hC k f (serialAlignment_aligns S), rfl⟩

theorem relaxationValues_bddBelow {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ}
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α) :
    BddBelow (relaxationValues δ C k f S) := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  have hx0 : 0 ≤ pairTotal x := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact hC.nonneg x hx.1 i j
    · exact le_rfl
  exact_mod_cast hx0

/-- The full relaxation is nonnegative and is bounded by every actual alignment.
In particular, no empty-set or unbounded-infimum convention enters the result. -/
theorem reoptimized_admissible {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α) :
    0 ≤ reoptimizedBound δ C k f S ∧
      reoptimizedBound δ C k f S ≤ alignmentInfimum δ S := by
  constructor
  · apply le_csInf (relaxationValues_nonempty hδ hC k f S)
    rintro r ⟨x, hx, rfl⟩
    exact_mod_cast pairTotal_nonneg (hC.nonneg x hx.1)
  · apply le_csInf (alignmentValues_nonempty δ S)
    rintro r ⟨A, hA, rfl⟩
    exact csInf_le (relaxationValues_bddBelow hC k f S)
      ⟨pairCost δ A, pairCost_full_feasible hδ hC k f hA, rfl⟩

theorem reoptimized_empty {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) :
    reoptimizedBound δ C k f (fun _ => []) = 0 := by
  have hA : Aligns (fun _ : Fin n => ([] : List α)) ([] : Alignment (Fin n) α) := by
    intro i
    rfl
  have h := reoptimized_admissible hδ hC k f (fun _ => [])
  have hu := le_trans h.2 (alignmentInfimum_le hδ hA)
  have hz : spCost δ ([] : Alignment (Fin n) α) = 0 := by simp [spCost, pairCost]
  rw [hz, Rat.cast_zero] at hu
  exact le_antisymm hu h.1

/-- Adding the consumed alignment column maps every successor feasible vector
to a predecessor feasible vector, including all chosen compatibility constraints. -/
theorem full_feasible_prepend {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n)
    (c : Fin n → Option α) (S : Fin n → List α)
    {x : Fin n → Fin n → ℚ} (hx : FullProjectionFeasible δ C k f S x) :
    FullProjectionFeasible δ C k f (prependRows c S)
      (fun i j => columnVector δ c i j + x i j) := by
  refine ⟨hC.add _ _ (hC.column c) hx.1, ?_⟩
  intro p
  have ht := alignmentInfimum_consistent hδ (c ∘ f p) (S ∘ f p)
  have hp := hx.2 p
  rw [projectedTotal_add, Rat.cast_add]
  change alignmentInfimum δ ((prependRows c S) ∘ f p) ≤
    (projectedTotal (f p) (columnVector δ c) : ℝ) + alignmentInfimum δ (S ∘ f p) at ht
  linarith

/-- Unrestricted reoptimization of the full primal relaxation at every suffix
state is consistent. The cone and pattern family stay fixed; optimizers may change. -/
theorem reoptimized_consistent {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n)
    (c : Fin n → Option α) (S : Fin n → List α) :
    reoptimizedBound δ C k f (prependRows c S) ≤
      (pairTotal (columnVector δ c) : ℝ) + reoptimizedBound δ C k f S := by
  have H : reoptimizedBound δ C k f (prependRows c S) -
      (pairTotal (columnVector δ c) : ℝ) ≤ reoptimizedBound δ C k f S := by
    apply le_csInf (relaxationValues_nonempty hδ hC k f S)
    rintro r ⟨x, hx, rfl⟩
    have ht := csInf_le (relaxationValues_bddBelow hC k f (prependRows c S))
      ⟨_, full_feasible_prepend hδ hC k f c S hx, rfl⟩
    change reoptimizedBound δ C k f (prependRows c S) ≤
      (pairTotal (fun i j => columnVector δ c i j + x i j) : ℝ) at ht
    rw [pairTotal_add, Rat.cast_add] at ht
    linarith
  linarith

theorem metric_columnClosed {n : ℕ} {α : Type}
    {δ : Option α → Option α → ℚ} (hδ : MetricScore δ) :
    ColumnClosed (n := n) δ PairMetric := by
  constructor
  · constructor <;> intros <;> simp
  · intro x y hx hy
    constructor
    · intro i j; exact add_nonneg (hx.nonneg i j) (hy.nonneg i j)
    · intro i; simp [hx.self, hy.self]
    · intro i j; rw [hx.symm i j, hy.symm i j]
    · intro i j k
      have h1 := hx.triangle i j k
      have h2 := hy.triangle i j k
      linarith
  · intro c
    exact ⟨fun i j => hδ.nonneg _ _, fun i => hδ.self _,
      fun i j => hδ.symm _ _, fun i j k => hδ.triangle _ _ _⟩
  · intro x hx; exact hx.nonneg

theorem hypermetric_columnClosed {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] :
    ColumnClosed (n := n) (@unitScore α _) HypermetricPairs := by
  have hm := metric_columnClosed (n := n) (@unitScore_metric α _)
  constructor
  · exact ⟨hm.zero, by intro b hb; simp⟩
  · intro x y hx hy
    refine ⟨hm.add x y hx.1 hy.1, ?_⟩
    intro b hb
    simpa only [mul_add, Finset.sum_add_distrib] using add_nonpos (hx.2 b hb) (hy.2 b hb)
  · intro c
    exact ⟨hm.column c, fun b hb => unit_column_hypermetric b hb c⟩
  · intro x hx; exact hx.1.nonneg

/-- The full metric projection relaxation is consistent for every number and
length of sequences, reoptimizing its entire feasible set at each suffix state. -/
theorem metric_reoptimized_consistent {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : MetricScore δ)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n)
    (c : Fin n → Option α) (S : Fin n → List α) :
    reoptimizedBound δ PairMetric k f (prependRows c S) ≤
      (pairTotal (columnVector δ c) : ℝ) + reoptimizedBound δ PairMetric k f S := by
  exact reoptimized_consistent hδ.nonneg (metric_columnClosed hδ) k f c S

/-- The same unrestricted consistency guarantee holds with every integer
hypermetric constraint present simultaneously. -/
theorem hypermetric_reoptimized_consistent {n : ℕ} {α P : Type}
    [Fintype α] [DecidableEq α] (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n)
    (c : Fin n → Option α) (S : Fin n → List α) :
    reoptimizedBound unitScore HypermetricPairs k f (prependRows c S) ≤
      (pairTotal (columnVector unitScore c) : ℝ) +
        reoptimizedBound unitScore HypermetricPairs k f S := by
  exact reoptimized_consistent (@unitScore_metric α _).nonneg hypermetric_columnClosed k f c S

end MetricProjection
