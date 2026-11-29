module

public import MetricProjection.Witness
public import MetricProjection.HypermetricWitness
public import MetricProjection.ColumnWitness

@[expose] public section

namespace MetricProjectionChallenge

open scoped BigOperators

open MetricProjection

variable {I J α R E V K : Type} [Fintype R] [Fintype E]

theorem pairCost_metric {δ : Option α → Option α → ℚ} (hδ : MetricScore δ)
    (A : Alignment I α) : PairMetric (pairCost δ A) := by
  exact MetricProjection.pairCost_metric hδ A

theorem certificate_bound {a : R → E → ℚ} {w : E → ℚ} {weights : R → ℚ}
    (h : Certificate a w weights) {b : R → ℚ} {x : E → ℚ}
    (hx : ∀ e, 0 ≤ x e) (hb : ∀ r, b r ≤ ∑ e, a r e * x e) :
    ∑ r, weights r * b r ≤ ∑ e, w e * x e := by
  exact MetricProjection.certificate_bound h hx hb

theorem certificate_consistent {a : R → E → ℚ} {w : E → ℚ} {weights : R → ℚ}
    (h : Certificate a w weights) {h₀ h₁ : R → ℚ} {c : E → ℚ}
    (hc : ∀ e, 0 ≤ c e)
    (step : ∀ r, h₀ r ≤ (∑ e, a r e * c e) + h₁ r) :
    ∑ r, weights r * h₀ r ≤ (∑ e, w e * c e) + ∑ r, weights r * h₁ r := by
  exact MetricProjection.certificate_consistent h hc step

theorem maximum_consistent [DecidableEq K] (C : Finset K) (hne : C.Nonempty)
    (H₀ H₁ : K → ℚ) (cost : ℚ)
    (h : ∀ k ∈ C, H₀ k ≤ cost + H₁ k) :
    C.sup' hne H₀ ≤ cost + C.sup' hne H₁ := by
  exact MetricProjection.maximum_consistent C hne H₀ H₁ cost h

theorem potential_bound {n L : ℕ} {α : Type} {δ : Option α → Option α → ℚ}
    {S : Fin n → List α} {φ : GridState n L → ℚ}
    (hφ : ValidPotential δ S φ) {s : GridState n L} {ms : List (Move n)}
    (hA : GridAlignment S s ms) : φ s ≤ pathCost δ S s ms := by
  exact MetricProjection.potential_bound hφ hA

theorem pair_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (witnessSequences ∘ pairPatterns p) (zeroState 2 3) ms →
      pairValues p ≤ pathCost unitScore (witnessSequences ∘ pairPatterns p)
        (zeroState 2 3) ms) ∧
    ∃ ms, GridAlignment (witnessSequences ∘ pairPatterns p) (zeroState 2 3) ms ∧
      pathCost unitScore (witnessSequences ∘ pairPatterns p) (zeroState 2 3) ms =
        pairValues p := by
  exact MetricProjection.pair_optimal p

theorem triple_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (witnessSequences ∘ triplePatterns p) (zeroState 3 3) ms →
      tripleValues p ≤ pathCost unitScore (witnessSequences ∘ triplePatterns p)
        (zeroState 3 3) ms) ∧
    ∃ ms, GridAlignment (witnessSequences ∘ triplePatterns p) (zeroState 3 3) ms ∧
      pathCost unitScore (witnessSequences ∘ triplePatterns p) (zeroState 3 3) ms =
        tripleValues p := by
  exact MetricProjection.triple_optimal p

theorem strict_witness :
    (ProjectionFeasible plainVector ∧ (∑ p, plainVector p) = 17) ∧
    (∀ v, ProjectionFeasible v → 17 ≤ ∑ p, v p) ∧
    (MetricFeasible metricVector ∧ (∑ p, metricVector p) = 18) ∧
    (∀ v, MetricFeasible v → 18 ≤ ∑ p, v p) ∧
    (∀ ms, GridAlignment witnessSequences (zeroState 5 3) ms →
      18 ≤ pathCost unitScore witnessSequences (zeroState 5 3) ms) ∧
    (GridAlignment witnessSequences (zeroState 5 3) witnessPath ∧
      pathCost unitScore witnessSequences (zeroState 5 3) witnessPath = 18) := by
  exact MetricProjection.strict_witness

theorem unit_pairCost_hypermetric {I α : Type} [Fintype I] [Fintype α]
    [DecidableEq α] (b : I → ℤ) (hb : ∑ i, b i = 1) (A : Alignment I α) :
    (∑ i, ∑ j, (b i : ℚ) * (b j : ℚ) * pairCost unitScore A i j) ≤ 0 := by
  exact MetricProjection.unit_pairCost_hypermetric b hb A

theorem reoptimized_admissible {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α) :
    0 ≤ reoptimizedBound δ C k f S ∧
      reoptimizedBound δ C k f S ≤ alignmentInfimum δ S := by
  exact MetricProjection.reoptimized_admissible hδ hC k f S

theorem reoptimized_empty {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) :
    reoptimizedBound δ C k f (fun _ => []) = 0 := by
  exact MetricProjection.reoptimized_empty hδ hC k f

theorem reoptimized_consistent {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n)
    (c : Fin n → Option α) (S : Fin n → List α) :
    reoptimizedBound δ C k f (prependRows c S) ≤
      (pairTotal (columnVector δ c) : ℝ) + reoptimizedBound δ C k f S := by
  exact MetricProjection.reoptimized_consistent hδ hC k f c S

theorem metric_columnClosed {n : ℕ} {α : Type}
    {δ : Option α → Option α → ℚ} (hδ : MetricScore δ) :
    ColumnClosed (n := n) δ PairMetric := by
  exact MetricProjection.metric_columnClosed hδ

theorem hypermetric_columnClosed {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] :
    ColumnClosed (n := n) (@unitScore α _) HypermetricPairs := by
  exact MetricProjection.hypermetric_columnClosed

theorem aligns_iff_grid {n L : ℕ} {α : Type} (S : Fin n → List α)
    (hL : ∀ i, (S i).length ≤ L) (A : Alignment (Fin n) α) :
    Aligns S A ↔ ∃ ms, GridAlignment S (zeroState n L) ms ∧
      columns S (zeroState n L) ms = A := by
  exact MetricProjection.aligns_iff_grid S hL A

theorem metric_grid_consistent {n L : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : MetricScore δ)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α)
    (hL : ∀ i, (S i).length ≤ L) (s : GridState n L) (m : Move n)
    (hm : Legal S s m) :
    reoptimizedBound δ PairMetric k f (suffixRows S s) ≤
      (columnCost δ S s m : ℝ) +
        reoptimizedBound δ PairMetric k f (suffixRows S (advance s m)) := by
  exact MetricProjection.metric_grid_consistent hδ k f S hL s m hm

theorem hypermetric_grid_consistent {n L : ℕ} {α P : Type}
    [Fintype α] [DecidableEq α] (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n)
    (S : Fin n → List α) (hL : ∀ i, (S i).length ≤ L)
    (s : GridState n L) (m : Move n) (hm : Legal S s m) :
    reoptimizedBound unitScore HypermetricPairs k f (suffixRows S s) ≤
      (columnCost unitScore S s m : ℝ) +
        reoptimizedBound unitScore HypermetricPairs k f (suffixRows S (advance s m)) := by
  exact MetricProjection.hypermetric_grid_consistent k f S hL s m hm

theorem column_witness_optimal :
    (∀ A, Aligns witnessSequences A → 18 ≤ spCost unitScore A) ∧
    ∃ A, Aligns witnessSequences A ∧ spCost unitScore A = 18 := by
  exact MetricProjection.column_witness_optimal

theorem column_hypermetric_witness_optimal :
    (∀ A, Aligns HyperWitness.witnessSequences A → 14 ≤ spCost unitScore A) ∧
    ∃ A, Aligns HyperWitness.witnessSequences A ∧ spCost unitScore A = 14 := by
  exact MetricProjection.column_hypermetric_witness_optimal

end MetricProjectionChallenge

namespace MetricProjectionChallenge.HyperWitness

open scoped BigOperators

open MetricProjection (Alignment GridAlignment GridState Move zeroState pathCost unitScore PairMetric)
open MetricProjection.HyperWitness

theorem pair_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.pairPatterns p) (zeroState 2 2) ms →
      MetricProjection.HyperWitness.pairValues p ≤ pathCost unitScore (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.pairPatterns p)
        (zeroState 2 2) ms) ∧
    ∃ ms, GridAlignment (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.pairPatterns p) (zeroState 2 2) ms ∧
      pathCost unitScore (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.pairPatterns p) (zeroState 2 2) ms =
        MetricProjection.HyperWitness.pairValues p := by
  exact MetricProjection.HyperWitness.pair_optimal p

theorem triple_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.triplePatterns p) (zeroState 3 2) ms →
      MetricProjection.HyperWitness.tripleValues p ≤ pathCost unitScore (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.triplePatterns p)
        (zeroState 3 2) ms) ∧
    ∃ ms, GridAlignment (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.triplePatterns p) (zeroState 3 2) ms ∧
      pathCost unitScore (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.triplePatterns p) (zeroState 3 2) ms =
        MetricProjection.HyperWitness.tripleValues p := by
  exact MetricProjection.HyperWitness.triple_optimal p

theorem five_hypermetric_certificate (x : Fin 5 → Fin 5 → ℚ)
    (h01 : 1 ≤ x 0 1) (h02 : 2 ≤ x 0 2) (h12 : 1 ≤ x 1 2)
    (h13 : 1 ≤ x 1 3) (h14 : 2 ≤ x 1 4)
    (h034 : 4 ≤ x 0 3 + x 0 4 + x 3 4)
    (h234 : 4 ≤ x 2 3 + x 2 4 + x 3 4)
    (hp : x 0 2 + x 1 3 + x 1 4 + x 3 4 ≤
      x 0 1 + x 0 3 + x 0 4 + x 1 2 + x 2 3 + x 2 4) :
    40 ≤ 3 * (x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 1 2 +
      x 1 3 + x 1 4 + x 2 3 + x 2 4 + x 3 4) := by
  exact MetricProjection.HyperWitness.five_hypermetric_certificate x h01 h02 h12 h13 h14 h034 h234 hp

theorem unit_pathCost_integral {n L : ℕ} {α : Type} [DecidableEq α]
    (S : Fin n → List α) (s : GridState n L) (ms : List (Move n)) :
    ∃ N : ℕ, pathCost unitScore S s ms = (N : ℚ) := by
  exact MetricProjection.HyperWitness.unit_pathCost_integral S s ms

theorem strict_hypermetric_witness :
    (MetricProjection.HyperWitness.ProjectionFeasible MetricProjection.HyperWitness.metricVector ∧ PairMetric (MetricProjection.HyperWitness.pairVector MetricProjection.HyperWitness.metricVector) ∧
      (∑ p, MetricProjection.HyperWitness.metricVector p) = 13) ∧
    (∀ v, MetricProjection.HyperWitness.ProjectionFeasible v → 13 ≤ ∑ p, v p) ∧
    (∀ ms, GridAlignment MetricProjection.HyperWitness.witnessSequences (zeroState 5 2) ms →
      14 ≤ pathCost unitScore MetricProjection.HyperWitness.witnessSequences (zeroState 5 2) ms) ∧
    (GridAlignment MetricProjection.HyperWitness.witnessSequences (zeroState 5 2) MetricProjection.HyperWitness.witnessPath ∧
      pathCost unitScore MetricProjection.HyperWitness.witnessSequences (zeroState 5 2) MetricProjection.HyperWitness.witnessPath = 14) := by
  exact MetricProjection.HyperWitness.strict_hypermetric_witness

theorem full_hypermetric_relaxation :
    (MetricProjection.HyperWitness.ProjectionFeasible MetricProjection.HyperWitness.hyperVector ∧ PairMetric (MetricProjection.HyperWitness.pairVector MetricProjection.HyperWitness.hyperVector) ∧
      MetricProjection.HyperWitness.HypermetricFeasible MetricProjection.HyperWitness.hyperVector ∧ (∑ p, MetricProjection.HyperWitness.hyperVector p) = 40/3) ∧
    (∀ v, MetricProjection.HyperWitness.ProjectionFeasible v → PairMetric (MetricProjection.HyperWitness.pairVector v) →
      MetricProjection.HyperWitness.HypermetricFeasible v → 40/3 ≤ ∑ p, v p) := by
  exact MetricProjection.HyperWitness.full_hypermetric_relaxation

end MetricProjectionChallenge.HyperWitness
