module

public import TopologyRecovery.Model

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TopologyRecovery

theorem compatible_block_union {L : Type*} [DecidableEq L] {k : ℕ}
    (children : Fin k → Clade L) (known : Clade L)
    (cover : known ⊆ vertexUnion children Finset.univ)
    (allOrNone : ∀ j, Disjoint known (children j) ∨ children j ⊆ known) :
    ∃ localClade : Finset (Fin k), known = vertexUnion children localClade := by
  sorry

theorem unique_positive_tripod_score (length : Fin 3 → ℝ)
    (nonnegative : ∀ page, 0 ≤ length page) {j k : Fin 3}
    (positiveJ : 0 < tripodScore length j) (positiveK : 0 < tripodScore length k) : j = k := by
  sorry

theorem collapsed_factor_excludes_positive_score (loss : ℝ → ℝ) (score : ℝ)
    (derivative : HasDerivWithinAt loss (-2 * score) (Set.Ici 0) 0)
    (minimum : ∀ t, 0 ≤ t → loss 0 ≤ loss t) : score ≤ 0 := by
  sorry

theorem refinement_implies_positive_score (loss : ℝ → ℝ) (score point : ℝ)
    (convexBound : ∀ t, 0 ≤ t → loss 0 - 2 * score * t + t ^ 2 ≤ loss t)
    (pointPositive : 0 < point) (minimum : loss point ≤ loss 0) : 0 < score := by
  sorry

theorem topology_error_event_inclusion {Ω V : Type*}
    (wrong outside : Ω → ℕ → Prop) (foldWrong : V → Ω → ℕ → Prop) (n : ℕ)
    (localReduction : ∀ x m, wrong x m → ¬ outside x m → ∃ v, foldWrong v x m) :
    everAfter wrong n ⊆ everAfter outside n ∪ ⋃ v, everAfter (foldWrong v) n := by
  sorry

theorem topology_error_union_bound {Ω V : Type*}
    [MeasurableSpace Ω] [Fintype V] (μ : Measure Ω)
    (wrong outside : Ω → ℕ → Prop) (foldWrong : V → Ω → ℕ → Prop) (n : ℕ)
    (localReduction : ∀ x m, wrong x m → ¬ outside x m → ∃ v, foldWrong v x m)
    (riskBudget : ℝ≥0∞) (foldBudget : V → ℝ≥0∞)
    (chartBound : μ (everAfter outside n) ≤ riskBudget)
    (foldBound : ∀ v, μ (everAfter (foldWrong v) n) ≤ foldBudget v) :
    μ (everAfter wrong n) ≤ riskBudget + ∑ v, foldBudget v := by
  sorry

theorem product_map_likelihood {V : Type*} [Fintype V]
    (weight : V → Bool → ℝ) (nonnegative : ∀ v bit, 0 ≤ weight v bit)
    (best : V → Bool) (pointwiseBest : ∀ v bit, weight v bit ≤ weight v (best v)) :
    ∀ candidate : V → Bool,
      (∏ v, weight v (candidate v)) ≤ ∏ v, weight v (best v) := by
  sorry

theorem affinity_lower_bound {ι : Type*} (states : Finset ι) (left right : ι → ℝ)
    (leftNonnegative : ∀ i ∈ states, 0 ≤ left i)
    (rightNonnegative : ∀ i ∈ states, 0 ≤ right i)
    (leftMass : ∑ i ∈ states, left i = 1)
    (rightMass : ∑ i ∈ states, right i = 1) :
    (∑ i ∈ states, Real.sqrt (left i * right i)) ^ 2 / 4 ≤
      (∑ i ∈ states, min (left i) (right i)) / 2 := by
  sorry

theorem affinity_moment_lower_bound (n : ℕ) (p : ℝ)
    (halfLe : 1 / 2 ≤ p) (leOne : p ≤ 1) :
    (4 * p * (1 - p)) ^ n / 4 ≤ oneFactorError n p := by
  sorry

theorem exact_crossing_reflection (n : ℕ) (p : ℝ)
    (positive : 0 < p) (_lessOne : p < 1) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => n < 2 * k),
      binomialMass n k p * ((1 - p) / p) ^ (2 * k - n)) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 2 * k < n), binomialMass n k p := by
  sorry

theorem mixed_direction_witness :
    (3 / 10 : ℝ) - 2 / 5 < 0 ∧ (2 / 5 : ℝ) - 2 * (3 / 10) < 0 ∧
      0 < 3 / (5 * Real.sqrt 2) - 2 / 5 := by
  sorry

end TopologyRecovery
