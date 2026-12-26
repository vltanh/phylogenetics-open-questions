module

public import OracleGuide.Main

@[expose] public section

namespace OracleGuideChallenge

open OracleGuide

/-- Theorem 1: exact affine objective, uniqueness and induced columns. -/
theorem affine_optimum (second : Bool) (g₀ gₑ m : ℝ)
    (h₀ : 0 ≤ g₀) (hₑ : 0 ≤ gₑ) (hm : 0 < m) (hg : 2 * m < g₀ + gₑ) :
    (∃ a : OracleGuide.Alignment,
        matchesLabels (witnessGuide second) (canonicalLabels second).1
          (canonicalLabels second).2 (projectedEdges (witnessGuide second) a) ∧
        totalCost g₀ gₑ m (projectedEdges (witnessGuide second) a) = g₀ + gₑ + 2 * m ∧
        projection a = witnessProjection second) ∧
    (∀ x y a, matchesLabels (witnessGuide second) x y a →
      g₀ + gₑ + 2 * m ≤ totalCost g₀ gₑ m a ∧
      (totalCost g₀ gₑ m a = g₀ + gₑ + 2 * m → (x, y) = canonicalLabels second)) ∧
    (∀ x y a, matchesLabels (witnessGuide second) x y (projectedEdges (witnessGuide second) a) →
      totalCost g₀ gₑ m (projectedEdges (witnessGuide second) a) = g₀ + gₑ + 2 * m →
      projection a = witnessProjection second) := by
  exact OracleGuide.affine_optimum second g₀ gₑ m h₀ hₑ hm hg

/-- Theorem 2: a positive-length fit strictly beats both conflicting topologies. -/
theorem profiled_likelihood (second : Bool) :
    ∃ q : Fin 5 → ℝ, interior q ∧
      ∀ T r, T ≠ witnessGuide second → inCube r →
        likelihood T r (witnessProjection second) <
          likelihood (witnessGuide second) q (witnessProjection second) := by
  exact OracleGuide.profiled_likelihood second

/-- Theorem 3: the realized true alignment has positive probability on AB|CD. -/
theorem positive_true_alignment (q : Fin 5 → ℝ) (retain : Fin 4 → ℝ)
    (hq : interior q) (hr : ∀ i, 0 < retain i ∧ retain i < 1) :
    0 < (secondProjection.map (lossColumnProbability .ab q retain)).prod := by
  exact OracleGuide.positive_true_alignment q retain hq hr

/-- Theorem 3: the oracle guide's alignment loses 9 of the 30 true pairs. -/
theorem lost_pairs :
    (homologies secondProjection).card = 30 ∧
      (homologies secondProjection \ homologies firstProjection).card = 9 := by
  exact OracleGuide.lost_pairs

end OracleGuideChallenge
