import BHCertified.Defs

open scoped BigOperators Topology
set_option autoImplicit false

namespace BHCertifiedChallenge

open BHCertified

/-- Theorem 1, normalized cap is stochastic, with scale bounded by the row width. -/
theorem normalized_cap_row {K : Type} [Fintype K] [DecidableEq K]
    (lo hi p : K → ℝ) (delta : ℝ) (hcell : cellRow lo hi p)
    (hwidth : ∀ i, hi i - lo i ≤ delta) :
    simplex (normalizedCap lo hi) ∧
      (∀ i, p i ≤ (∑ j, effectiveCap lo hi j) * normalizedCap lo hi i) ∧
      (∑ j, effectiveCap lo hi j) ≤ 1 + (Fintype.card K : ℝ)*delta := by
  sorry

/-- Theorem 1, probability bound simultaneous across all leaf patterns. -/
theorem pattern_domination {V E X K : Type} [Fintype V] [Fintype E] [Fintype K]
    (T : Tree V E X) (p q : Parameters E K) (hp : stochastic p) (hq : stochastic q)
    (A : ℝ) (B : E → ℝ) (hA : 0 ≤ A) (hB : ∀ e, 0 ≤ B e)
    (hdom : dominated p q A B) (s : X → K) :
    patternProb T p s ≤ (A * ∏ e, B e) * patternProb T q s := by
  sorry

/-- The maximizing sorted fill used at each row of the pruning recursion. -/
theorem greedy_row_maximum {k : ℕ} (lo hi values p : Fin k → ℝ)
    (hcell : cellRow lo hi p) (hlo : ∀ i, 0 ≤ lo i)
    (hsort : Antitone values) :
    cellRow lo hi (greedyRow lo hi) ∧
      (∑ i, p i * values i) ≤ ∑ i, greedyRow lo hi i * values i := by
  sorry

/-- The finite-grid lower witness uses one scale for each stochastic row. -/
theorem positive_grid_rounding {K : Type} [Fintype K]
    (D : ℕ) (hD : 0 < D) (p : K → ℝ) (hp : simplex p) :
    ∃ q : K → ℕ, (∑ i, q i) = D+Fintype.card K ∧
      (∀ i, 0 < q i ∧ (D : ℝ)*p i ≤ (q i : ℝ)) := by
  sorry

/-- Lemma 1, strict local optima and distinct values on the binary tripod. -/
theorem binary_pivot_optima (a b c : ℝ)
    (ha : c < b) (hb : b < a) (hc : 0 < c) (hs : a+b+c < 1) :
    (∀ leaf, strictLocal (weightedLikelihood (frustrated a b c))
      (pivot (frustrated a b c) leaf)) ∧
    weightedLikelihood (frustrated a b c) (pivot (frustrated a b c) 2) <
      weightedLikelihood (frustrated a b c) (pivot (frustrated a b c) 1) ∧
    weightedLikelihood (frustrated a b c) (pivot (frustrated a b c) 1) <
      weightedLikelihood (frustrated a b c) (pivot (frustrated a b c) 0) := by
  sorry

/-- Theorem 3, block-segregated four-state data yield unequal strict local maxima. -/
theorem four_state_local_optima (a b c : ℝ)
    (ha : c < b) (hb : b < a) (hc : 0 < c) (hs : a+b+c < 1) :
    ∃ p q : Tripod 4,
      strictLocal (weightedLikelihood (twoBlocks a b c)) p ∧
      strictLocal (weightedLikelihood (twoBlocks a b c)) q ∧
      weightedLikelihood (twoBlocks a b c) q < weightedLikelihood (twoBlocks a b c) p := by
  sorry

/-- Theorem 3, strict objective separation survives small full-support data smoothing. -/
theorem smoothed_unequal_local_optima (a b c : ℝ)
    (ha : c < b) (hb : b < a) (hc : 0 < c) (hs : a+b+c < 1) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon < eta →
      ∃ p q : Tripod 4, valid p ∧ valid q ∧
        IsLocalMaxOn (weightedLikelihood (smoothed a b c epsilon)) {z | valid z} p ∧
        IsLocalMaxOn (weightedLikelihood (smoothed a b c epsilon)) {z | valid z} q ∧
        weightedLikelihood (smoothed a b c epsilon) q <
          weightedLikelihood (smoothed a b c epsilon) p := by
  sorry

end BHCertifiedChallenge
