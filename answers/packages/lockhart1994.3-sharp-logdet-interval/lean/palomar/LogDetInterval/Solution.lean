module

public import LogDetInterval.Main

@[expose] public section

namespace LogDetIntervalChallenge

open LogDetInterval

/-- Equation (1). Corrected LogDet is the sum of determinant lengths on both paths. -/
theorem corrected_logdet_path {n : ℕ} (p : State n → ℝ)
    (hp : PositiveDistribution p) (left right : List (Generator n)) :
    unscaledCorrectedLogDet p (jointFromPaths p left right) =
      pathLength left + pathLength right := by
  exact LogDetInterval.corrected_logdet_path p hp left right

/-- Theorem 1. Exact product of closed intervals, with reversible realization. -/
theorem attainable_tree_counts {n : ℕ} {E : Type} [Fintype E]
    (p : State n → ℝ) (hp : PositiveDistribution p) (lo hi : ℝ)
    (extrema : PairExtrema p lo hi) (d c : E → ℝ) (hd : ∀ e, 0 ≤ d e) :
    ((∃ q : E → Generator n, ∀ e, StationaryGenerator p (q e) ∧
      determinantLength (q e) = d e ∧ changeCount p (q e) = c e) ↔
        ∀ e, d e * lo ≤ c e ∧ c e ≤ d e * hi) ∧
    ((∀ e, d e * lo ≤ c e ∧ c e ≤ d e * hi) →
      ∃ q : E → Generator n, ∀ e, StationaryGenerator p (q e) ∧
        Reversible p (q e) ∧ determinantLength (q e) = d e ∧
        changeCount p (q e) = c e) := by
  exact LogDetInterval.attainable_tree_counts p hp lo hi extrema d c hd

/-- Theorem 1. Exact local interval with strictly positive off-diagonal rates. -/
theorem attainable_strict_counts {n : ℕ} (p : State n → ℝ)
    (hp : PositiveDistribution p) (lo hi d c : ℝ) (extrema : PairExtrema p lo hi) :
    (∃ q : Generator n, StationaryGenerator p q ∧ PositiveRates q ∧
      determinantLength q = d ∧ changeCount p q = c) ↔
      0 < d ∧ ((lo = hi ∧ c = d * lo) ∨ (d * lo < c ∧ c < d * hi)) := by
  exact LogDetInterval.attainable_strict_counts p hp lo hi d c extrema

/-- Theorem 2. A positive length determines the count exactly for two states or uniform frequencies. -/
theorem count_identified_iff {n : ℕ} (p : State n → ℝ)
    (hp : PositiveDistribution p) (d : ℝ) (hd : 0 < d) :
    (∀ q r : Generator n, StationaryGenerator p q → StationaryGenerator p r →
      determinantLength q = d → determinantLength r = d →
      changeCount p q = changeCount p r) ↔ n = 0 ∨ Uniform p := by
  exact LogDetInterval.count_identified_iff p hp d hd

end LogDetIntervalChallenge
