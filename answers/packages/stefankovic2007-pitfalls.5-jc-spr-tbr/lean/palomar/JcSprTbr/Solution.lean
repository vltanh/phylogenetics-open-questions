import JcSprTbr.Defs

set_option autoImplicit false

namespace JcSprTbrChallenge

open JcSprTbr

theorem mixture_drift :
    ∃ K x₀ : ℝ, 0 ≤ K ∧ 0 < x₀ ∧ ∀ x : ℝ, 0 ≤ x → x ≤ x₀ →
      ∀ y, |mixture x y - star y - x^2 * drift y| ≤ K * x^4 := by
  sorry

theorem constrained_coefficients (T : Topology) : coefficient T = tabulatedCoefficient T := by
  sorry

theorem profile_error (T : Topology) :
    ∃ K x₀ : ℝ, 0 ≤ K ∧ 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x < x₀ →
      |bestScore (mixture x) T - score (mixture x) star - x^4 * coefficient T| ≤ K * x^6 := by
  sorry

theorem population_gap :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x < x₀ →
      ∀ T, T ≠ peakA → T ≠ peakB →
      bestScore (mixture x) T < min (bestScore (mixture x) peakA)
        (bestScore (mixture x) peakB) := by
  sorry

theorem peaks_not_one_tbr : ¬ tbrCompatible peakA peakB := by
  sorry

theorem empirical_score_bounds (D Dhat Q : Law) (eta : ℝ)
    (hEta : 0 ≤ eta ∧ eta < 1)
    (hD : ∀ y, 0 < D y)
    (hRel : ∀ y, (1 - eta) * D y ≤ Dhat y ∧ Dhat y ≤ (1 + eta) * D y)
    (hQ : ∀ y, 0 < Q y ∧ Q y ≤ 1) :
    (1 + eta) * score D Q ≤ score Dhat Q ∧ score Dhat Q ≤ (1 - eta) * score D Q := by
  sorry

theorem stationary_escape (K : Kernel) (pi : TopologyLaw) (hK : isKernel K)
    (hPi : isStationary K pi) (hMoves : ∀ T U, 0 < K T U → tbrCompatible T U)
    (T : Topology) (hPeak : T = peakA ∨ T = peakB) (hPos : 0 < pi T) (t : ℕ) :
    1 - pi T - (t : ℝ) * remaining pi / pi T ≤ totalVariation (stepPower K t T) pi := by
  sorry

theorem finite_mixing_barrier (K : Kernel) (pi : TopologyLaw) (hK : isKernel K)
    (hPi : isStationary K pi) (hMoves : ∀ T U, 0 < K T U → tbrCompatible T U)
    (hPeaks : 0 < min (pi peakA) (pi peakB)) (N t : ℕ) (c : ℝ) (hc : 0 < c)
    (hRatio : remaining pi / min (pi peakA) (pi peakB) ≤ Real.exp (-c * N))
    (hTime : 4 * (t : ℝ) < Real.exp (c * N)) :
    ∃ T, 1 / 4 < totalVariation (stepPower K t T) pi := by
  sorry

end JcSprTbrChallenge
