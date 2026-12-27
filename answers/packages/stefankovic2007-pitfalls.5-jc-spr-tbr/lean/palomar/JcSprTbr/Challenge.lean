module

public import JcSprTbr.Defs

set_option autoImplicit false

public section

namespace JcSprTbr

open scoped BigOperators
open Classical

theorem star_positive (y : Pattern) : 0 < star y := by
  sorry

theorem gram_quadratic_form (T : Topology) (u : Weights) :
    (∑ i, ∑ j, u i * gram T i j * u j) =
      ∑ y, (∑ i, u i * jacobian T i y)^2 / star y := by
  sorry

theorem constrained_optimality (T : Topology) (h : Weights)
    (h₅ : 0 ≤ h 5) (h₆ : 0 ≤ h 6)
    (hKKT : ∀ i : Coord,
      let g := normal T i - ∑ j, gram T i j * h j
      if i = 5 ∨ i = 6 then g ≤ 0 ∧ g * h i = 0 else g = 0) :
    coefficient T = (∑ i, normal T i * h i) - (∑ i, ∑ j, h i * gram T i j * h j) / 2 := by
  sorry

theorem peaks_not_one_tbr : ¬ tbrCompatible peakA peakB := by
  sorry

theorem tbr_compatible_symm {T U : Topology} (h : tbrCompatible T U) :
    tbrCompatible U T := by
  sorry

theorem tabulated_gap (T : Topology) (hT : T ≠ peakA) (hU : T ≠ peakB) :
    tabulatedCoefficient T < 3606 ∧
      3724 < min (tabulatedCoefficient peakA) (tabulatedCoefficient peakB) := by
  sorry

theorem population_gap_of_uniform_error (L : Topology → ℝ) (base x K : ℝ)
    (hx : 0 < x) (hSmall : 2*K*x^2 < 3724-3606)
    (hExpansion : ∀ T, |L T - base - x^4*tabulatedCoefficient T| ≤ K*x^6)
    (T : Topology) (hA : T ≠ peakA) (hB : T ≠ peakB) :
    L T < min (L peakA) (L peakB) := by
  sorry

theorem empirical_score_bounds (D Dhat Q : Law) (eta : ℝ)
    (_hEta : 0 ≤ eta ∧ eta < 1)
    (_hD : ∀ y, 0 < D y)
    (hRel : ∀ y, (1 - eta) * D y ≤ Dhat y ∧ Dhat y ≤ (1 + eta) * D y)
    (hQ : ∀ y, 0 < Q y ∧ Q y ≤ 1) :
    (1 + eta) * score D Q ≤ score Dhat Q ∧ score Dhat Q ≤ (1 - eta) * score D Q := by
  sorry

theorem step_power_kernel (K : Kernel) (hK : isKernel K) (n : ℕ) :
    isKernel (stepPower K n) := by
  sorry

theorem stationary_escape (K : Kernel) (pi : TopologyLaw) (hK : isKernel K)
    (hPi : isStationary K pi) (hMoves : ∀ T U, 0 < K T U → tbrCompatible T U)
    (T : Topology) (hPeak : T = peakA ∨ T = peakB) (hPos : 0 < pi T) (t : ℕ) :
    1 - pi T - (t : ℝ) * remaining pi / pi T ≤ totalVariation (stepPower K t T) pi := by
  sorry

theorem finite_mixing_barrier (K : Kernel) (pi : TopologyLaw) (hK : isKernel K)
    (hPi : isStationary K pi) (hMoves : ∀ T U, 0 < K T U → tbrCompatible T U)
    (hPeaks : 0 < min (pi peakA) (pi peakB)) (N t : ℕ) (c : ℝ) (_hc : 0 < c)
    (hRatio : remaining pi / min (pi peakA) (pi peakB) ≤ Real.exp (-c * N))
    (hTime : 4 * (t : ℝ) < Real.exp (c * N)) :
    ∃ T, 1 / 4 < totalVariation (stepPower K t T) pi := by
  sorry

end JcSprTbr
