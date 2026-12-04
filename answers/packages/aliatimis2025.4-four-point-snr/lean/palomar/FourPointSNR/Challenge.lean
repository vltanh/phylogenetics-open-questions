import FourPointSNR.Defs

open scoped BigOperators
open FourPointSNR

namespace FourPointSNRChallenge

theorem one_site_support (z : Gap) :
    z ∈ gapSupport ↔ ∃ p : StatePattern, siteGap p = z := by
  sorry

theorem strict_decision (x : Fin 6 → ℝ) :
    winsStrictly x ↔ 0 < gapOne x ∧ 0 < gapTwo x := by
  sorry

theorem covariance_projection {I : Type*} [Fintype I]
    (w : I → ℝ) (x : I → Fin 6 → ℝ) (a b : Fin 6 → ℝ) :
    weightedCov w (fun u => linearCombination a (x u))
      (fun u => linearCombination b (x u)) =
        ∑ i, ∑ j, a i * b j * weightedCov w (fun u => x u i) (fun u => x u j) := by
  sorry

end FourPointSNRChallenge
