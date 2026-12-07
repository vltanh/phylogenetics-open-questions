module

public import FourPointSNR.Defs

public section

set_option warningAsError false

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

theorem exchangeable_matching_gap_covariance {I : Type*} [Fintype I]
    (w : I → ℝ) (first second third : I → ℝ) (diagonal offDiagonal : ℝ)
    (h₁ : weightedCov w first first = diagonal)
    (h₂ : weightedCov w second second = diagonal)
    (h₃ : weightedCov w third third = diagonal)
    (h₁₂ : weightedCov w first second = offDiagonal)
    (h₂₁ : weightedCov w second first = offDiagonal)
    (h₁₃ : weightedCov w first third = offDiagonal)
    (h₃₁ : weightedCov w third first = offDiagonal)
    (h₂₃ : weightedCov w second third = offDiagonal) :
    weightedCov w (fun u => second u - first u) (fun u => second u - first u) =
        2 * (diagonal - offDiagonal) ∧
    weightedCov w (fun u => third u - first u) (fun u => third u - first u) =
        2 * (diagonal - offDiagonal) ∧
    weightedCov w (fun u => second u - first u) (fun u => third u - first u) =
        diagonal - offDiagonal := by
  sorry

theorem recover_covariance_components (gene site one two : ℝ)
    (h₁ : one = gene + site) (h₂ : two = gene + site / 2) :
    gene = 2 * two - one ∧ site = 2 * (one - two) := by
  sorry

end FourPointSNRChallenge
