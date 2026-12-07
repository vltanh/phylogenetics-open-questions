module

public import FourPointSNR.Defs
import all FourPointSNR.Defs

public section

open scoped BigOperators
open FourPointSNR

namespace FourPointSNRChallenge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem one_site_support (z : Gap) :
    z ∈ gapSupport ↔ ∃ p : StatePattern, siteGap p = z := by
  have hs : Finset.univ.image siteGap = gapSupport := by decide
  rw [← hs]
  simp

theorem strict_decision (x : Fin 6 → ℝ) :
    winsStrictly x ↔ 0 < gapOne x ∧ 0 < gapTwo x := by
  unfold winsStrictly gapOne gapTwo
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem mean_linearCombination {I : Type*} [Fintype I]
    (w : I → ℝ) (x : I → Fin 6 → ℝ) (a : Fin 6 → ℝ) :
    weightedMean w (fun u => linearCombination a (x u)) =
      ∑ i, a i * weightedMean w (fun u => x u i) := by
  unfold weightedMean linearCombination
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro u _
  ring

private theorem center_linearCombination {I : Type*} [Fintype I]
    (w : I → ℝ) (x : I → Fin 6 → ℝ) (a : Fin 6 → ℝ) (u : I) :
    linearCombination a (x u) - weightedMean w (fun v => linearCombination a (x v)) =
      ∑ i, a i * (x u i - weightedMean w (fun v => x v i)) := by
  rw [mean_linearCombination]
  simp only [linearCombination, mul_sub, Finset.sum_sub_distrib]

theorem covariance_projection {I : Type*} [Fintype I]
    (w : I → ℝ) (x : I → Fin 6 → ℝ) (a b : Fin 6 → ℝ) :
    weightedCov w (fun u => linearCombination a (x u))
      (fun u => linearCombination b (x u)) =
        ∑ i, ∑ j, a i * b j * weightedCov w (fun u => x u i) (fun u => x u j) := by
  unfold weightedCov
  simp_rw [center_linearCombination, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  ring

private theorem covariance_sub_sub {I : Type*} [Fintype I]
    (w : I → ℝ) (f g h k : I → ℝ) :
    weightedCov w (fun u => f u - g u) (fun u => h u - k u) =
      weightedCov w f h - weightedCov w f k - weightedCov w g h + weightedCov w g k := by
  have center (a b : I → ℝ) (u : I) :
      a u - b u - weightedMean w (fun v => a v - b v) =
        (a u - weightedMean w a) - (b u - weightedMean w b) := by
    simp only [weightedMean, mul_sub, Finset.sum_sub_distrib]
    ring
  unfold weightedCov
  simp only [center, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Exchangeable matching sums give a gap covariance equal to half its variance. -/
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
  simp only [covariance_sub_sub, h₁, h₂, h₃, h₁₂, h₂₁, h₁₃, h₃₁, h₂₃]
  constructor
  · ring
  constructor <;> ring

/-- One- and two-site locus covariances determine the two component covariances. -/
theorem recover_covariance_components (gene site one two : ℝ)
    (h₁ : one = gene + site) (h₂ : two = gene + site / 2) :
    gene = 2 * two - one ∧ site = 2 * (one - two) := by
  constructor <;> linarith

end FourPointSNRChallenge
