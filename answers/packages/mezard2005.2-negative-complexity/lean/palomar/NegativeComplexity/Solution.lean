import NegativeComplexity.Defs

set_option autoImplicit false

namespace NegativeComplexityChallenge

open NegativeComplexity

theorem binary_normalizations {d : ℕ} (lambda a b : ℝ) (m : Fin d → ℝ) :
    rawEdge lambda a b / rawEdge lambda 0 0 = edgeWeight lambda a b ∧
      rawVertex lambda m / rawVertex lambda (fun _ => 0) = vertexWeight lambda m := by
  sorry

theorem log_interval (w : ℝ) (N : ℕ) (h : 0 < w) :
    let z := (w - 1) / (w + 1)
    |Real.log w - 2 * ∑ i ∈ Finset.range N, z^(2*i+1) / (2*(i : ℝ)+1)| ≤
      2 * |z|^(2*N+1) / ((2*(N : ℝ)+1) * (1-z^2)) := by
  sorry

theorem explicit_negative :
    consistent trialWeight trialMagnetization ∧
      (∀ a, |trialMagnetization a| < 1) ∧
      -8 / 10^6 < complexity 4 trialLambda trialWeight trialMagnetization ∧
      complexity 4 trialLambda trialWeight trialMagnetization < -7 / 10^6 := by
  sorry

theorem binary_entropy_contraction (m lambda : ℝ) (hm : |m| ≤ 1) (hl : |lambda| ≤ 1) :
    entropyGap (lambda * m) ≤ lambda^2 * entropyGap m := by
  sorry

theorem strict_nonreconstruction (k : ℕ) (lambda : ℝ)
    (hl : |lambda| ≤ 1) (hKS : (k : ℝ) * lambda^2 < 1) :
    (∀ l, information k lambda l ≤ ((k : ℝ) * lambda^2)^l * Real.log 2) ∧
      ¬ reconstructible k lambda := by
  sorry

theorem binary_counterexample :
    consistent trialWeight trialMagnetization ∧
      complexity 4 trialLambda trialWeight trialMagnetization < 0 ∧
      ¬ reconstructible 4 trialLambda := by
  sorry

theorem sixth_order {A : Type} [Fintype A] (k : ℕ) (lambda : ℝ)
    (w X : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hMass : ∑ a, w a = 1)
    (hMean : ∑ a, w a * X a = 0) :
    ∃ C epsilon : ℝ, 0 ≤ C ∧ 0 < epsilon ∧ ∀ t : ℝ, |t| < epsilon →
      |complexity k lambda w (fun a => t * X a) -
        quarticTerm k lambda (moment w X 2) * t^4 -
        sixthTerm k lambda (moment w X 2) (moment w X 3) * t^6| ≤ C * |t|^8 := by
  sorry

theorem all_branching_factors (k : ℕ) (hk : 2 ≤ k) :
    ∃ (r : ℕ) (lambda t : ℚ), 0 < lambda ∧ 0 < t ∧
      (k : ℝ) * (lambda : ℝ)^2 < 1 ∧
      consistent (skewWeight r) (skewMagnetization r t) ∧
      (∀ a, |skewMagnetization r t a| < 1) ∧
      complexity k lambda (skewWeight r) (skewMagnetization r t) < 0 ∧
      ¬ reconstructible k lambda := by
  sorry

theorem color_invariant_repair {A : Type} [Fintype A] (k : ℕ) (lambda : ℝ)
    (w m : A → ℝ) (hl : |lambda| ≤ 1)
    (hc : consistent w m) (hs : colorInvariant w m) :
    complexity k lambda w m = complexity k (-lambda) w m ∧
      (complexity k lambda w m < 0 → reconstructible k lambda) := by
  sorry

end NegativeComplexityChallenge
