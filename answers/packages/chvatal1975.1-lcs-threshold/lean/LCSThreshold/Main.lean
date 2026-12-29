import LCSThreshold.Defs

open Filter LCSThreshold

namespace LCSThresholdChallenge

theorem one_bit_lipschitz {n : ℕ} (x x' y : Word n) (h : oneBitApart x x') :
    |(lcs x y : ℝ) - (lcs x' y : ℝ)| ≤ 1 := by
  sorry

theorem constant_is_limit :
    Tendsto normalizedExpectation atTop (nhds lcsConstant) := by
  sorry

theorem finite_threshold_witness (r : ℝ) :
    r < lcsConstant ↔ ∃ n : ℕ, 0 < n ∧ r < normalizedExpectation n := by
  sorry

theorem optimal_score_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (t : ℝ) (ht : 0 ≤ t) :
    uniformProbability (fun a : Sample n m =>
      normalizedExpectation n + t ≤ optimalScore a) ≤
        Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) := by
  sorry

theorem feasible_score_threshold {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (score : Sample n m → ℝ) (hscore : ∀ a, score a ≤ optimalScore a)
    (r t : ℝ) (ht : 0 ≤ t) (hnull : lcsConstant ≤ r) :
    uniformProbability (fun a : Sample n m => r + t ≤ score a) ≤
      Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) := by
  sorry

theorem lower_confidence_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (score : Sample n m → ℝ) (hscore : ∀ a, score a ≤ optimalScore a)
    (t : ℝ) (ht : 0 ≤ t) :
    uniformProbability (fun a : Sample n m => lcsConstant < score a - t) ≤
      Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) := by
  sorry

theorem fixed_design_error (hnull : lcsConstant ≤ (4 / 5 : ℝ)) :
    uniformProbability (fun a : Sample 8192 256 =>
      (4 / 5 : ℝ) + 1 / 250 ≤ optimalScore a) ≤ Real.exp (-(524288 / 15625 : ℝ)) := by
  sorry

end LCSThresholdChallenge
