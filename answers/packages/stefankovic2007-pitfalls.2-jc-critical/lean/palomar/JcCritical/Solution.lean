import JcCritical.Defs

set_option autoImplicit false

namespace JcCriticalChallenge

open JcCritical

theorem normal_signs_and_root (C : ℝ) (hC : inRange C) :
    0 < normalSquare C ∧ normalCross C < 0 ∧
    normalOffset C 0 = normalOffset C 1 ∧ normalOffset C 0 < 0 ∧
    -normalOffset C 0 < normalOffset C 2 ∧
    leadingBeta C = (normalOffset C 2 - normalOffset C 0) /
      (normalSquare C - normalCross C) ∧ 0 < rootDerivative C := by
  sorry

theorem topology_profile (C M : ℝ) (hC : inRange C) (hM : 0 < M) :
    ∃ K e : ℝ, 0 ≤ K ∧ 0 < e ∧
    ∀ (i : Topology) (z beta : ℝ), 0 < z → z < e → 0 ≤ beta → beta ≤ M →
      |bestScore (dataLaw C z beta) i - logScore (dataLaw C z beta) (star C) -
       z^2 * profileTerm C beta i| ≤ K * z^3 := by
  sorry

theorem large_alpha_order (C : ℝ) (hC : inRange C) :
    ∃ M e : ℝ, 0 < M ∧ 0 < e ∧ ∀ z beta : ℝ, 0 < z → z < e →
      M ≤ beta → beta * z ≤ 1 / 4 →
      max (bestScore (dataLaw C z beta) 1) (bestScore (dataLaw C z beta) 2) <
        bestScore (dataLaw C z beta) 0 := by
  sorry

theorem analytic_branches (C : ℝ) (hC : inRange C) :
    ∃ F : FitBranches, crossingFit C F ∧
      AnalyticAt ℝ (fun x : ℝ × ℝ => normalizedEquation C F x.1 x.2)
        (0, leadingBeta C) ∧
      deriv (fun beta => normalizedEquation C F 0 beta) (leadingBeta C) =
        rootDerivative C := by
  sorry

theorem exact_convergent_series (C : ℝ) (hC : inRange C) :
    ∃ (F : FitBranches) (beta : ℝ → ℝ) (bn : ℕ → ℝ) (e : ℝ),
      crossingFit C F ∧ 0 < e ∧ bn 0 = leadingBeta C ∧
      (∀ n : ℕ, 0 < n → bn n =
        -coeff (fun z => normalizedEquation C F z (prefix bn n z)) n / rootDerivative C) ∧
      ∀ z : ℝ, |z| < e →
        HasSum (fun n => bn n * z^n) (beta z) ∧ normalizedEquation C F z (beta z) = 0 := by
  sorry

theorem only_crossing (C : ℝ) (hC : inRange C) :
    ∃ (F : FitBranches) (beta : ℝ → ℝ) (e : ℝ),
      crossingFit C F ∧ 0 < e ∧ AnalyticAt ℝ beta 0 ∧ beta 0 = leadingBeta C ∧
      (∀ z : ℝ, |z| < e → normalizedEquation C F z (beta z) = 0) ∧
      ∀ z b : ℝ, 0 < z → z < e → 0 ≤ b → b * z ≤ 1 / 4 →
        let D := dataLaw C z b
        (bestScore D 0 = bestScore D 2 ↔ b = beta z) ∧
        (bestScore D 0 < bestScore D 2 ↔ b < beta z) ∧
        (bestScore D 2 < bestScore D 0 ↔ beta z < b) ∧
        bestScore D 1 < max (bestScore D 0) (bestScore D 2) := by
  sorry

theorem benchmark_coefficient (F : FitBranches) (hF : crossingFit (1 / 8) F) :
    leadingBeta (1 / 8) = 1792 / 57 ∧
    -coeff (fun z => normalizedEquation (1 / 8) F z (1792 / 57)) 1 /
        rootDerivative (1 / 8) = -73405119954944 / 43472636937 := by
  sorry

end JcCriticalChallenge
