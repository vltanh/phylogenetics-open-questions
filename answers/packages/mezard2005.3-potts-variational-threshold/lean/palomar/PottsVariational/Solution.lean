import PottsVariational.Model

open PottsVariational

namespace PottsVariationalChallenge

theorem scaling_preserves_negativity (T : Trial q n) (k : ℕ) (λ μ : ℝ)
    (hq : 2 ≤ q) (hT : consistent T) (hλ : 0 < λ) (hμ : λ < μ ∧ μ < 1)
    (hneg : complexity T k λ < 0) :
    consistent (scale T (λ / μ)) ∧ complexity (scale T (λ / μ)) k μ < 0 := by
  sorry

theorem rare_trial_quadratic_limit (color : Fin q) (k : ℕ) (λ t : ℝ)
    (hq : 2 ≤ q) (hk : 2 ≤ k) (hλ : λ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ ε > 0, ∃ p₀ > 0, ∀ p ∈ Set.Ioo (0 : ℝ) p₀,
      consistent (rareTrial color p t) ∧
        |complexity (rareTrial color p t) k λ / p ^ 2 - diluteCoefficient q k λ t| < ε := by
  sorry

theorem rare_coefficient_unique_zero (q k : ℕ) (t : ℝ)
    (hq : 2 ≤ q) (hk : 2 ≤ k) (ht : 0 < t) :
    ∃! λ : ℝ, λ ∈ Set.Ioo ((1 : ℝ) / k) (ksEigenvalue k) ∧
      diluteCoefficient q k λ t = 0 := by
  sorry

theorem negative_discriminant_contracts (q k : ℕ) (λ : ℝ) (hq : 2 ≤ q)
    (hk : 2 ≤ k) (hλ : λ ∈ Set.Ioo (0 : ℝ) 1)
    (hd : curvatureDiscriminant q k λ < 0) :
    entropyContracts q k λ := by
  sorry

theorem five_state_witness :
    let T : Trial 5 2 := rareTrial 0 (1 / 1000) (199 / 200)
    consistent T ∧ positiveAtoms T ∧
    complexity T 2 (2 / 3) ∈ Set.Ioo (-(30 : ℝ) / 10 ^ 9) (-(28 : ℝ) / 10 ^ 9) ∧
    (2 : ℝ) / 3 < 67 / 100 ∧ entropyContracts 5 2 (67 / 100) := by
  sorry

theorem invariant_trial_below_ks (q k : ℕ) (hq : 3 ≤ q) (hk : 2 ≤ k) :
    ∃ (n : ℕ) (T : Trial q n) (λ : ℝ),
      λ ∈ Set.Ioo (0 : ℝ) (ksEigenvalue k) ∧
      consistent T ∧ colorInvariant T ∧ complexity T k λ < 0 := by
  sorry

end PottsVariationalChallenge
