import ContinuousLikelihood.Defs

open ContinuousLikelihood
open scoped BigOperators

namespace ContinuousLikelihoodSolution

theorem rounded_row_dominates (r m : ℕ) (hm : 0 < m) (p : Law (Fin r))
    (hp : ProbabilityLaw p) :
    ProbabilityLaw (roundRow m p) ∧
      ∀ i, p i ≤ (1 + (r : ℝ) / m) * roundRow m p i := by
  sorry

theorem likelihood_factors_dominate {H : Type*} [Fintype H] {k : ℕ}
    (f g : H → Fin k → ℝ) (c : ℝ) (positive : ∀ h i, 0 ≤ f h i)
    (dom : ∀ h i, f h i ≤ c * g h i) :
    (∑ h, ∏ i, f h i) ≤ c ^ k * ∑ h, ∏ i, g h i := by
  sorry

theorem separated_log_determinants (a b α δ : ℝ)
    (hα : 0 < α) (ha : α ≤ |a|) (hδ₀ : 0 ≤ δ) (hδ : 4 * δ ≤ α)
    (hab : |a - b| ≤ 2 * δ) :
    |Real.log (|a|) - Real.log (|b|)| ≤ 4 * δ / α := by
  sorry

theorem affinity_upper_bound {Ω : Type*} [Fintype Ω] (p q : Law Ω)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) :
    affinity p q ≤ Real.exp (-tv p q ^ 2 / 2) := by
  sorry

theorem probability_determinant_lipschitz (r : ℕ) (A B : Matrix (Fin r) (Fin r) ℝ)
    (hA : ProbabilityMatrix A) (hB : ProbabilityMatrix B) :
    |A.det - B.det| ≤ ∑ i, ∑ j, |A i j - B i j| := by
  sorry

theorem continuous_likelihood_union_bound {Ω : Type*} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (wrong : Set (Law Ω)) (grid : Finset (Law Ω))
    (δ b c : ℝ) (hp : ProbabilityLaw p) (hδ : 0 ≤ δ)
    (hwrong : ∀ q ∈ wrong, ProbabilityLaw q)
    (hgrid : ∀ q ∈ grid, ProbabilityLaw q ∧ δ ≤ tv p q)
    (hcover : Envelope c wrong grid) (hpenalty : b + c ≤ δ ^ 2 / 2) :
    independentMass (k := k) p (Competitive p wrong b) ≤
      (grid.card : ℝ) * Real.exp (-(k : ℝ) * δ ^ 2 / 4) := by
  sorry

theorem continuous_likelihood_supremum_union_bound {Ω : Type*} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (wrong : Set (Law Ω)) (grid : Finset (Law Ω))
    (δ b c : ℝ) (hp : ProbabilityLaw p) (hδ : 0 ≤ δ)
    (hwrong : ∀ q ∈ wrong, ProbabilityLaw q)
    (hgrid : ∀ q ∈ grid, ProbabilityLaw q ∧ δ ≤ tv p q)
    (hcover : Envelope c wrong grid) (hpenalty : b + c ≤ δ ^ 2 / 2) :
    independentMass (k := k) p (CompetitiveSup p wrong b) ≤
      (grid.card : ℝ) * Real.exp (-(k : ℝ) * δ ^ 2 / 4) := by
  sorry

end ContinuousLikelihoodSolution
