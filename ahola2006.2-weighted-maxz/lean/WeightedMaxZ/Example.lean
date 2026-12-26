module

public import WeightedMaxZ.Classification
public import WeightedMaxZ.Tree

@[expose] public section

namespace WeightedMaxZ

open scoped BigOperators
noncomputable section

/-- Paper Example 7: a literal stochastic, symmetric DNA transition matrix. -/
theorem dna_transition_valid :
    (∀ a b, 0 < dnaTransition a b) ∧
    (∀ a, ∑ b, dnaTransition a b = 1) ∧
    (∀ a b, dnaTransition a b = dnaTransition b a) := by
  constructor
  · intro a b
    fin_cases a <;> fin_cases b <;> norm_num [dnaTransition]
  constructor
  · intro a
    fin_cases a <;> norm_num [dnaTransition, Fin.sum_univ_succ]
  · intro a b
    fin_cases a <;> fin_cases b <;> norm_num [dnaTransition]

/-- Two centered unit-variance scoring directions have different true weighted
variances for exactly the same two-taxon column model. -/
theorem dna_distinct_variance_factors :
    dnaOneVariance dnaContrastSlow = 1 ∧
    dnaOneVariance dnaContrastFast = 1 ∧
    dnaTwoVariance dnaContrastSlow = 3 / 4 ∧
    dnaTwoVariance dnaContrastFast = 5 / 8 := by
  norm_num [dnaOneVariance, dnaTwoVariance, dnaMean, dnaContrastSlow,
    dnaContrastFast, dnaTransition, Fin.sum_univ_succ]

theorem dna_no_all_score_scalar :
    ¬∃ γ : ℝ, ∀ f : Fin 4 → ℝ, dnaTwoVariance f = γ * dnaOneVariance f := by
  rintro ⟨γ, h⟩
  rcases dna_distinct_variance_factors with ⟨h₁, h₂, h₃, h₄⟩
  have hs := h dnaContrastSlow
  have hf := h dnaContrastFast
  rw [h₁, h₃, mul_one] at hs
  rw [h₂, h₄, mul_one] at hf
  linarith

/-- Nevertheless the identity scoring matrix's four rows share a multiplier
2/3. A fixed scoring family must not be confused with every scoring direction. -/
theorem dna_indicators_share_scalar (a : Fin 4) :
    dnaOneVariance (dnaIndicator a) = 3 / 16 ∧
    dnaTwoVariance (dnaIndicator a) = 1 / 8 ∧
    dnaTwoVariance (dnaIndicator a) = (2 / 3 : ℝ) * dnaOneVariance (dnaIndicator a) := by
  fin_cases a <;>
    norm_num [dnaOneVariance, dnaTwoVariance, dnaMean, dnaIndicator,
      dnaTransition, Fin.sum_univ_succ]

end
end WeightedMaxZ
