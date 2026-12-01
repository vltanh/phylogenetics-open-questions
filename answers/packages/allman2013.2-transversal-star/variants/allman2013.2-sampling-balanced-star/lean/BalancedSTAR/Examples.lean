import BalancedSTAR.Selectors

namespace BalancedSTAR.Examples

open RTree

theorem explicit_values :
    rawAB t₁ = 8 ∧ balancedAB t₁ = 6 ∧ rawBC t₁ = 6 ∧
      balancedBC t₁ = 4 ∧ rawAB t₂ = 5 ∧ balancedAB t₂ = 4 := by
  norm_num [rawAB, rawBC, rawPair, balancedAB, balancedBC, selectedPair,
    t₁, t₂, pairDepth, leaves, prune, join, optDepth]

/-- Even an affine scalar correction depending only on (2,1,1) cannot suffice. -/
theorem no_affine_scalar_correction :
    ¬∃ scale shift : ℝ,
      scale * rawAB t₁ + shift = balancedAB t₁ ∧
      scale * rawBC t₁ + shift = balancedBC t₁ ∧
      scale * rawAB t₂ + shift = balancedAB t₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := explicit_values
  rintro ⟨scale, shift, e1, e2, e3⟩
  rw [h1, h2] at e1
  rw [h3, h4] at e2
  rw [h5, h6] at e3
  linarith

end BalancedSTAR.Examples
