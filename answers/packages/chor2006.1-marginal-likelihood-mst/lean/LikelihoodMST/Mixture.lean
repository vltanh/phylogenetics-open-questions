module

public import LikelihoodMST.Defs

@[expose] public noncomputable section

namespace LikelihoodMST

theorem log_mixture {A : Type} [Fintype A] (p f : A → ℝ) (hp : Law p)
    (hf : ∀ b, 0 ≤ f b) (h : 0 < ∑ b, p b * f b) :
    ∃ (q : A → ℝ) (c : ℝ), Law q ∧ (∀ b, 0 < q b → 0 < f b) ∧
      0 ≤ c ∧ -Real.log (∑ b, p b * f b) = c + ∑ b, q b * -Real.log (f b) ∧
      ∀ g : A → ℝ, (∀ b, 0 ≤ g b) → (∀ b, 0 < f b → 0 < g b) →
        0 < (∑ b, p b * g b) ∧
        -Real.log (∑ b, p b * g b) ≤ c + ∑ b, q b * -Real.log (g b) := by
  sorry

end LikelihoodMST
