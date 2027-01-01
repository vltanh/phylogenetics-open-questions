module

public import HammingPartitions.TreeModel

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n e k r : ℕ}

theorem mask_independence (u : Fin e → ℝ) (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) :
    law (maskMass u) ∧
    ∀ (S : Finset (Fin e)) (f : Mask e → ℝ),
      (∀ b c : Mask e, (∀ a ∉ S, b a = c a) → f b = f c) →
      (∑ b, if (∀ a ∈ S, b a = false) then maskMass u b * f b else 0) =
        (∏ a ∈ S, (1 - u a)) * (∑ b, maskMass u b * f b) := by
  sorry

end HammingPartitions
