module

public import HammingPartitions.Masks

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n e k r : ℕ}

theorem symmetric_tree (path : Paths n e) (u : Fin e → ℝ)
    (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) (hr : 2 ≤ r)
    (order : Fin m → Fin n) (τ : ℝ) (hf : freshPaths path u order τ) :
    law (columnLaw path u r) ∧ symmetric (columnLaw path u r) ∧
      freshLaw (columnLaw path u r) order (τ / r) := by
  sorry

end HammingPartitions
