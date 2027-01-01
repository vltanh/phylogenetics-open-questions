module

public import HammingPartitions.TreeModel

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n e k r : ℕ}

theorem iid_experiment (q : Column n r → ℝ) (hq : law q) (hs : symmetric q)
    (k : ℕ) (order : Fin m → Fin n) (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hf : freshLaw q order δ) :
    law (iid k q) ∧ orbitInvariant (iid k q) ∧ spread (iid k q) order (δ ^ 2) := by
  sorry

end HammingPartitions
