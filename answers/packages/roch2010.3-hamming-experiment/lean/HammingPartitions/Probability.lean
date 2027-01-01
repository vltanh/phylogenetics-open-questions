module

public import HammingPartitions.Spread

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n k r : ℕ}

theorem randomized_span_rigidity (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) :
    mass p (fun x => ¬ good x) ≤ errorBound m k r γ := by
  sorry

end HammingPartitions
