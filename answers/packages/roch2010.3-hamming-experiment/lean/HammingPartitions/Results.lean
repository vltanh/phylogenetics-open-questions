module

public import HammingPartitions.Identification
public import HammingPartitions.Risk
public import HammingPartitions.Probability

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n k r : ℕ}

theorem hamming_decoder_probability (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    mass p (fun x => ¬ identified x) ≤ errorBound m k r γ := by
  sorry

theorem hamming_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
      ∀ p : Alignment n k r → ℝ, law p → orbitInvariant p →
      ∀ (m : ℕ) (order : Fin m → Fin n) (γ : ℝ), 0 < γ → γ ≤ 1 → spread p order γ →
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound m k r γ := by
  sorry

end HammingPartitions
