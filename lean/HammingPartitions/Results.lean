module

public import HammingPartitions.Identification
public import HammingPartitions.Risk
public import HammingPartitions.Probability

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n k r : ℕ}

/-- Probability of an ambiguous fibre. Paper `prop:experiment`. -/
theorem hamming_decoder_probability (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    mass p (fun x => ¬ identified x) ≤ errorBound m k r γ := by
  refine le_trans ?_ (randomized_span_rigidity p hp order γ hγ h1 hs hk)
  unfold mass
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : good x
  · simp [hamming_identifies_partitions x hk hr h, h]
  · simp only [h, not_false_eq_true, ite_true]
    split
    · exact le_rfl
    · exact hp.1 x

/-- Comparison of the experiments under conditional spread. Paper `prop:experiment`. -/
theorem hamming_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
      ∀ p : Alignment n k r → ℝ, law p → orbitInvariant p →
      ∀ (m : ℕ) (order : Fin m → Fin n) (γ : ℝ), 0 < γ → γ ≤ 1 → spread p order γ →
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound m k r γ := by
  obtain ⟨K,hK,h⟩ := hamming_risk_transfer n k r hr
  refine ⟨K,hK,?_⟩
  intro p hp hi m order γ hγ h1 hs loss hl
  exact (h p hp hi loss hl).trans (hamming_decoder_probability p hp order γ hγ h1 hs hk hr)

end HammingPartitions
