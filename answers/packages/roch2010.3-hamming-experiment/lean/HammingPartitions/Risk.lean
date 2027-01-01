module

public import HammingPartitions.Model

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n k r : ℕ}

theorem orbit_likelihood (p : Alignment n k r → ℝ) (hp : orbitInvariant p)
    (x : Alignment n k r) (hx : identified x) :
    mass p (fun y => hamming x = hamming y) =
      mass (fun _ => 1) (fun y => sameOrbit x y) * p x := by
  sorry

theorem hamming_risk_transfer (n k r : ℕ) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
      ∀ p : Alignment n k r → ℝ, law p → orbitInvariant p →
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ mass p (fun x => ¬ identified x) := by
  sorry

end HammingPartitions
