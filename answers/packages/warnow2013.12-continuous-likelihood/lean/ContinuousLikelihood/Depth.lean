module

public import ContinuousLikelihood.Branches

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Choosing a smaller child at a fork gives a short path to a leaf. -/
theorem representative {n r : ℕ} (p : Law (Pattern n r)) (v l : ℝ)
    (A : Side n) (w : Fin n → ℝ) (hc : Clade p v l A w)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (d : ℕ) (hd : A.ncard < 2 ^ (d + 1)) :
    ∃ i ∈ A, v * l ^ d ≤ w i := by
  sorry

end ContinuousLikelihood
