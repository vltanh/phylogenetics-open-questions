module

public import ContinuousLikelihood.Depth

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Sibling representatives connect a whole side by links with short arms. -/
theorem clade_links {n r : ℕ} (p : Law (Pattern n r)) (v l : ℝ)
    (A : Side n) (w : Fin n → ℝ) (hc : Clade p v l A w)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (d : ℕ) (hd : n < 2 ^ (d + 1)) :
    linked A (closePair p (v * l ^ (d + 1)) w) := by
  sorry

end ContinuousLikelihood
