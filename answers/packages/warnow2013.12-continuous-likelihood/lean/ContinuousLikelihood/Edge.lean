module

public import ContinuousLikelihood.Connect

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Every protected edge gives the connected pair condition for the statistical bound. -/
theorem edge_links {n r : ℕ} (p : Law (Pattern n r)) (v l u : ℝ)
    (A : Side n) (w z : Fin n → ℝ) (ha : Clade p v l A w) (hb : Clade p v l Aᶜ z)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (hu : 0 ≤ u)
    (d : ℕ) (hd : n < 2 ^ (d + 1))
    (hcut : ∀ i ∈ A, ∀ j ∈ Aᶜ, mag p i j ≤ u * (w i * z j)) :
    shortPairs p (v * l ^ (d + 1)) u A := by
  sorry

end ContinuousLikelihood
