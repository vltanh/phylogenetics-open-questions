module

public import ContinuousLikelihood.Connect

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Every protected edge gives the connected pair condition for the statistical bound.  Paper `lem:arms`. -/
theorem edge_links {n r : ℕ} (p : Law (Pattern n r)) (v l u : ℝ)
    (A : Side n) (w z : Fin n → ℝ) (ha : Clade p v l A w) (hb : Clade p v l Aᶜ z)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (hu : 0 ≤ u)
    (d : ℕ) (hd : n < 2 ^ (d + 1))
    (hcut : ∀ i ∈ A, ∀ j ∈ Aᶜ, mag p i j ≤ u * (w i * z j)) :
    shortPairs p (v * l ^ (d + 1)) u A := by
  refine ⟨_, _, clade_links p v l _ _ ha hv hl h1 d hd,
    clade_links p v l _ _ hb hv hl h1 d hd, ?_⟩
  intro i hi j hj a ha' b hb' _ _ e f
  obtain ⟨I, J, hI, hJ, i₀, j₀, iw, jw, ij⟩ := e
  obtain ⟨X, Y, hX, hY, a₀, b₀, az, bz, ab⟩ := f
  have bd {x y : Fin n} {D E : ℝ} (hx : x ∈ A) (hy : y ∈ Aᶜ)
      (hx₀ : 0 ≤ w x) (hy₀ : 0 ≤ z y) (hdx : w x ≤ D) (hey : z y ≤ E) :
      mag p x y ≤ u * (D * E) :=
    (hcut x hx y hy).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hdx hey hy₀ (hx₀.trans hdx)) hu)
  exact ⟨I, J, X, Y, hI, hJ, hX, hY, ij, ab, bd hi ha' i₀ a₀ iw az,
    bd hi hb' i₀ b₀ iw bz, bd hj ha' j₀ a₀ jw az, bd hj hb' j₀ b₀ jw bz⟩

end ContinuousLikelihood
