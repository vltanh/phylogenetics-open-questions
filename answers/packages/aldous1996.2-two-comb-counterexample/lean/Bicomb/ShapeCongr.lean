module

public import Bicomb.Shape

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

private theorem image_cluster_iff (σ : Equiv.Perm ℕ) (h : Hierarchy) (a : Labels) :
    a.image σ ∈ h.image (Finset.image σ) ↔ a ∈ h := by
  rw [Finset.mem_image]
  simp only [(Finset.image_injective σ.injective).eq_iff, exists_eq_right]

theorem branching_image (σ : Equiv.Perm ℕ) (x : Labels) (h : Hierarchy) :
    branching (x.image σ) (h.image (Finset.image σ)) ↔ branching x h := by
  rw [branching, Finset.exists_mem_image, branching]
  simp only [← Finset.image_sdiff _ _ σ.injective, image_cluster_iff,
    Finset.card_image_of_injective _ σ.injective]

theorem sides_image (σ : Equiv.Perm ℕ) (x : Labels) (h : Hierarchy) (i : ℕ) :
    sides i (x.image σ) (h.image (Finset.image σ)) = sides i x h := by
  rw [sides, Finset.filter_image,
    Finset.card_image_of_injective _ (Finset.image_injective σ.injective), sides]
  simp only [← Finset.image_sdiff _ _ σ.injective, image_cluster_iff,
    Finset.card_image_of_injective _ σ.injective]

theorem expect_image {p : Law} (he : Exchangeable p) {x : Labels} (hx : x.Nonempty)
    (σ : Equiv.Perm ℕ) (f : Hierarchy → ℝ) :
    expect p (x.image σ) f = expect p x (fun h => f (h.image (Finset.image σ))) := by
  rw [expect, Finset.powerset_image, Finset.powerset_image,
    Finset.sum_image (Finset.image_injective (Finset.image_injective σ.injective)).injOn, expect]
  exact Finset.sum_congr rfl fun h _ => congrArg (· * _) (he x hx h σ)

/-- Exchangeability makes the probability of a nonsingleton split a function of leaf count. -/
theorem bMass_congr {p : Law} (he : Exchangeable p) {x y : Labels}
    (hc : x.card = y.card) : bMass p x = bMass p y := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq x y hc
  rw [Finset.map_eq_image] at hσ
  change x.image σ = y at hσ
  subst y
  by_cases hx : x.Nonempty
  · rw [bMass, bMass, mass, mass, Finset.powerset_image, Finset.powerset_image,
      Finset.sum_image (Finset.image_injective (Finset.image_injective σ.injective)).injOn]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [branching_image, he x hx h σ]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hx]

/-- Exchangeability makes expected root-arm counts functions of leaf count. -/
theorem sideMass_congr {p : Law} (he : Exchangeable p) {x y : Labels}
    (hc : x.card = y.card) (i : ℕ) : sideMass p x i = sideMass p y i := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq x y hc
  rw [Finset.map_eq_image] at hσ
  change x.image σ = y at hσ
  subst y
  by_cases hx : x.Nonempty
  · rw [sideMass, sideMass, expect_image he hx]
    simp only [sides_image]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hx]

end Bicomb
