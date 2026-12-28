module

public import GTRQuarnets.Model
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X : Type} [Fintype X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

theorem productMoment_swap (pi : X → ℝ) (phi : Mode d → X → ℝ) (i j k : Mode d) :
    productMoment pi phi i j k = productMoment pi phi j i k := by
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem productMoment_cycle (pi : X → ℝ) (phi : Mode d → X → ℝ) (i j k : Mode d) :
    productMoment pi phi i j k = productMoment pi phi k i j := by
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem productMoment_zero (h : stationaryBasis pi phi) (i j : Mode d) :
    productMoment pi phi i j 0 = if i = j then 1 else 0 := by
  simpa only [productMoment, h.2.2.1, mul_one] using h.2.2.2.1 i j

theorem productExpansion (h : stationaryBasis pi phi) (i j : Mode d) (x : X) :
    ∑ k, productMoment pi phi i j k * phi k x = phi i x * phi j x := by
  simpa only [productMoment, mul_assoc] using
    (h.2.2.2.2 (fun y => phi i y * phi j y) x).symm

theorem productParseval (h : stationaryBasis pi phi) (i j a b : Mode d) :
    ∑ k, productMoment pi phi i j k * productMoment pi phi a b k =
      ∑ x, pi x * phi i x * phi j x * (phi a x * phi b x) := by
  conv_lhs => enter [2,k,1]; unfold productMoment
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← productExpansion h a b x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem product_norm (h : stationaryBasis pi phi) (i j : Mode d) :
    ∑ k, productMoment pi phi i j k ^ 2 =
      ∑ k, productMoment pi phi i i k * productMoment pi phi j j k := by
  simp only [sq, productParseval h]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem flat_product_norm (h : stationaryBasis pi phi) (flat : NoRepeated (productMoment pi phi))
    {i j : Mode d} (hi : i ≠ 0) (hj : j ≠ 0) :
    ∑ k, productMoment pi phi i j k ^ 2 = 1 := by
  rw [product_norm h, Finset.sum_eq_single 0]
  · simp [productMoment_zero h]
  · intro k _ hk
    rw [flat i k hi hk, flat j k hj hk, zero_mul]
  · simp

theorem distinct_modes (hd : 2 ≤ d) :
    ∃ i j : Mode d, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j := by
  exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩

theorem nonconstant_structure_coefficient {X : Type} [Fintype X] {d : ℕ}
    (hd : 2 ≤ d) (pi : X → ℝ) (phi : Fin (d + 1) → X → ℝ)
    (hpi : stationaryBasis pi phi) :
    ∃ i j k : Fin (d + 1), i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧
      productMoment pi phi i j k ≠ 0 := by
  by_contra hn
  have vanish : ∀ i j k, i ≠ 0 → j ≠ 0 → k ≠ 0 → productMoment pi phi i j k = 0 := by
    intro i j k hi hj hk
    by_contra hc
    exact hn ⟨i, j, k, hi, hj, hk, hc⟩
  obtain ⟨i, j, hi, hj, hij⟩ := distinct_modes hd
  have h := flat_product_norm hpi (fun u v hu hv => vanish u u v hu hu hv) hi hj
  have all : ∀ k, productMoment pi phi i j k = 0 := by
    intro k
    by_cases hk : k = 0
    · subst k
      simp [productMoment_zero hpi, hij]
    · exact vanish i j k hi hj hk
  simp [all] at h

end GTRQuarnets
