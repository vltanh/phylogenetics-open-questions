module
public import TolerantQuartets.Defs
import all TolerantQuartets.Defs
public noncomputable section

open TolerantQuartets
open scoped BigOperators

namespace TolerantQuartetsChallenge

/-- A cap on group sizes bounds the normalized pair-collision sum. -/
theorem collision_from_group_cap {G : Type} [Fintype G]
    (sizes : G → ℝ) (n k : ℝ) (hn : 1 < n)
    (hsize : ∀ j, 0 ≤ sizes j ∧ sizes j ≤ k) (htotal : ∑ j, sizes j = n) :
    6 * (∑ j, sizes j * (sizes j - 1)) / (n * (n - 1)) ≤ groupCollisionBound n k := by
  have hnPos : 0 < n := by linarith
  have hnSub : 0 < n - 1 := sub_pos.mpr hn
  have hsum : ∑ j, sizes j * (sizes j - 1) ≤ n * (k - 1) := by
    rw [← htotal, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hsize j).2 1) (hsize j).1
  unfold groupCollisionBound
  calc
    _ ≤ (6 * (n * (k - 1))) / (n * (n - 1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num))
        (mul_nonneg hnPos.le hnSub.le)
    _ = _ := by field_simp

/-- Summing a bounded loss controls the difference between the average rewards. -/
theorem template_agreement_loss {U : Type} [Fintype U]
    (tree template error : U → ℝ) (xi : ℝ)
    (hxy : ∀ u, 0 ≤ tree u - template u ∧ tree u - template u ≤ error u)
    (mass : averageReward error ≤ xi) :
    averageReward tree - xi ≤ averageReward template ∧
      averageReward template ≤ averageReward tree := by
  have hd : averageReward tree - averageReward template =
      averageReward (fun u => tree u - template u) := by
    unfold averageReward
    rw [Finset.sum_sub_distrib, sub_div]
  have hnonneg : 0 ≤ averageReward (fun u => tree u - template u) :=
    div_nonneg (Finset.sum_nonneg fun u _ => (hxy u).1) (by positivity)
  have hupper : averageReward (fun u => tree u - template u) ≤ averageReward error :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => (hxy u).2) (by positivity)
  exact ⟨by linarith, by linarith⟩

/-- The per-query information upper bound at interior corruption rates. -/
theorem two_noise_level_information (e₂ p₁ p₂ gap : ℝ)
    (he : 0 < e₂) (_hgap : 0 < gap) (hp₂ : e₂ ≤ p₂) (hmax : p₂ < 2/3)
    (hord : p₁ ≤ p₂) (hsep : p₂ - p₁ ≤ 3*gap/2) :
    (p₂ - p₁)^2 / (p₂ * (1 - p₂)) ≤ 27 * gap^2 / (4 * e₂) := by
  have hp : 0 < p₂ := he.trans_le hp₂
  have hlow : e₂ / 3 ≤ p₂ * (1 - p₂) := by
    have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 3 ≤ 1 - p₂ by linarith) hp.le
    linarith
  have hden : 0 < p₂ * (1 - p₂) := (show 0 < e₂ / 3 by positivity).trans_le hlow
  calc
    _ ≤ (3 * gap / 2) ^ 2 / (p₂ * (1 - p₂)) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hord) hsep 2) hden.le
    _ ≤ (3 * gap / 2) ^ 2 / (e₂ / 3) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hlow
    _ = _ := by ring

end TolerantQuartetsChallenge
