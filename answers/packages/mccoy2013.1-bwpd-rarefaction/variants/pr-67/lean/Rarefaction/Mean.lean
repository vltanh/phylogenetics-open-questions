import Rarefaction.Main
import Mathlib.Algebra.BigOperators.Field

namespace Rarefaction
open Finset

/-- Exact transform for every real-valued count score, with no regularity assumption. -/
theorem sampleMean_count {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m : ℕ) (f : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card) = hypergeomMean U.card A.card m f := by
  unfold sampleMean hypergeomMean
  congr 1
  have hmap : ∀ S ∈ U.powersetCard m, (S ∩ A).card ∈ range (m+1) := by
    intro S hS
    have hc := (mem_powersetCard.mp hS).2
    have hi := card_le_card (inter_subset_left : S ∩ A ⊆ S)
    simp only [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to' hmap f]
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  simp [split_fiber_card U A hAU m k hkm, nsmul_eq_mul]

/-- Exact mean of any finite sum of edge scores. -/
theorem sampleMean_diversity {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (length : ε → ℝ) (f : ε → ℕ → ℝ) :
    sampleMean U m (diversity edges A length f) =
      ∑ e ∈ edges, length e * hypergeomMean U.card (A e).card m (f e) := by
  unfold sampleMean diversity
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro e he
  rw [← mul_sum, mul_div_assoc]
  congr 1
  exact sampleMean_count U (A e) (hA e he) m (f e)

/-- McCoy and Matsen's rarefaction expectation, for every real exponent. -/
theorem expected_bwpd {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (length : ε → ℝ) (θ : ℝ) :
    sampleMean U m (bwpd edges A length θ m) =
      ∑ e ∈ edges, length e * hypergeomMean U.card (A e).card m (balanceWeight θ m) := by
  exact sampleMean_diversity U m edges A hA length (fun _ => balanceWeight θ m)

/-- No rarefaction gives the original statistic. -/
theorem sampleMean_full {α : Type*} (U : Finset α) (F : Finset α → ℝ) :
    sampleMean U U.card F = F U := by
  simp [sampleMean]

/-- The exponent-zero convention is exactly occupied-edge PD. -/
theorem balanceWeight_zero (m k : ℕ) :
    balanceWeight 0 m k = if 0 < k ∧ k < m then 1 else 0 := by
  unfold balanceWeight
  by_cases h : k = 0 ∨ m ≤ k
  · simp [h]
    omega
  · simp [h]
    omega

/-- Changing which side of a split is called distal cannot change its weight. -/
theorem balanceWeight_symm (θ : ℝ) (m k : ℕ) (hk : k ≤ m) :
    balanceWeight θ m (m-k) = balanceWeight θ m k := by
  by_cases h0 : k = 0
  · subst k
    simp [balanceWeight]
  by_cases hm : k = m
  · subst k
    simp [balanceWeight]
  have hk0 : 0 < k := by omega
  have hkm : k < m := by omega
  simp [balanceWeight, h0, hkm.not_ge, Nat.cast_sub hk, sub_sub_cancel, min_comm,
    show m-k ≠ 0 by omega, show ¬m ≤ m-k by omega]

/-- Increasing theta need not reduce rarefaction bias: a balanced four-read example. -/
theorem exponent_robustness_counterexample :
    balanceWeight 0 4 2 - hypergeomMean 4 2 3 (balanceWeight 0 3) = 0 ∧
    balanceWeight 1 4 2 - hypergeomMean 4 2 3 (balanceWeight 1 3) = 1/3 := by
  norm_num [hypergeomMean, balanceWeight, sum_range_succ, Real.rpow_one]

end Rarefaction
