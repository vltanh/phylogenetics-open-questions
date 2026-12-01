import Rarefaction.CovarianceDefs

namespace Rarefaction
open Finset

theorem balanceWeight_eq_balancePower (θ : ℝ) (m k : ℕ) (hk : k ≤ m) :
    balanceWeight θ m k = balancePower θ m (min k (m - k)) := by
  have heq : min k (m - k) = 0 ↔ k = 0 ∨ m ≤ k := by omega
  by_cases hz : k = 0 ∨ m ≤ k
  · simp [balanceWeight, balancePower, hz, heq.mpr hz]
  · have hnz : min k (m - k) ≠ 0 := fun h => hz (heq.mp h)
    simp only [balanceWeight, balancePower, if_neg hz, if_neg hnz, Nat.cast_min, Nat.cast_sub hk]
    rfl

lemma cumulative_differences (h : ℕ → ℝ) (b M : ℕ) (hb : b ≤ M) :
    (∑ r ∈ range M, if r < b then h (r + 1) - h r else 0) = h b - h 0 := by
  rw [← Finset.sum_filter]
  have hf : (range M).filter (fun r => r < b) = range b := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  rw [hf, Finset.sum_range_sub]

/-- One balance-tail table can be reused for every exponent, or any other balance score. -/
theorem balance_tail_transform (m : ℕ) (w h : ℕ → ℝ) (hzero : h 0 = 0) :
    (∑ k ∈ range (m + 1), w k * h (min k (m - k))) =
      ∑ r ∈ range (m + 1), (h (r + 1) - h r) *
        (∑ k ∈ range (m + 1), if r < min k (m - k) then w k else 0) := by
  have hexpand (k : ℕ) (hk : k ∈ range (m + 1)) :
      h (min k (m - k)) =
        ∑ r ∈ range (m + 1), if r < min k (m - k) then h (r + 1) - h r else 0 := by
    have hb : min k (m - k) ≤ m + 1 :=
      le_trans (min_le_left _ _) (Nat.le_of_lt (mem_range.mp hk))
    rw [cumulative_differences h _ _ hb, hzero, sub_zero]
  calc
    _ = ∑ k ∈ range (m + 1), w k *
        (∑ r ∈ range (m + 1), if r < min k (m - k) then h (r + 1) - h r else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hexpand k hk]
    _ = ∑ k ∈ range (m + 1), ∑ r ∈ range (m + 1),
        w k * (if r < min k (m - k) then h (r + 1) - h r else 0) := by
      simp only [Finset.mul_sum]
    _ = ∑ r ∈ range (m + 1), ∑ k ∈ range (m + 1),
        w k * (if r < min k (m - k) then h (r + 1) - h r else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : r < min k (m - k) <;> simp only [hk, if_true, if_false, mul_zero, zero_mul]
      exact mul_comm _ _

end Rarefaction
