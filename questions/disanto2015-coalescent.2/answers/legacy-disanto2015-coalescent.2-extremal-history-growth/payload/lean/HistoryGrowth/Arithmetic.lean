import HistoryGrowth.Defs

namespace HistoryGrowth
open Finset

/-- The elementary difference-of-powers bound used in the proof. -/
theorem pow_step (k p : ℕ) :
    (k + 1) ^ (p + 1) ≤ k ^ (p + 1) + (p + 1) * (k + 1) ^ p := by
  have hid := geom_sum₂_mul_add (1 : ℕ) k (p + 1)
  have hsum : (∑ i ∈ range (p + 1), (1 + k) ^ i * k ^ (p + 1 - 1 - i)) ≤
      (p + 1) * (k + 1) ^ p := by
    calc
      _ ≤ ∑ i ∈ range (p + 1), (k + 1) ^ i * (k + 1) ^ (p - i) := by
        apply sum_le_sum
        intro i hi
        simpa [add_comm] using
          Nat.mul_le_mul_left ((k + 1) ^ i) (Nat.pow_le_pow_left (Nat.le_succ k) (p - i))
      _ = (p + 1) * (k + 1) ^ p := by
        have hterm : ∀ i ∈ range (p + 1), (k + 1) ^ i * (k + 1) ^ (p - i) =
            (k + 1) ^ p := by
          intro i hi
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
        calc
          _ = ∑ _i ∈ range (p + 1), (k + 1) ^ p := sum_congr rfl hterm
          _ = _ := by simp
  have hid' : (∑ i ∈ range (p + 1), (1 + k) ^ i * k ^ (p + 1 - 1 - i)) +
      k ^ (p + 1) = (k + 1) ^ (p + 1) := by simpa [add_comm] using hid
  rw [← hid']
  simpa [add_comm] using Nat.add_le_add_right hsum (k ^ (p + 1))

theorem power_sum_lower (k p : ℕ) :
    k ^ (p + 1) ≤ (p + 1) * ∑ j ∈ range k, (j + 1) ^ p := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_range_succ, mul_add]
      exact (pow_step k p).trans (Nat.add_le_add_right ih _)

/-- If the two child sizes differ by at most one, the root hook fits the
factor-four induction. -/
theorem balanced_split_bound (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    (a + b) * (a + b - 1) ≤ 4 * a * b := by
  have hcases : a = b ∨ a + 1 = b ∨ b + 1 = a := by omega
  rcases hcases with h | h | h
  · subst b
    have hs : a + a - 1 + 1 = a + a := by omega
    nlinarith
  · subst b
    have hs : a + (a + 1) - 1 = 2 * a := by omega
    rw [hs]
    nlinarith
  · subst a
    have hs : b + 1 + b - 1 = 2 * b := by omega
    rw [hs]
    nlinarith

end HistoryGrowth
