import BetaRooting.Scalar

namespace BetaRooting
open Finset

lemma rising_pos {b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < rising b k := by
  induction k with
  | zero => simp [rising]
  | succ k ih => simp only [rising]; positivity

lemma normalizerIndex_full (b : ℝ) (k : ℕ) :
    normalizerIndex b k =
      ∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) *
        truncated b i (k + 1 - i) := by
  rw [sum_range_succ]
  simp only [Nat.sub_self, truncated, if_true, mul_zero, add_zero]
  unfold normalizerIndex
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hi
  have hpos : k + 1 - i ≠ 0 := by omega
  have heq : k + 1 - i - 1 = k - i := by omega
  simp [truncated, hpos, heq, mul_assoc]

/-- Pascal's identity gives a linear-time recurrence for all normalizers. -/
theorem normalizerIndex_step (b : ℝ) (k : ℕ) :
    normalizerIndex b (k + 1) =
      (2 * b + k) * normalizerIndex b k + rising b (k + 1) := by
  rw [normalizerIndex_full]
  rw [show k + 1 + 2 = (k + 1) + 2 by omega]
  rw [Nat.sum_choose_succ_mul (truncated b) (k + 1)]
  rw [← sum_add_distrib]
  rw [sum_range_succ]
  have hend :
      (((k + 1).choose (k + 1) : ℝ) *
          truncated b (k + 1) (k + 1 + 1 - (k + 1)) +
        ((k + 1).choose (k + 1) : ℝ) *
          truncated b (k + 1 + 1) (k + 1 - (k + 1))) =
        rising b (k + 1) := by
    simp [truncated, rising]
  rw [hend]
  congr 1
  unfold normalizerIndex
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hi
  have h1 : k + 1 + 1 - i ≠ 0 := by omega
  have h2 : k + 1 - i ≠ 0 := by omega
  have h3 : k + 1 + 1 - i - 1 = (k - i) + 1 := by omega
  have h4 : k + 1 - i - 1 = k - i := by omega
  simp only [truncated, if_neg h1, if_neg h2, h3, h4, rising]
  rw [Nat.cast_sub hik]
  ring

lemma normalizerIndex_pos {b : ℝ} (hb : 0 < b) (k : ℕ) :
    0 < normalizerIndex b k := by
  induction k with
  | zero => norm_num [normalizerIndex, rising]
  | succ k ih =>
      rw [normalizerIndex_step]
      have hp := rising_pos hb (k + 1)
      positivity

lemma normalizer_index (b : ℝ) (k : ℕ) :
    normalizer b (k + 2) = normalizerIndex b k := by
  unfold normalizer normalizerIndex
  simp only [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hi
  simp only [weight, Nat.add_sub_cancel]
  rw [show k + 2 - i - 1 - 1 = k - i by omega]

/-- The recurrence used by the root-scoring algorithm is the actual Gibbs
normalizer ratio, not an independently postulated tree model. -/
theorem psiIndex_ratio {b : ℝ} (hb : 0 < b) (k : ℕ) :
    psiIndex b k = rising b (k + 1) / normalizerIndex b k := by
  induction k with
  | zero => norm_num [psiIndex, rising, normalizerIndex]
  | succ k ih =>
      have hz := normalizerIndex_pos hb k
      have hr := rising_pos hb (k + 1)
      have hd : (2 * b + (k : ℝ)) * normalizerIndex b k + rising b (k + 1) ≠ 0 := by
        positivity
      have hh : 2 * b + (k : ℝ) + rising b (k + 1) / normalizerIndex b k ≠ 0 := by
        positivity
      simp only [psiIndex, ih, normalizerIndex_step, rising]
      push_cast
      field_simp [ne_of_gt hz, hd, hh]
      ring

theorem psi_ratio {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    psi b n = weight b n / normalizer b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k = k + 2 by omega]
  simp only [psi, show ¬ k + 2 < 2 by omega, if_false, Nat.add_sub_cancel,
    weight, normalizer_index]
  exact psiIndex_ratio hb k

end BetaRooting
