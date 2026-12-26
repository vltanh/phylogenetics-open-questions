module
public import DecodingAttribution.Defs

@[expose] public noncomputable section

namespace DecodingAttribution

open Finset Filter
open scoped Topology

theorem star_singleton_count (n i : ℕ) (hn : 4 ≤ n) (hi : 1 ≤ i) (hi' : i ≤ n) :
    ((Ico 1 n).filter fun j =>
      j = i ∨ j + 1 = i ∨ (i = 1 ∧ j = 2) ∨ (i = n ∧ j + 2 = n)).card = 2 := by
  by_cases h : i = 1
  · convert card_pair (show (1 : ℕ) ≠ 2 by decide) using 2
    ext
    simp only [mem_filter, mem_Ico, mem_insert, mem_singleton]
    omega
  by_cases g : i = n
  · convert card_pair (show n - 2 ≠ n - 1 by omega) using 2
    ext
    simp only [mem_filter, mem_Ico, mem_insert, mem_singleton]
    omega
  convert card_pair (show i - 1 ≠ i by omega) using 2
  ext
  simp only [mem_filter, mem_Ico, mem_insert, mem_singleton]
  omega

theorem star_interval_count (n l r : ℕ) (hlr : l < r) :
    ((Ico 1 n).filter fun j => (l = 1 ∧ j = r + 1) ∨ (r = n ∧ j + 2 = l)).card =
      if (l = 1 ∧ r + 1 < n) ∨ (r = n ∧ 3 ≤ l) then 1 else 0 := by
  split
  · rename_i h
    rcases h with h | h
    · convert card_singleton (r + 1) using 2
      ext
      simp only [mem_filter, mem_Ico, mem_singleton]
      omega
    · convert card_singleton (l - 2) using 2
      ext
      simp only [mem_filter, mem_Ico, mem_singleton]
      omega
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro j h
    rw [mem_filter, mem_Ico] at h
    omega

theorem star_severity (n j : ℕ) (hn : 4 ≤ n) (hj : 1 ≤ j) (hj' : j < n) :
    let k := 1 + (j - 1).choose 2 + (n - j - 1).choose 2
    let d : ℕ := 3 + (if 1 < j then 1 else 0) + (if j + 1 < n then 1 else 0)
    4 ≤ d ∧ d ≤ 5 ∧ 4 + (n - 2) * (n - 4) ≤ 4 * k ∧
      ((n : ℚ) + 1) / 5 ≤ ((n : ℚ) + 1) / d ∧
      (1 : ℚ) / k ≤ 4 / (4 + ((n - 2 : ℕ) : ℚ) * (n - 4 : ℕ)) := by
  intro k d
  have hd : 4 ≤ d ∧ d ≤ 5 := by
    unfold d
    split_ifs <;> omega
  have heq :
      4 + ((n - 2 : ℕ) : ℚ) * (n - 4 : ℕ) + (2 * (j : ℚ) - n) ^ 2 = 4 * k := by
    dsimp only [k]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_choose_two, Nat.cast_choose_two,
      Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub hn, Nat.cast_sub hj,
      Nat.cast_sub (show 1 ≤ n - j by omega), Nat.cast_sub hj'.le]
    push_cast
    ring
  have hb : 4 + ((n - 2 : ℕ) : ℚ) * (n - 4 : ℕ) ≤ 4 * k :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans heq.le
  refine ⟨hd.1, hd.2, by exact_mod_cast hb, ?_, ?_⟩
  · exact div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (show 0 < d by omega)) (by exact_mod_cast hd.2)
  · have hk : 0 < k := by dsimp [k]; omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hb

theorem star_limits :
    Tendsto (fun n : ℕ => ((n : ℚ) + 1) / 5) atTop atTop ∧
      Tendsto (fun n : ℕ => (4 : ℚ) / (4 + ((n - 2 : ℕ) : ℚ) * (n - 4 : ℕ)))
        atTop (𝓝 0) := by
  constructor
  · apply Tendsto.atTop_div_const (by norm_num : (0 : ℚ) < 5)
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  · apply tendsto_const_nhds.div_atTop
    apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℚ))
    filter_upwards [eventually_ge_atTop 5] with n hn
    have h : n - 4 ≤ (n - 2) * (n - 4) := by
      simpa using Nat.mul_le_mul_right (n - 4) (show 1 ≤ n - 2 by omega)
    exact_mod_cast (show n ≤ 4 + (n - 2) * (n - 4) by omega)

end DecodingAttribution
