module

public import SelectiveQuartets.Defs

@[expose] public noncomputable section

open SelectiveQuartets Finset
open scoped Classical

namespace SelectiveQuartetsProof

lemma split_binomial (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1 + 1), ((n + 1).choose i : ℝ) * f i) =
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (f i + f (i + 1)) := by
  have aux := sum_range_succ' (fun i => (n.choose i : ℝ) * f i) (n + 1)
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)] at aux
  rw [sum_range_succ']
  simp_rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, mul_add, sum_add_distrib]
  simp only [Nat.cast_zero, zero_mul, add_zero] at aux
  rw [aux, Nat.choose_zero_right, Nat.choose_zero_right]
  ring

theorem fair_second_moment (n : ℕ) :
    (∑ i ∈ range (n + 1), (n.choose i : ℝ) * (2 * (i : ℝ) - n) ^ 2) =
      (n : ℝ) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [split_binomial (fun i => (2 * (i : ℝ) - (n + 1 : ℕ)) ^ 2) n]
    have h : (∑ i ∈ range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ]
    calc
      _ = 2 * (∑ i ∈ range (n + 1), (n.choose i : ℝ) * (2 * (i : ℝ) - n) ^ 2) +
          2 * ∑ i ∈ range (n + 1), (n.choose i : ℝ) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [ih, h]; ring

theorem selected_edge_bias (x y z : ℕ) (hs : 3 * x + y + 5 * z ≤ x + 3 * y)
    (hn : 0 < x + y + z) :
    (∑ i ∈ (range (y + z + 1)).filter
       (fun i : ℕ => |(y : ℝ) - z| ≤ |2 * (i : ℝ) - (y + z : ℕ)|), ((y + z).choose i : ℝ)) /
        2 ^ (y + z) ≤ 49 / (9 * ((x + y + z : ℕ) : ℝ)) := by
  let n : ℝ := ↑(x + y + z : ℕ)
  have hpos : 0 < n := by unfold n; positivity
  have hg : 3 * n ≤ 7 * ((y : ℝ) - z) := by
    unfold n
    push_cast
    linarith [(show 3 * ((x : ℝ) + y + z) + 7 * z ≤ 7 * y by
      exact_mod_cast (show 3 * (x + y + z) + 7 * z ≤ 7 * y by omega))]
  let S := (range (y + z + 1)).filter
    (fun i : ℕ => |(y : ℝ) - z| ≤ |2 * (i : ℝ) - (y + z : ℕ)|)
  have hmass : (∑ i ∈ S, ((y + z).choose i : ℝ)) * (9 * n ^ 2) ≤
      49 * (n * 2 ^ (y + z)) := by
    calc
      _ ≤ 49 * (∑ i ∈ S, ((y + z).choose i : ℝ) * (2 * (i : ℝ) - (y + z : ℕ)) ^ 2) := by
        rw [sum_mul, mul_sum]
        refine sum_le_sum fun i hi => ?_
        have hh := (le_abs_self _).trans (mem_filter.mp hi).2
        have hu : 3 * n ≤ 7 * |2 * (i : ℝ) - (y + z : ℕ)| := by linarith
        have hh2 := pow_le_pow_left₀ (by positivity) hu 2
        rw [mul_pow, mul_pow, sq_abs] at hh2
        rw [mul_left_comm (49 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by norm_num at hh2 ⊢; exact hh2) (by positivity)
      _ ≤ 49 * (∑ i ∈ range (y + z + 1), ((y + z).choose i : ℝ) *
          (2 * (i : ℝ) - (y + z : ℕ)) ^ 2) := by
        gcongr
        exact filter_subset _ _
      _ ≤ _ := by
        rw [fair_second_moment]
        have hn' : ((y + z : ℕ) : ℝ) ≤ n := by
          unfold n
          exact_mod_cast (show y + z ≤ x + y + z by omega)
        gcongr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hpos
  convert hmass using 1 <;> unfold n <;> ring

end SelectiveQuartetsProof
