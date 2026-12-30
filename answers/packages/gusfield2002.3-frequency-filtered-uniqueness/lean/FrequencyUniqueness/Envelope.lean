module

public import FrequencyUniqueness.Main

@[expose] public section
noncomputable section

namespace FrequencyUniqueness

open Finset

private theorem sum_range_real (s : ℕ) :
    (∑ i ∈ Finset.range s, (i : ℝ)) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem no_hit_product (n s : ℕ) (hs : s ≤ n) :
    (noHitProbability n s : ℝ) =
      ∏ i ∈ Finset.range s, (1 - (i : ℝ) / (2 * (n : ℝ) - i)) := by
  have hchoose : ((2 * n).choose s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : s ≤ 2 * n)))
  have hfact : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have hdesc : (noHitProbability n s : ℝ) =
      (2 : ℝ)^s * (n.descFactorial s : ℝ) / ((2*n).descFactorial s : ℝ) := by
    simp only [noHitProbability, Rat.cast_div, Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow]
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp [hfact, hchoose]
  rw [hdesc, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  push_cast
  have hnprod : (∏ i ∈ Finset.range s, ((n-i : ℕ) : ℝ)) =
      ∏ i ∈ Finset.range s, ((n : ℝ) - i) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)
  have hNprod : (∏ i ∈ Finset.range s, ((2*n-i : ℕ) : ℝ)) =
      ∏ i ∈ Finset.range s, (2 * (n : ℝ) - i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega : i ≤ 2*n)]
    push_cast
    rfl
  rw [hnprod, hNprod]
  calc
    (2 : ℝ)^s * (∏ i ∈ Finset.range s, ((n : ℝ) - i)) /
        (∏ i ∈ Finset.range s, (2 * (n : ℝ) - i)) =
        ∏ i ∈ Finset.range s, (2 * ((n : ℝ) - i) / (2 * (n : ℝ) - i)) := by
      simp [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      have hin : i < n := (Finset.mem_range.mp hi).trans_le hs
      have hd : (2 * (n : ℝ) - i) ≠ 0 := by
        have : (i : ℝ) < n := by exact_mod_cast hin
        have : (0 : ℝ) ≤ n := by positivity
        linarith
      field_simp [hd]; ring

theorem no_hit_exponential (n s : ℕ) (hn : 0 < n) :
    (noHitProbability n s : ℝ) ≤
      Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)))) := by
  by_cases hs : s ≤ n
  · rw [no_hit_product n s hs]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hN : 0 < 2 * (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
      linarith
    have hfactor (i : ℕ) (hi : i ∈ Finset.range s) :
        0 ≤ 1 - (i : ℝ) / (2 * (n : ℝ) - i) ∧
        1 - (i : ℝ) / (2 * (n : ℝ) - i) ≤ Real.exp (-(i : ℝ)/(2*(n:ℝ)-1)) := by
      have hin : i < n := (Finset.mem_range.mp hi).trans_le hs
      have hiR : (i : ℝ) < n := by exact_mod_cast hin
      have hi0 : (0 : ℝ) ≤ i := by positivity
      have hd : 0 < 2 * (n : ℝ) - i := by linarith
      constructor
      · apply sub_nonneg.mpr
        apply (div_le_one hd).mpr
        linarith
      · have hcompare : (i : ℝ)/(2*(n:ℝ)-1) ≤ (i : ℝ)/(2*(n:ℝ)-i) := by
          by_cases hzero : i = 0
          · simp [hzero]
          · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hzero)
            exact div_le_div_of_nonneg_left hi0 hd (by linarith)
        have he := Real.add_one_le_exp (-(i : ℝ)/(2*(n:ℝ)-1))
        calc
          1 - (i : ℝ) / (2 * (n : ℝ) - i) ≤ 1 - (i : ℝ) / (2 * (n : ℝ) - 1) :=
            sub_le_sub_left hcompare 1
          _ = -(i : ℝ) / (2 * (n : ℝ) - 1) + 1 := by rw [neg_div]; ring
          _ ≤ _ := he
    calc
      (∏ i ∈ Finset.range s, (1 - (i : ℝ)/(2*(n:ℝ)-i))) ≤
          ∏ i ∈ Finset.range s, Real.exp (-(i : ℝ)/(2*(n:ℝ)-1)) :=
        Finset.prod_le_prod₀ (fun i hi => (hfactor i hi).1) (fun i hi => (hfactor i hi).2)
      _ = Real.exp (∑ i ∈ Finset.range s, -(i : ℝ)/(2*(n:ℝ)-1)) :=
        (Real.exp_sum _ _).symm
      _ = _ := by
        congr 1
        rw [← Finset.sum_div, Finset.sum_neg_distrib, sum_range_real, neg_div, div_div]
  · have hz : n.choose s = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hs)
    simp [noHitProbability, hz, Real.exp_nonneg]

theorem filtered_uniqueness_exponential {n m : ℕ} (H : Matrix n m)
    (hn : 0 < n) (hH : Compatible H) (s : ℕ) (hs : 0 < s) (hbal : Balanced H s) :
    (probability (badPhase H) : ℝ) ≤ ((2 * n / s : ℕ) : ℝ) *
      Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)))) := by
  have hf := filtered_uniqueness_bound H hH s hs hbal
  have hfR : (probability (badPhase H) : ℝ) ≤
      ((2 * n / s : ℕ) : ℝ) * (noHitProbability n s : ℝ) := by exact_mod_cast hf
  exact hfR.trans (mul_le_mul_of_nonneg_left (no_hit_exponential n s hn) (by positivity))

end FrequencyUniqueness
