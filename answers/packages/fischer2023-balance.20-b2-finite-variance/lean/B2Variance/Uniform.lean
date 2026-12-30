module

public import B2Variance.UniformSeries

@[expose] public section

namespace B2Variance
open PowerSeries

theorem coeff_count (n : ℕ) : coeff n countSeries = (catalan n : ℚ) := by
  simpa only [countSeries, coeff_treeSeries] using count_eq_catalan n

theorem coeff_nat_succ (n k : ℕ) : coeff (n + 1) (k : PowerSeries ℚ) = 0 := by
  calc
    coeff (n + 1) (k : PowerSeries ℚ) = coeff (n + 1) (C (k : ℚ)) := by simp
    _ = 0 := coeff_succ_C

theorem coeff_count_sq (n : ℕ) :
    coeff n (countSeries ^ 2) = (catalan (n + 1) : ℚ) := by
  have h := congrArg (coeff (n + 1)) count_series_equation
  simpa only [map_add, coeff_one, Nat.succ_ne_zero, ite_false, zero_add,
    coeff_succ_X_mul, coeff_count] using h.symm

theorem treeTotal_entropy (n : ℕ) :
    treeTotal n entropy = (catalan (n + 1) : ℚ) - catalan n := by
  have h := congrArg (coeff n) mean_series_closed
  simpa only [meanSeries, coeff_treeSeries, map_sub, coeff_count_sq, coeff_count] using h

theorem treeTotal_square (n : ℕ) :
    treeTotal n (fun t => entropy t ^ 2) =
      (catalan n : ℚ) - catalan (n + 1) + catalan (n + 2) - 4 * dRec (n + 1) := by
  have h := congrArg (coeff (n + 1)) square_series_closed
  have hfour : coeff (n + 1) (4 : PowerSeries ℚ) = 0 := coeff_nat_succ n 4
  simpa only [squareSeries, branchSeries, dSeries, coeff_succ_X_mul,
    coeff_treeSeries, map_sub, map_add, hfour, coeff_count,
    coeff_count_sq, coeff_ofNat_mul, coeff_mk, add_zero, Nat.add_assoc] using h

theorem dClosed_step (n : ℕ) :
    dClosed (n + 1) = (catalan n : ℚ) - dClosed n / 2 := by
  have hsum :
      (∑ j ∈ Finset.range n, (-1 / 2 : ℚ) ^ (n - j) * (catalan j : ℚ)) =
      (-1 / 2 : ℚ) *
        ∑ j ∈ Finset.range n, (-1 / 2 : ℚ) ^ (n - 1 - j) * (catalan j : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have he : n - j = (n - 1 - j) + 1 := by omega
    rw [he, pow_succ]
    ring
  simp only [dClosed, Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self,
    pow_zero, one_mul, pow_succ]
  rw [hsum]
  ring

theorem dRec_eq_closed (n : ℕ) : dRec n = dClosed n := by
  induction n with
  | zero => norm_num [dRec, dClosed]
  | succ n ih => rw [dRec, dClosed_step, ih]

/-- Uniform/PDA mean, with n+1 leaves. -/
theorem uniform_mean (n : ℕ) : uniform n entropy = 3 * n / (n + 2 : ℚ) := by
  rw [uniform, treeTotal_entropy, catalan_ratio]
  have hc := catalan_ne_zero n
  have hn : (n + 2 : ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem uniform_variance_catalan (n : ℕ) :
    variance (uniform n) =
      ((catalan n : ℚ) - catalan (n + 1) + catalan (n + 2) -
        4 * dClosed (n + 1)) / catalan n - (3 * n / (n + 2 : ℚ)) ^ 2 := by
  rw [variance, uniform_mean, uniform, treeTotal_square, dRec_eq_closed]

/-- A nonrecursive formula for every finite-size PDA variance. -/
theorem uniform_variance (n : ℕ) :
    variance (uniform n) =
      2 * (2 * n + 1 : ℚ) * ((n : ℚ) ^ 2 + 5 * n + 12) /
        ((n + 2 : ℚ) ^ 2 * (n + 3)) - 4 * dClosed (n + 1) / (catalan n : ℚ) := by
  rw [uniform_variance_catalan, show n + 2 = (n + 1) + 1 by omega,
    catalan_ratio (n + 1), catalan_ratio n]
  push_cast
  have hc := catalan_ne_zero n
  have h₂ : (n + 2 : ℚ) ≠ 0 := by positivity
  have h₃ : (n + 3 : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-- Constant-storage recurrence for all finite-size PDA variances. -/
theorem uniform_variance_step (n : ℕ) :
    variance (uniform (n + 1)) =
      ((n : ℚ) - 1) * (n : ℚ) ^ 2 * (n + 1) /
        (2 * (n + 2 : ℚ) * (n + 3) ^ 2 * (n + 4)) -
      (n + 2 : ℚ) / (4 * (2 * n + 1)) * variance (uniform n) := by
  rw [uniform_variance, uniform_variance, ← dRec_eq_closed, ← dRec_eq_closed,
    dRec, catalan_ratio n]
  push_cast
  have hc := catalan_ne_zero n
  have h₁ : (2 * n + 1 : ℚ) ≠ 0 := by positivity
  have h₂ : (n + 2 : ℚ) ≠ 0 := by positivity
  have h₃ : (n + 3 : ℚ) ≠ 0 := by positivity
  have h₄ : (n + 4 : ℚ) ≠ 0 := by positivity
  field_simp
  ring

end B2Variance
