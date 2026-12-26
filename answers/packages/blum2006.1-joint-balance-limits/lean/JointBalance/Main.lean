module

public import JointBalance.Defs

@[expose] public section

namespace JointBalance

private theorem eligible_nonnegative (t : Tree) : 0 ≤ eligible t := by
  unfold eligible
  split <;> norm_num

private theorem eligible_sum_nonnegative (t : Tree) : 0 ≤ sumT eligible t := by
  induction t with
  | leaf => exact le_rfl
  | fork a b ia ib =>
    exact add_nonneg (add_nonneg (eligible_nonnegative _) ia) ib

private theorem eligible_one {t : Tree} (h : 4 ≤ leaves t) : eligible t = 1 := by
  unfold eligible
  split
  · rfl
  · contradiction

private theorem eligible_zero {t : Tree} (h : ¬ 4 ≤ leaves t) : eligible t = 0 := by
  unfold eligible
  split
  · contradiction
  · rfl

theorem eligible_count_bound (t : Tree) : (leaves t : ℚ) ≤ 3 * (sumT eligible t + 1) := by
  induction t with
  | leaf => norm_num [leaves, sumT]
  | fork a b ia ib =>
    by_cases hn : 4 ≤ leaves (.fork a b)
    · simp only [sumT, eligible_one hn, leaves, Nat.cast_add]
      linarith
    · simp only [sumT, eligible_zero hn, leaves, Nat.cast_add]
      have ht : leaves a + leaves b ≤ 3 := by simp only [leaves] at hn; omega
      have ht' : ((leaves a + leaves b : ℕ) : ℚ) ≤ 3 := by exact_mod_cast ht
      push_cast at ht'
      linarith [eligible_sum_nonnegative a, eligible_sum_nonnegative b]

private theorem corr_bound (n : ℕ) (hn : 4 ≤ n) : (3/4 : ℚ) ≤ corr n := by
  have hq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  unfold corr
  split
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · norm_num

private theorem weight_local (t : Tree) : (3/4 : ℚ) * eligible t ≤ wt t := by
  cases t with
  | leaf => norm_num [eligible, leaves, wt]
  | fork a b =>
    by_cases hn : 4 ≤ leaves a + leaves b
    · rw [eligible_one (t := .fork a b) hn]
      have hb := corr_bound (leaves a + leaves b) hn
      change (3/4 : ℚ) * 1 ≤ if 4 ≤ leaves a + leaves b then
        corr (leaves a + leaves b) * (if leaves a = leaves b then 2 else 1) else 0
      rw [if_pos hn]
      split <;> linarith
    · rw [eligible_zero (t := .fork a b) hn, mul_zero]
      change (0 : ℚ) ≤ if 4 ≤ leaves a + leaves b then
        corr (leaves a + leaves b) * (if leaves a = leaves b then 2 else 1) else 0
      rw [if_neg hn]

theorem weighted_count_bound (t : Tree) : (3/4 : ℚ) * sumT eligible t ≤ sumT wt t := by
  induction t with
  | leaf => norm_num [sumT]
  | fork a b ia ib =>
    simp only [sumT, mul_add]
    linarith [weight_local (.fork a b)]

theorem fringe_sizes_and_heights (i : Fin 4) :
    leaves (fringes i) = 7 ∧ height (fringes i) = 4 := by
  fin_cases i <;> decide

theorem fringe_values (i : Fin 4) :
    totals (fringes i) =
      (![![49/12, -1/12, -1/4], ![43/12, 0, -1/3],
         ![49/12, 0, -1/4], ![49/12, -1/2, -1/2]] : Fin 4 → Fin 3 → ℚ) i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [totals, fringes, smallCherry, smallComb, smallBalanced, sumT, bToll, g1, g2,
      num, raw, eligible, wt, corr, height, leaves, max_def]

theorem fringe_determinant : differences.det = 1/96 := by
  rw [Matrix.det_fin_three]
  norm_num [differences, fringe_values]

theorem covariance_partial_fractions (r : ℚ) (hr : 2 ≤ r) (i : Fin 3) :
    pairedMoment r i = coeff i 0 / (2 * r + 1) + coeff i 1 / (r - 1) +
      coeff i 2 / r + coeff i 3 / r ^ 2 + coeff i 4 / r ^ 3 := by
  have hn : r ≠ 0 := by linarith
  have hm : r - 1 ≠ 0 := by linarith
  have hp : 2 * r + 1 ≠ 0 := by linarith
  have hq : 2 * r + 2 ≠ 0 := by linarith
  fin_cases i <;> simp [pairedMoment, evenMoment, oddMoment, coeff] <;>
    field_simp [hn, hm, hp, hq] <;> ring

theorem covariance_constant_arithmetic (L z2 z3 : ℚ) (i : Fin 3) :
    coeff i 0 * (L - 4/3) - coeff i 2 +
      coeff i 3 * (z2 - 1) + coeff i 4 * (z3 - 1) =
    (![55/27 - 16 * L / 9 - z2 / 3,
      2 * L / 9 - 7/54 + z2 / 6,
      74 * L / 9 - 224/27 + 13 * z2 / 6 - z3 / 2] : Fin 3 → ℚ) i := by
  fin_cases i <;> simp [coeff] <;> ring

end JointBalance
