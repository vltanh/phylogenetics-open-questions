import B2Variance.Shapes
import B2Variance.Yule

namespace B2Variance
open PowerSeries

theorem coeff_treeSeries (n : ℕ) (f : Tree → ℚ) :
    coeff n (treeSeries f) = treeTotal n f := rfl

theorem coeff_treeSeries_mul (n : ℕ) (f g : Tree → ℚ) :
    coeff n (treeSeries f * treeSeries g) =
      ∑ i : Fin (n + 1), treeTotal i.val f * treeTotal (n - i.val) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  simp only [coeff_treeSeries, Finset.sum_range]

theorem fork_first_total (xs ys : List Tree) :
    total xs (fun a => total ys (fun b => entropy (.fork a b))) =
      (xs.length : ℚ) * ys.length +
        (total xs entropy * ys.length + xs.length * total ys entropy) / 2 := by
  simp only [entropy, total_add, total_div, total_const, total_mul, total_mul_right]
  ring

theorem fork_square_total (xs ys : List Tree) :
    total xs (fun a => total ys (fun b => entropy (.fork a b) ^ 2)) =
      (xs.length : ℚ) * ys.length + total xs entropy * ys.length +
        xs.length * total ys entropy +
        (total xs (fun a => entropy a ^ 2) * ys.length +
          xs.length * total ys (fun b => entropy b ^ 2) +
          2 * total xs entropy * total ys entropy) / 4 := by
  have h (a b : Tree) : entropy (.fork a b) ^ 2 =
      1 + entropy a + entropy b +
        entropy a ^ 2 / 4 + entropy b ^ 2 / 4 + entropy a * entropy b / 2 := by
    simp only [entropy]
    ring
  simp only [h, total_add, total_div, total_const, total_mul, total_mul_right]
  ring

theorem count_series_equation :
    countSeries = 1 + X * countSeries ^ 2 := by
  ext n
  cases n with
  | zero => simp [countSeries, treeSeries, treeTotal, shapes, total]
  | succ n =>
    simp only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
      coeff_succ_X_mul, pow_two]
    change treeTotal (n + 1) (fun _ => 1) =
      coeff n (treeSeries (fun _ => 1) * treeSeries (fun _ => 1))
    rw [count_eq_catalan, coeff_treeSeries_mul, catalan_succ]
    push_cast
    simp only [count_eq_catalan]

theorem mean_series_equation :
    2 * meanSeries = X * (2 * countSeries ^ 2 +
      meanSeries * countSeries + countSeries * meanSeries) := by
  ext n
  cases n with
  | zero => simp [meanSeries, treeSeries, treeTotal, shapes, total, entropy]
  | succ n =>
    simp only [coeff_ofNat_mul, coeff_succ_X_mul, map_add, pow_two]
    change 2 * treeTotal (n + 1) entropy =
      2 * coeff n (treeSeries (fun _ => 1) * treeSeries (fun _ => 1)) +
        coeff n (treeSeries entropy * treeSeries (fun _ => 1)) +
        coeff n (treeSeries (fun _ => 1) * treeSeries entropy)
    rw [treeTotal_fork, coeff_treeSeries_mul, coeff_treeSeries_mul, coeff_treeSeries_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [fork_first_total]
    simp only [treeTotal, total_const, mul_one]
    ring

theorem square_series_equation :
    4 * squareSeries = X * (4 * countSeries ^ 2 +
      4 * meanSeries * countSeries + 4 * countSeries * meanSeries +
      squareSeries * countSeries + countSeries * squareSeries + 2 * meanSeries ^ 2) := by
  ext n
  cases n with
  | zero => simp [squareSeries, treeSeries, treeTotal, shapes, total, entropy]
  | succ n =>
    simp only [coeff_ofNat_mul, coeff_succ_X_mul, map_add, pow_two,
      mul_assoc]
    change 4 * treeTotal (n + 1) (fun t => entropy t ^ 2) =
      4 * coeff n (treeSeries (fun _ => 1) * treeSeries (fun _ => 1)) +
        4 * coeff n (treeSeries entropy * treeSeries (fun _ => 1)) +
        4 * coeff n (treeSeries (fun _ => 1) * treeSeries entropy) +
        coeff n (treeSeries (fun t => entropy t ^ 2) * treeSeries (fun _ => 1)) +
        coeff n (treeSeries (fun _ => 1) * treeSeries (fun t => entropy t ^ 2)) +
        2 * coeff n (treeSeries entropy * treeSeries entropy)
    rw [treeTotal_fork]
    simp only [coeff_treeSeries_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [fork_square_total]
    simp only [treeTotal, total_const, mul_one]
    ring

theorem count_reciprocal : (1 - branchSeries) * countSeries = 1 := by
  have h := count_series_equation
  dsimp [branchSeries]
  linear_combination h

theorem branch_quadratic : (X : PowerSeries ℚ) = branchSeries - branchSeries ^ 2 := by
  have h := count_series_equation
  dsimp [branchSeries]
  linear_combination -X * h

theorem mean_series_closed : meanSeries = countSeries ^ 2 - countSeries := by
  have hm := mean_series_equation
  have hc := count_series_equation
  have hzero : 2 * ((1 - branchSeries) * meanSeries - (countSeries - 1)) = 0 := by
    dsimp [branchSeries]
    linear_combination hm - 2 * hc
  have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R := ℚ)) h
    norm_num at this
  have ha : (1 - branchSeries) * meanSeries = countSeries - 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left htwo)
  calc
    meanSeries = countSeries * ((1 - branchSeries) * meanSeries) := by
      rw [← mul_assoc, mul_comm countSeries, count_reciprocal, one_mul]
    _ = countSeries * (countSeries - 1) := by rw [ha]
    _ = countSeries ^ 2 - countSeries := by ring

theorem d_series_linear :
    2 * dSeries + X * dSeries = 2 + 2 * branchSeries := by
  ext n
  cases n with
  | zero => simp [dSeries, dRec, branchSeries]
  | succ n =>
    simp only [branchSeries, map_add, coeff_ofNat_mul, coeff_succ_X_mul]
    change 2 * dRec (n + 1) + dRec n = 0 + 2 * treeTotal n (fun _ => 1)
    rw [dRec, count_eq_catalan]
    ring

theorem branch_one_add_ne_zero : (1 : PowerSeries ℚ) + branchSeries ≠ 0 := by
  intro h
  have := congrArg (constantCoeff (R := ℚ)) h
  norm_num [branchSeries] at this

theorem branch_two_sub_ne_zero : (2 : PowerSeries ℚ) - branchSeries ≠ 0 := by
  intro h
  have := congrArg (constantCoeff (R := ℚ)) h
  norm_num [branchSeries] at this

theorem d_series_reciprocal : (2 - branchSeries) * dSeries = 2 := by
  have hd := d_series_linear
  have hb := branch_quadratic
  have hz : (1 + branchSeries) * ((2 - branchSeries) * dSeries - 2) = 0 := by
    linear_combination hd - dSeries * hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left branch_one_add_ne_zero)

/-- The second-moment series, reduced to Catalan series and one linear denominator. -/
theorem square_series_closed :
    X * squareSeries = branchSeries + 4 - countSeries + countSeries ^ 2 - 4 * dSeries := by
  let E := branchSeries + 4 - countSeries + countSeries ^ 2 - 4 * dSeries
  have hs := square_series_equation
  rw [mean_series_closed] at hs
  have hs' : 2 * (2 - branchSeries) * (X * squareSeries) =
      2 * branchSeries ^ 2 * (countSeries ^ 2 + 2 * countSeries - 1) := by
    dsimp [branchSeries] at *
    linear_combination X * hs
  have he : (2 - branchSeries) * E =
      branchSeries ^ 2 * (countSeries ^ 2 + 2 * countSeries - 1) := by
    have hc := count_reciprocal
    have hd := d_series_reciprocal
    dsimp [E]
    linear_combination (branchSeries * countSeries + 2 * branchSeries +
      2 * countSeries) * hc - 4 * hd
  have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R := ℚ)) h
    norm_num at this
  apply mul_left_cancel₀ (mul_ne_zero htwo branch_two_sub_ne_zero)
  change 2 * (2 - branchSeries) * (X * squareSeries) = 2 * (2 - branchSeries) * E
  rw [hs']
  calc
    2 * branchSeries ^ 2 * (countSeries ^ 2 + 2 * countSeries - 1) =
        2 * ((2 - branchSeries) * E) := by rw [he]; ring
    _ = _ := by ring

end B2Variance
