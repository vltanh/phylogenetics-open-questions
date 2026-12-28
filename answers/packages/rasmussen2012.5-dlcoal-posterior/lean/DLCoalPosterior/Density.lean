module

public import DLCoalPosterior.Model

@[expose] public section

open Finset
open scoped BigOperators

namespace DLCoalPosterior

private theorem waiting_product (k : ℕ) (previous ending : ℝ) (times : List ℝ) :
    waitingDensity k previous times ending =
      (∏ j ∈ range times.length, ((k + j : ℕ) : ℝ)) *
        Real.exp ((k : ℝ) * previous + times.sum - ((k + times.length : ℕ) : ℝ) * ending) := by
  induction times generalizing k previous with
  | nil =>
    simp only [waitingDensity, List.length_nil, range_zero, prod_empty, List.sum_nil, add_zero, one_mul]
    congr 1
    ring
  | cons t ts ih =>
    simp only [waitingDensity, List.length_cons, List.sum_cons]
    rw [ih, prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one]
    have he : -(k : ℝ) * (t - previous) +
        (((k : ℝ) + 1) * t + ts.sum - ((k : ℝ) + 1 + (ts.length : ℝ)) * ending) =
        (k : ℝ) * previous + (t + ts.sum) - ((k : ℝ) + ((ts.length : ℝ) + 1)) * ending := by
      ring
    rw [← he, Real.exp_add]
    have hprod : ∏ j ∈ range ts.length, ((k : ℝ) + 1 + (j : ℝ)) =
        ∏ j ∈ range ts.length, ((k : ℝ) + ((j : ℝ) + 1)) := by
      apply prod_congr rfl
      intro j _
      ring
    rw [hprod]
    ring

private theorem product_exp_div (times : List ℝ) (d : ℝ) :
    (times.map (fun t => Real.exp t / d)).prod = Real.exp times.sum / d ^ times.length := by
  induction times with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.sum_cons, Real.exp_add, List.length_cons]
    rw [pow_succ, mul_div_mul_comm]
    ring

theorem bridge_order_statistic_density (times : List ℝ) (ending : ℝ)
    (hending : 0 < ending) (_hordered : times.Pairwise (· < ·))
    (_hinside : ∀ t ∈ times, 0 < t ∧ t < ending) :
    waitingDensity 1 0 times ending /
        (Real.exp (-ending) * (1 - Real.exp (-ending)) ^ times.length) =
      (times.length.factorial : ℝ) *
        (times.map (fun t => Real.exp t / (Real.exp ending - 1))).prod := by
  have hexp : Real.exp ending ≠ 0 := Real.exp_ne_zero _
  have hden : Real.exp ending - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hending))
  have hpow : Real.exp (-ending) * (1 - Real.exp (-ending)) ^ times.length =
      (Real.exp ending - 1) ^ times.length / Real.exp (((1 + times.length : ℕ) : ℝ) * ending) := by
    rw [Real.exp_neg, show 1 - (Real.exp ending)⁻¹ = (Real.exp ending - 1) / Real.exp ending by
      field_simp, div_pow, Real.exp_natCast_mul, pow_add, pow_one]
    field_simp
  rw [waiting_product, product_exp_div, hpow, Nat.factorial_eq_prod_range_add_one]
  push_cast
  simp only [mul_zero, zero_add, Real.exp_sub]
  have hprod : ∏ j ∈ range times.length, (1 + (j : ℝ)) =
      ∏ j ∈ range times.length, ((j : ℝ) + 1) := by
    apply prod_congr rfl
    intro j _
    ring
  rw [hprod]
  have hh : Real.exp ((1 + (times.length : ℝ)) * ending) ≠ 0 := Real.exp_ne_zero _
  field_simp

end DLCoalPosterior
