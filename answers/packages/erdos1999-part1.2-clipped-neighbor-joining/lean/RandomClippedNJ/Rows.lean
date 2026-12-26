module
public import RandomClippedNJ.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

private lemma polylog_decay (d : ℕ) (α : ℝ) (hα : α < 1) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ d * (n : ℝ) ^ α / n) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (d : ℝ) (sub_pos.mpr hα)).tendsto_div_nhds_zero
  refine (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, Real.rpow_natCast, Real.rpow_sub hn', Real.rpow_one,
    div_div_eq_mul_div]

private lemma log_grows : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma row_budget (L K : ℕ → ℕ) (a : ℝ) (ha : 0 < a) (H : ℕ → ℝ)
    (hH : ∀ᶠ n in atTop, 1 ≤ H n) (hL : ∀ᶠ n in atTop, Real.log (L n : ℝ) ≤ H n)
    (hX : Tendsto (fun n => H n ^ 2 * K n * Real.log (n : ℝ) / n) atTop (nhds 0)) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) := by
  have h := (hX.add (hX.const_mul 3).sqrt).const_mul a
  rw [mul_zero, Real.sqrt_zero, add_zero, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards with n
    have := Real.log_natCast_nonneg (L n)
    unfold rowTolerance
    positivity
  filter_upwards [hH, hL, log_grows.eventually (eventually_ge_atTop 1)] with n hHn hLn hn
  have h₀ : 0 ≤ H n := zero_le_one.trans hHn
  have e : 3 * (H n ^ 2 * K n * Real.log (n : ℝ) / n) =
      H n ^ 2 * (3 * K n * Real.log (n : ℝ) / n) := by ring
  unfold rowTolerance
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₀, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha.le
  calc
    _ ≤ H n * ((K n : ℝ) / n + Real.sqrt (3 * K n * Real.log n / n)) :=
      mul_le_mul_of_nonneg_right hLn (by positivity)
    _ ≤ _ := by
      rw [mul_add, ← mul_div_assoc]
      apply add_le_add_left
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (le_self_pow₀ hHn (by decide : 2 ≠ 0)) (Nat.cast_nonneg (K n))).trans
          (le_mul_of_one_le_right (by positivity) hn)) (Nat.cast_nonneg _)

private lemma uniform_window (d : ℕ) (L K : ℕ → ℕ) (a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hL : Tendsto L atTop atTop)
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤
      C * (Real.log (L n) + Real.log (n : ℝ)) ^ d * Real.log (n : ℝ))
    (hbudget : Tendsto (fun n =>
      (Real.log (L n : ℝ)) ^ (d + 2) * (Real.log (n : ℝ)) ^ 2 / n) atTop (nhds 0)) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) := by
  let H := fun n : ℕ => max (Real.log (L n : ℝ)) (Real.log (n : ℝ))
  have hH : ∀ᶠ n in atTop, 1 ≤ H n := by
    filter_upwards [(log_grows.comp hL).eventually (eventually_ge_atTop 1)] with n hn
    exact hn.trans (le_max_left _ _)
  refine row_budget L K a ha H hH (Eventually.of_forall fun _ => le_max_left _ _) ?_
  have hn : Tendsto (fun n : ℕ =>
      Real.log (n : ℝ) ^ (d+2) * Real.log (n : ℝ) ^ 2 / n) atTop (nhds 0) := by
    simpa only [pow_add, Real.rpow_zero, mul_one] using polylog_decay (d+2+2) 0 zero_lt_one
  have h := (hbudget.add hn).const_mul (C * 2 ^ d)
  rw [add_zero, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards with n
    have := Real.log_natCast_nonneg n
    positivity
  filter_upwards [hK] with n hk
  have hc := Real.log_natCast_nonneg (L n)
  have hn' := Real.log_natCast_nonneg n
  have hsum : Real.log (L n : ℝ) + Real.log (n : ℝ) ≤ 2 * H n := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hpow : H n ^ (d + 2) ≤ Real.log (L n : ℝ) ^ (d + 2) + Real.log (n : ℝ) ^ (d + 2) := by
    rcases max_choice (Real.log (L n : ℝ)) (Real.log (n : ℝ)) with h | h <;> unfold H <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ H n ^ 2 * (C * (2 * H n) ^ d * Real.log (n : ℝ)) * Real.log (n : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hn'
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact hk.trans (by gcongr)
    _ = C * 2 ^ d * (H n ^ (d + 2) * Real.log (n : ℝ) ^ 2 / n) := by
      rw [mul_pow, pow_add]
      ring
    _ ≤ C * 2 ^ d * ((Real.log (L n : ℝ) ^ (d + 2) + Real.log (n : ℝ) ^ (d + 2))
        * Real.log (n : ℝ) ^ 2 / n) := by gcongr
    _ = _ := by rw [add_mul, add_div]

theorem uniform_row_window (L K : ℕ → ℕ) (a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hL : Tendsto L atTop atTop)
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤
      C * (Real.log (L n) + Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ))
    (hbudget : Tendsto (fun n =>
      (Real.log (L n : ℝ)) ^ 5 * (Real.log (n : ℝ)) ^ 2 / n) atTop (nhds 0)) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) := by
  exact uniform_window 3 L K a C ha hC hL hK hbudget

theorem yule_row_window (L K : ℕ → ℕ) (a b α C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hα : α < 1) (hC : 0 ≤ C)
    (hL : ∀ᶠ n in atTop, Real.log (L n : ℝ) ≤ b * Real.log (n : ℝ))
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤ C * Real.rpow (n : ℝ) α) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) := by
  refine row_budget L K a ha (fun n => b * Real.log (n : ℝ))
    ((log_grows.const_mul_atTop hb).eventually (eventually_ge_atTop 1)) hL ?_
  have h := (polylog_decay 3 α hα).const_mul (b ^ 2 * |C|)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards with n
    have := Real.log_natCast_nonneg n
    positivity
  filter_upwards [hK] with n hk
  have := Real.log_natCast_nonneg n
  calc
    _ ≤ (b * Real.log (n : ℝ)) ^ 2 * (C * (n : ℝ) ^ α) *
        Real.log (n : ℝ) / n := by
      gcongr
      exact hk
    _ = _ := by rw [abs_of_nonneg hC]; ring

theorem quadratic_row_window (L K : ℕ → ℕ) (a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hL : Tendsto L atTop atTop)
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤
      C * (Real.log (L n) + Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ))
    (hbudget : Tendsto (fun n =>
      (Real.log (L n : ℝ)) ^ 4 * (Real.log (n : ℝ)) ^ 2 / n) atTop (nhds 0)) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) := by
  exact uniform_window 2 L K a C ha hC hL hK hbudget

end RandomClippedNJ
