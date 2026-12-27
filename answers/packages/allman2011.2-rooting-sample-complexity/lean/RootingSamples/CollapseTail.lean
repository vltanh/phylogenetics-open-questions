import RootingSamples.Defs

/-! Uniform collapse tail from the explicit Kingman first-holding-time recurrence.
Source-reviewed and uncompiled; the stochastic recurrence boundary is defined in Defs. -/

open scoped BigOperators
open MeasureTheory

namespace RootingSamples


theorem collapseRate_gt_one (n : ℕ) : 1 < CollapseRate n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold CollapseRate
  nlinarith [sq_nonneg (n : ℝ)]

theorem collapseCoeff_bounds (n : ℕ) : 1 ≤ CollapseCoeff n ∧ CollapseCoeff n < 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : 0 < (n : ℝ) + 3 := by positivity
  unfold CollapseCoeff
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith
  · apply (div_lt_iff₀ hd).mpr
    nlinarith

theorem collapseCoeff_mono {n m : ℕ} (hnm : n ≤ m) :
    CollapseCoeff n ≤ CollapseCoeff m := by
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hd₁ : 0 < (n : ℝ) + 3 := by positivity
  have hd₂ : 0 < (m : ℝ) + 3 := by positivity
  unfold CollapseCoeff
  apply (div_le_div_iff₀ hd₁ hd₂).mpr
  nlinarith

/-- The coefficient recursion cancels the exponential convolution denominator. -/
theorem collapseCoeff_rec (n : ℕ) :
    (CollapseRate n - 1) * CollapseCoeff (n + 1) = CollapseRate n * CollapseCoeff n := by
  unfold CollapseRate CollapseCoeff
  push_cast
  field_simp [show (n : ℝ) + 3 ≠ 0 by positivity,
    show (n : ℝ) + 1 + 3 ≠ 0 by positivity]
  <;> ring

/-- The same coefficient is the telescoping exponential-moment product. -/
theorem collapseCoeff_product (n : ℕ) :
    (∏ i ∈ Finset.range n, CollapseRate i / (CollapseRate i - 1)) = CollapseCoeff n := by
  induction n with
  | zero => norm_num [CollapseCoeff]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← mul_div_assoc]
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr (collapseRate_gt_one n)))).mpr
    nlinarith [collapseCoeff_rec n]

/-- An exact scalar convolution identity.  No division by `rate - 1` is used:
the displayed coefficient relation is all that is needed. -/
theorem exponential_convolution (rate a b t : ℝ)
    (hcoeff : (rate - 1) * b = rate * a) :
    Real.exp (-(rate * t)) +
      (∫ s in 0..t, rate * Real.exp (-(rate * s)) * (a * Real.exp (-(t - s)))) =
      b * Real.exp (-t) + (1 - b) * Real.exp (-(rate * t)) := by
  have hexp (s : ℝ) :
      Real.exp (-(rate * s)) * Real.exp (-(t - s)) =
        Real.exp (-t) * Real.exp ((1 - rate) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hderiv (s : ℝ) :
      HasDerivAt (fun u : ℝ => (-b * Real.exp (-t)) * Real.exp ((1 - rate) * u))
        (rate * Real.exp (-(rate * s)) * (a * Real.exp (-(t - s)))) s := by
    have hbase :
        HasDerivAt (fun u : ℝ => (-b * Real.exp (-t)) * Real.exp ((1 - rate) * u))
          ((-b * Real.exp (-t)) * (Real.exp ((1 - rate) * s) * (1 - rate))) s := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id s).const_mul (1 - rate)).exp.const_mul (-b * Real.exp (-t)))
    have hvalue : rate * Real.exp (-(rate * s)) * (a * Real.exp (-(t - s))) =
        (-b * Real.exp (-t)) * (Real.exp ((1 - rate) * s) * (1 - rate)) := by
      calc
        rate * Real.exp (-(rate * s)) * (a * Real.exp (-(t - s))) =
            (rate * a) * (Real.exp (-(rate * s)) * Real.exp (-(t - s))) := by ring
        _ = (rate * a) * (Real.exp (-t) * Real.exp ((1 - rate) * s)) := by rw [hexp]
        _ = (-b * Real.exp (-t)) * (Real.exp ((1 - rate) * s) * (1 - rate)) := by
          rw [← hcoeff]
          ring
    rw [hvalue]
    exact hbase
  have hint : IntervalIntegrable
      (fun s : ℝ => rate * Real.exp (-(rate * s)) * (a * Real.exp (-(t - s))))
      volume 0 t := by
    have hcont : Continuous
        (fun s : ℝ => rate * Real.exp (-(rate * s)) * (a * Real.exp (-(t - s)))) := by
      fun_prop
    exact hcont.intervalIntegrable 0 t
  have hend : Real.exp (-t) * Real.exp ((1 - rate) * t) = Real.exp (-(rate * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hconv :
      (∫ s in 0..t, rate * Real.exp (-(rate * s)) * (a * Real.exp (-(t - s)))) =
      b * (Real.exp (-t) - Real.exp (-(rate * t))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint]
    simp only [mul_zero, Real.exp_zero, mul_one]
    calc
      (-b * Real.exp (-t)) * Real.exp ((1 - rate) * t) - (-b * Real.exp (-t)) =
          b * Real.exp (-t) - b * (Real.exp (-t) * Real.exp ((1 - rate) * t)) := by ring
      _ = b * (Real.exp (-t) - Real.exp (-(rate * t))) := by rw [hend]; ring
  rw [hconv]
  ring

/-- Uniform exact-coefficient survival bound for any family satisfying the
standard finite holding-time recurrence.  `n` means `n + 2` entering lineages. -/
theorem collapse_tail_bound {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    f n t ≤ CollapseCoeff n * Real.exp (-t) := by
  induction n generalizing t with
  | zero => rw [h.base t ht]; norm_num [CollapseCoeff]
  | succ n ih =>
    have hcomp : Continuous (fun s : ℝ => f n (t - s)) :=
      (h.continuous n).comp (continuous_const.sub continuous_id)
    have hactual : Continuous (fun s : ℝ =>
        CollapseRate n * Real.exp (-(CollapseRate n * s)) * f n (t - s)) := by
      exact (continuous_const.mul
        (continuous_const.mul continuous_id).neg.rexp).mul hcomp
    have henvelope : Continuous (fun s : ℝ =>
        CollapseRate n * Real.exp (-(CollapseRate n * s)) *
          (CollapseCoeff n * Real.exp (-(t - s)))) := by fun_prop
    have hmono :
        (∫ s in 0..t, CollapseRate n * Real.exp (-(CollapseRate n * s)) * f n (t - s)) ≤
        (∫ s in 0..t, CollapseRate n * Real.exp (-(CollapseRate n * s)) *
          (CollapseCoeff n * Real.exp (-(t - s)))) := by
      apply intervalIntegral.integral_mono_on ht
        (hactual.intervalIntegrable 0 t) (henvelope.intervalIntegrable 0 t)
      intro s hs
      apply mul_le_mul_of_nonneg_left (ih (t - s) (sub_nonneg.mpr hs.2))
      exact mul_nonneg (le_of_lt (lt_trans zero_lt_one (collapseRate_gt_one n)))
        (Real.exp_nonneg _)
    calc
      f (n + 1) t = Real.exp (-(CollapseRate n * t)) +
          ∫ s in 0..t, CollapseRate n * Real.exp (-(CollapseRate n * s)) * f n (t - s) :=
        h.step n t ht
      _ ≤ Real.exp (-(CollapseRate n * t)) +
          ∫ s in 0..t, CollapseRate n * Real.exp (-(CollapseRate n * s)) *
            (CollapseCoeff n * Real.exp (-(t - s))) := add_le_add_right hmono _
      _ = CollapseCoeff (n + 1) * Real.exp (-t) +
          (1 - CollapseCoeff (n + 1)) * Real.exp (-(CollapseRate n * t)) :=
        exponential_convolution _ _ _ _ (collapseCoeff_rec n)
      _ ≤ CollapseCoeff (n + 1) * Real.exp (-t) := by
        have hc := (collapseCoeff_bounds (n + 1)).1
        have he := Real.exp_nonneg (-(CollapseRate n * t))
        have htail := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) he
        linarith

theorem collapse_tail_uniform {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : f n t ≤ 3 * Real.exp (-t) := by
  exact (collapse_tail_bound h n t ht).trans
    (mul_le_mul_of_nonneg_right (collapseCoeff_bounds n).2.le (Real.exp_nonneg _))

theorem entering_tail_bound {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    {k maximum : ℕ} (hk : k ≤ maximum) (t : ℝ) (ht : 0 ≤ t) :
    enteringTail f k t ≤ CollapseCoeff (maximum - 2) * Real.exp (-t) := by
  unfold enteringTail
  split_ifs with hsmall
  · exact mul_nonneg (le_trans zero_le_one (collapseCoeff_bounds (maximum - 2)).1)
      (Real.exp_nonneg _)
  · exact (collapse_tail_bound h (k - 2) t ht).trans
      (mul_le_mul_of_nonneg_right (collapseCoeff_mono (Nat.sub_le_sub_right hk 2))
        (Real.exp_nonneg _))

/-- Conditioning on any finite distribution of prior clade histories preserves
the size-specific coefficient.  The histories may enter with different counts. -/
theorem mixed_collapse_tail {α : Type*} [Fintype α] {f : ℕ → ℝ → ℝ}
    (h : CollapseRecurrence f) (weights : α → ℝ) (hw : Distribution weights)
    (count : α → ℕ) (maximum : ℕ) (hcount : ∀ a, count a ≤ maximum)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ a, weights a * enteringTail f (count a) t) ≤
      CollapseCoeff (maximum - 2) * Real.exp (-t) := by
  calc
    (∑ a, weights a * enteringTail f (count a) t) ≤
        ∑ a, weights a * (CollapseCoeff (maximum - 2) * Real.exp (-t)) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (entering_tail_bound h (hcount a) t ht) (hw.1 a)
    _ = CollapseCoeff (maximum - 2) * Real.exp (-t) := by
      rw [← Finset.sum_mul, hw.2, one_mul]

theorem mixed_collapse_tail_uniform {α : Type*} [Fintype α] {f : ℕ → ℝ → ℝ}
    (h : CollapseRecurrence f) (weights : α → ℝ) (hw : Distribution weights)
    (count : α → ℕ) (maximum : ℕ) (hcount : ∀ a, count a ≤ maximum)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ a, weights a * enteringTail f (count a) t) ≤ 3 * Real.exp (-t) := by
  exact (mixed_collapse_tail h weights hw count maximum hcount t ht).trans
    (mul_le_mul_of_nonneg_right (collapseCoeff_bounds (maximum - 2)).2.le
      (Real.exp_nonneg _))

/-- The isolation-stem budget that makes the added-information mass at most
one twenty-fourth of the original quintet signal. -/
theorem isolation_stem_budget {ε t q : ℝ} (hε : 0 < ε)
    (ht : Real.log (72 / ε) ≤ t) (hq : q ≤ 3 * Real.exp (-t)) : q ≤ ε / 24 := by
  have harg : 0 < 72 / ε := div_pos (by norm_num) hε
  have he : Real.exp (-t) ≤ Real.exp (-Real.log (72 / ε)) :=
    Real.exp_le_exp.mpr (by linarith)
  simp only [Real.exp_neg, Real.exp_log harg, inv_div] at he hq
  linarith

end RootingSamples
