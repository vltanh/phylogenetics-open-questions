module

public import QuartetReplication.Decision

@[expose] public section

open Finset Real
open scoped Classical

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

omit finiteI finiteK finiteΩ in
theorem cell_distance (a r : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    (a-r)^2 / 4 ≤ a * log a - a * log r + (r-a) := by
  have sqa := sq_sqrt ha
  have sqr := sq_sqrt hr.le
  have qa : √a ≤ 1 := by nlinarith [sqrt_nonneg a]
  have qr : √r ≤ 1 := by nlinarith [sqrt_nonneg r]
  have dist : (a-r)^2 / 4 ≤ (√a - √r)^2 := by
    have e : a-r = (√a - √r) * (√a + √r) := by nlinarith
    have h : (√a + √r)^2 ≤ 4 := by nlinarith [sqrt_nonneg a, sqrt_nonneg r]
    rw [e, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (√a - √r))]
  refine dist.trans ?_
  by_cases z : a = 0
  · simp [z, sq_sqrt hr.le]
  have pa := lt_of_le_of_ne ha (Ne.symm z)
  have h := log_le_sub_one_of_pos (div_pos (sqrt_pos.2 hr) (sqrt_pos.2 pa))
  rw [log_div (sqrt_pos.2 hr).ne' (sqrt_pos.2 pa).ne', log_sqrt hr.le, log_sqrt ha] at h
  have e : a * (√r / √a) = √a * √r := by
    rw [← mul_div_assoc, div_eq_iff (sqrt_pos.2 pa).ne']
    calc
      _ = (√a)^2 * √r := by rw [sqa]
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_left h ha]

omit finiteI finiteΩ in
theorem report_distance (a r : K → ℝ) (ha : ∀ x, 0 ≤ a x) (has : ∑ x, a x = 1)
    (hr : ∀ x, 0 < r x) (hrs : ∑ x, r x = 1) :
    ∑ x, (a x - r x)^2 / 4 ≤ (∑ x, a x * log (a x)) - ∑ x, a x * log (r x) := by
  have h := sum_le_sum (s := univ) fun x _ => cell_distance (a x) (r x) (ha x)
    ((single_le_sum (f := a) (fun z _ => ha z) (mem_univ x)).trans has.le) (hr x)
    ((single_le_sum (f := r) (fun z _ => (hr z).le) (mem_univ x)).trans hrs.le)
  simpa only [sum_add_distrib, sum_sub_distrib, has, hrs, sub_self, add_zero] using h

omit finiteΩ in
theorem empirical_gap (w : I → ℝ) (a r : I → K → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i x, 0 ≤ a i x) (has : ∀ i, ∑ x, a i x = 1)
    (hr : ∀ i x, 0 < r i x) (hrs : ∀ i, ∑ x, r i x = 1) :
    ∑ i, w i * ∑ x, (a i x - r i x)^2 / 4 ≤
      (∑ i, w i * ∑ x, a i x * log (a i x)) - ∑ i, w i * ∑ x, a i x * log (r i x) := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (report_distance (a i) (r i) (ha i) (has i)
    (hr i) (hrs i)) (hw i)

end QuartetReplication
