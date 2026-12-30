module
public import RandomClippedNJ.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem exponentialTail {X : Type} [Fintype X] (w f : X → ℝ) (v t : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hv : 0 < v) (ht : 0 ≤ t)
    (hmgf : ∀ s : ℝ, ∑ x, w x * Real.exp (s * f x) ≤ Real.exp (s^2 * v / 2)) :
    ∑ x ∈ univ.filter (fun x => t < |f x|), w x ≤ 2 * Real.exp (-t^2 / (2*v)) := by
  let s := t/v
  have hs : 0 ≤ s := div_nonneg ht hv.le
  let p (x : X) := Real.exp (s*f x)
  let q (x : X) := Real.exp (-s*f x)
  have h : (∑ x ∈ univ.filter (fun x => t < |f x|), w x) * Real.exp (s*t) ≤
      2 * Real.exp (s^2*v/2) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ x ∈ univ.filter (fun x => t < |f x|), w x * (p x + q x) := by
        refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x)
        rcases le_total 0 (f x) with hp | hm
        · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left
            ((abs_of_nonneg hp) ▸ (mem_filter.mp hx).2.le) hs
        · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
          rw [neg_mul, ← mul_neg]
          exact mul_le_mul_of_nonneg_left
            ((abs_of_nonpos hm) ▸ (mem_filter.mp hx).2.le) hs
      _ ≤ ∑ x, w x * (p x + q x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
          mul_nonneg (hw x) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ ≤ _ := by
        have hneg := hmgf (-s)
        rw [neg_sq] at hneg
        simp only [p,q,mul_add,sum_add_distrib]
        rw [two_mul]
        exact add_le_add (hmgf s) hneg
  apply le_of_mul_le_mul_right _ (Real.exp_pos (s*t))
  rw [mul_assoc, ← Real.exp_add, show -t^2 / (2*v) + s*t = s^2*v/2 by
    unfold s
    field_simp
    ring]
  exact h

theorem radiusTail {X : Type} [Fintype X] (w f : X → ℝ) (n : ℕ) (v : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : 1 ≤ n) (hv : 0 < v)
    (hmgf : ∀ s : ℝ, ∑ x, w x * Real.exp (s * f x) ≤ Real.exp (s^2 * v / 2)) :
    ∑ x ∈ univ.filter (fun x => Real.sqrt (12 * v * Real.log n) < |f x|), w x ≤
      2 / (n : ℝ)^6 := by
  have hlog := Real.log_natCast_nonneg n
  refine (exponentialTail w f v _ hw hv (Real.sqrt_nonneg _) hmgf).trans_eq ?_
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sq_sqrt (by positivity),
    show -(12 * v * Real.log n) / (2 * v) = -Real.log ((n : ℝ)^6) by
      rw [Real.log_pow]
      field_simp
      norm_num
      ring,
    Real.exp_neg, Real.exp_log (by positivity), div_eq_mul_inv]

end RandomClippedNJ
