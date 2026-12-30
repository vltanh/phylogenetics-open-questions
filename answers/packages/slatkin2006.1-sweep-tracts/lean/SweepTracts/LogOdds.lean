module

public import SweepTracts.Offspring

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

private theorem log_mean (n : ℕ) (p y : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hy : 0 < y) (f : ℕ → ℝ) (hf : ∀ i ≤ n, 0 < f i)
    (he : ∑ i ∈ Finset.range (n+1), offspring n p i * f i ≤ y) :
    ∑ i ∈ Finset.range (n+1), offspring n p i * Real.log (f i) ≤ Real.log y := by
  have h (i) (hi : i ≤ n) : Real.log (f i) ≤ Real.log y + f i / y - 1 := by
    have h₀ := Real.log_le_sub_one_of_pos (div_pos (hf i hi) hy)
    rw [Real.log_div (hf i hi).ne' hy.ne'] at h₀
    linarith
  have hm := Finset.sum_le_sum (s := Finset.range (n+1)) fun i hi =>
    mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (offspring_nonneg n p hp hp' i)
  simp only [mul_sub,mul_add,mul_one,← mul_div_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_div, ← Finset.sum_mul,offspring_sum,one_mul] at hm
  linarith [(div_le_one hy).mpr he]

theorem log_carriers (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    Real.log ((n+1:ℝ)*p) ≤
      ∑ i ∈ Finset.range (n+1), offspring n p i * Real.log (i+1:ℝ) := by
  have hm := log_mean n p 1 hp.le hp' one_pos (fun i => (n+1:ℝ)*p/(i+1))
    (fun i _ => by positivity) (offspring_inverse n p hp')
  have he (i : ℕ) := Real.log_div (by positivity : (n+1:ℝ)*p ≠ 0)
    (by positivity : (i+1:ℝ) ≠ 0)
  simp_rw [he,
    mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,offspring_sum,one_mul,Real.log_one] at hm
  linarith

theorem log_others (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∑ i ∈ Finset.range (n+1), offspring n p i * Real.log (n-i+1:ℝ) ≤
      Real.log (n*(1-p)+1:ℝ) := by
  refine log_mean n p _ hp hp' (add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp')) one_pos)
    (fun i => (n-i+1:ℝ)) (fun i hi => ?_) ?_
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast hi)) one_pos
  · simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,offspring_sum,offspring_mean]
    linarith

/-- `lem:counts` Expected growth of regularized log odds. -/
theorem odds_growth (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    Real.log ((n+1:ℝ)*p) - Real.log (n*(1-p)+1:ℝ) ≤
    ∑ i ∈ Finset.range (n+1), offspring n p i * odds n i := by
  conv_rhs => simp only [odds,mul_sub,Finset.sum_sub_distrib]
  exact sub_le_sub (log_carriers n p hp hp') (log_others n p hp.le hp')

end SweepTracts
