module

public import SweepTracts.CountDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable (n : ℕ) (p : ℝ)

theorem offspring_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (i : ℕ) : 0 ≤ offspring n p i := by
  have : 0 ≤ 1-p := sub_nonneg.mpr hp'
  unfold offspring
  positivity

theorem offspring_sum : ∑ i ∈ Finset.range (n+1), offspring n p i = 1 := by
  unfold offspring
  rw [← add_pow]
  simp

theorem offspring_pgf (a : ℝ) :
    ∑ i ∈ Finset.range (n+1), offspring n p i * a^i = (p*a + (1-p))^n := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold offspring
  rw [mul_pow]
  ring

private theorem choose_next (i : ℕ) :
    ((n+1).choose (i+1):ℝ) * (i+1) = (n+1 : ℝ) * n.choose i := by
  have h := (Nat.choose_succ_right_eq (n+1) i).trans (Nat.choose_mul_succ_eq n i).symm
  rw [mul_comm (n+1:ℝ)]
  exact_mod_cast h

private theorem shifted_term (i : ℕ) :
    offspring (n+1) p (i+1) * (i+1 : ℝ) = (n+1 : ℝ)*p * offspring n p i := by
  simp only [offspring,pow_succ,Nat.add_sub_add_right,mul_assoc,choose_next]
  ring

/-- `lem:counts` Expected carrier count under binomial reproduction. -/
theorem offspring_mean : ∑ i ∈ Finset.range (n+1), offspring n p i * i = n*p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,shifted_term,
      ← Finset.mul_sum,offspring_sum,mul_one]

/-- `lem:counts` Reciprocal moment of the regularized carrier count. -/
theorem offspring_inverse (hp : p ≤ 1) :
    ∑ i ∈ Finset.range (n+1), offspring n p i * (((n:ℝ)+1)*p / (i+1)) ≤ 1 := by
  have h (i : ℕ) : offspring n p i * (((n:ℝ)+1)*p / (i+1)) =
      offspring (n+1) p (i+1) := by
    rw [← mul_div_assoc,div_eq_iff (by positivity),shifted_term,mul_comm]
  simp_rw [h]
  have he := offspring_sum (n+1) p
  rw [Finset.sum_range_succ'] at he
  have h₀ : 0 ≤ offspring (n+1) p 0 := by
    have := sub_nonneg.mpr hp
    simp [offspring]
    positivity
  linarith

theorem offspring_endpoints (i : ℕ) (hi : i ≤ n) :
    offspring n 0 i = (if i = 0 then 1 else 0) ∧
    offspring n 1 i = (if i = n then 1 else 0) := by
  constructor
  · by_cases h : i = 0 <;> simp [offspring,h,zero_pow]
  · by_cases h : i = n
    · simp [offspring,h]
    · simp [offspring,h,zero_pow (show n-i ≠ 0 by omega)]

end SweepTracts
