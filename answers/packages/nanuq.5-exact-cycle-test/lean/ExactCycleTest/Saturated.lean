module

public import ExactCycleTest.Grid
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem lik_nonneg (p : CF) (y : Counts) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ likelihood p y := by
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hp i) _

theorem lik_mul (p q : CF) (y : Counts) :
    likelihood (fun i => p i * q i) y = likelihood p y * likelihood q y := by
  simp only [likelihood, mul_pow, Finset.prod_mul_distrib]

theorem scaled_monomial (k n : ℕ) (x : ℝ) (hn : 0 < n) (hx : 0 ≤ x) :
    x^k ≤ ((k : ℝ)/n)^k * Real.exp ((n : ℝ)*x - k) := by
  by_cases hk : k = 0
  · simpa [hk] using Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n) hx)
  have hk' : (0:ℝ) < k := by positivity
  have hn' : (0:ℝ) < n := by positivity
  let t := n*x/k - 1
  have h : x ≤ (k:ℝ)/n * Real.exp t := by
    have he : (k:ℝ)/n * (t+1) = x := by
      unfold t
      field_simp
      ring
    exact he.ge.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (by positivity))
  have ht : (k:ℝ)*t = n*x-k := by
    unfold t
    rw [mul_sub, mul_div_cancel₀ _ hk'.ne', mul_one]
  rw [← ht, Real.exp_natCast_mul, ← mul_pow]
  exact pow_le_pow_left₀ hx h _

theorem saturated_max (n : ℕ) (y : Counts) (hn : 0 < n) (hy : (∑ i, y i) = n)
    (p : CF) (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) ≤ 1) :
    likelihood p y ≤ likelihood (empirical n y) y := by
  have h : (∑ i, ((n:ℝ)*p i-y i)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hy]
    exact sub_nonpos.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) ht)
  have hi (i : Axis) : p i ^ y i ≤ empirical n y i ^ y i *
      Real.exp ((n:ℝ)*p i-y i) := scaled_monomial _ _ _ hn (hp _)
  calc
    likelihood p y ≤ ∏ i, empirical n y i ^ y i * Real.exp ((n:ℝ)*p i-y i) := by
      unfold likelihood
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      have hp' i : 0 ≤ p i ^ y i := pow_nonneg (hp i) _
      exact mul_le_mul (mul_le_mul (hi _) (hi _) (hp' _) ((hp' _).trans (hi _)))
        (hi _) (hp' _) (mul_nonneg ((hp' _).trans (hi _)) ((hp' _).trans (hi _)))
    _ = likelihood (empirical n y) y * Real.exp (∑ i, ((n:ℝ)*p i-y i)) := by
      rw [Finset.prod_mul_distrib, Real.exp_sum]
      rfl
    _ ≤ _ := mul_le_of_le_one_right (empirical_pos n y hn).le (Real.exp_le_one_iff.mpr h)

end ExactCycleTest
