module
public import LCSThreshold.Fold
public import LCSThreshold.Repeat
public import LCSThreshold.Limit
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical


theorem sample_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Sample n m → Prop) (t s : ℝ) (hs : 0 ≤ s)
    (hit : ∀ a, E a → normalizedExpectation n + t ≤ optimalScore a) :
    uniformProbability E ≤ Real.exp (-(s*n*m*t)) * Real.cosh (s/2) ^ ((2*n-1)*m) := by
  let f (p : WordPair n) := s*((lcs p.1 p.2 : ℝ)-expectedLcs n)
  have above (a : Sample n m) (ha : E a) : s*n*m*t ≤ ∑ i, f (a i) := by
    have step := hit a ha
    unfold normalizedExpectation optimalScore at step
    have a₁ := (le_div_iff₀ (by positivity)).mp step
    have a₂ : expectedLcs n / (n:ℝ) * (n*m) = expectedLcs n*m := by
      field_simp
    simp only [f, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [add_mul, a₂] at a₁
    linarith only [mul_le_mul_of_nonneg_left a₁ hs]
  have bound := exp_bound (fun a : Sample n m => ∑ i, f (a i)) E _ above
  rw [exp_product] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [pow_mul]
  exact pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (Nat.cast_nonneg _)) (folded_mgf hn s) m

theorem sharp_tail {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Sample n m → Prop) (t : ℝ) (ht : 0 ≤ t)
    (hit : ∀ a, E a → normalizedExpectation n + t ≤ optimalScore a) :
    uniformProbability E ≤ Real.exp (-(2 * (n:ℝ)^2 * m * t^2 / (2*n-1))) := by
  have pos : 0 < 2*(n:ℝ)-1 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let s := 4 * n * t / (2*(n:ℝ)-1)
  have base := sample_tail hn hm E t s (by unfold s; positivity) hit
  refine base.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_natCast_mul, ← Real.exp_add,Real.exp_le_exp]
  rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ 2*n by omega)]
  push_cast
  unfold s
  exact le_of_eq (by field_simp; ring)

theorem tail_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (E : Sample n m → Prop) (t : ℝ) (ht : 0 ≤ t)
    (hit : ∀ a, E a → normalizedExpectation n + t ≤ optimalScore a) :
    uniformProbability E ≤ Real.exp (-((n : ℝ) * (m : ℝ)) * t ^ 2) := by
  refine (sharp_tail hn hm E t ht hit).trans ?_
  rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply (le_div_iff₀ (by linarith)).mpr
  linarith only [show 0 ≤ (n:ℝ)*m*t^2 by positivity]

end LCSThreshold
