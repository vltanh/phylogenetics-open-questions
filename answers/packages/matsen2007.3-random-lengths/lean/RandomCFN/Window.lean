module
public import RandomCFN.Frequency
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomCFN
open Finset
open scoped Classical

theorem invariant (u v s t m L δ : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (gap : u*v ≤ s*t)
    (first : m-δ ≤ u) (second : m-δ ≤ v) (third : s ≤ L+δ) (last : t ≤ L+δ) :
    (m-L)/2 ≤ δ := by
  by_contra! small
  have a : s < u := by linarith
  have b : t < v := by linarith
  exact gap.not_gt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right a.le ht) (mul_lt_mul_of_pos_left b (hs.trans_lt a)))

theorem interval (w p q : ℝ) (a : 46/100 ≤ w) (b : w ≤ 54/100)
    (c : 22/100 ≤ p) (d : p ≤ 33/100) (e : 0 ≤ q) (f : q ≤ (15/1000)^2) :
    1/10 ≤ w*p + (1-w)*q ∧ w*p + (1-w)*q ≤ 18/100 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c),
      mul_nonneg (show 0 ≤ 1-w by linarith) e]
  · nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ p by linarith),
      mul_nonneg (show 0 ≤ w by linarith) e]

theorem certificate (m M L E : ℝ) (hm : 1/10 ≤ m) (h : m ≤ M)
    (hi : M ≤ 18/100) (l : L = 15/1000) (loss : E ≤ L^2+(m*M)^2) :
    E < (1-M)^2*((m-L)/2)^2 ∧
    E < ((1-M)^2-2*L)*((m-L)^2/8) := by
  have p : 0 < m := by linarith
  have h1 : L^2 ≤ (15/100*m)^2 := by
    apply pow_le_pow_left₀ <;> linarith
  have h2 : (m*M)^2 ≤ (m*(18/100))^2 := by
    exact pow_le_pow_left₀ (mul_nonneg p.le (by linarith)) (by nlinarith) _
  have h3 : (82/100)^2 ≤ (1-M)^2 := by
    apply pow_le_pow_left₀ <;> linarith
  have h4 : (85/100*m)^2 ≤ (m-L)^2 := by
    apply pow_le_pow_left₀ <;> linarith
  have j : ((82/100)^2-2*L)*((85/100*m)^2/8) ≤ ((1-M)^2-2*L)*((m-L)^2/8) := by
    apply mul_le_mul _ _ (by positivity) <;> linarith
  have lt : E < ((1-M)^2-2*L)*((m-L)^2/8) := by
    apply lt_of_lt_of_le _ j
    subst L
    nlinarith [sq_pos_of_pos p]
  refine ⟨lt.trans_le ?_,lt⟩
  rw [div_pow]
  have hh := mul_nonneg (show 0 ≤ (1-M)^2 + 2*L by nlinarith) (sq_nonneg (m-L))
  linarith

theorem mass (p : ℝ) (h : 8/100 ≤ p) :
    (1:ℝ)/10^10 < 4 * (8/100) * (15/1000)^4 * p^2 := by
  nlinarith

end RandomCFN
