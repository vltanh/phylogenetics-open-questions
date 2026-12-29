module
public import SideSTAR.Joins
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SideSTAR
open Finset
open scoped Classical

theorem alternatives (p : ℝ) (hp : 0 < p) (w : ℕ → ℝ) (zero : w 0 = 0)
    (one : 0 < w 1) : (∃ c : ℝ, 0 < c ∧ w = fun k => c * fixWeight p k) ∨
    (∃ m : ℕ, 2 ≤ m ∧ ∃ e : ℝ, 0 < e ∧
      (12*e < expect p w m - expect p w 1 ∨
       (3*e < 2 * expect p w 1 ∧ 12*e < expect p w 1 - expect p w m))) := by
  have x : 0 < expect p w 1 := by
    simpa [expect, sum_range_succ, bin, zero] using mul_pos hp one
  by_cases h : ∀ m, m ≠ 0 → expect p w m = expect p w 1
  · exact Or.inl ⟨_, x, uniqueWeights p _ hp w zero h⟩
  push Not at h
  obtain ⟨m, nz, ne⟩ := h
  have n1 : m ≠ 1 := by rintro rfl; exact ne rfl
  exact Or.inr ⟨m, by omega, interval _ _ x ne⟩

theorem standardGap (p : ℝ) (hp : 0 < p) (hi : p < 1) :
    expect p usual 1 = p ∧
    ab (expect p usual 1) (expect p usual 2) - ac (expect p usual 1) = gap p ∧
    0 < gap p ∧ gap p < 1 := by
  rw [survival, survival]
  unfold ab ac gap
  exact ⟨by ring, by ring, by have := sub_pos.mpr hi; positivity,
    by nlinarith [sq_nonneg p]⟩

theorem longEdge (δ : ℝ) (pos : 0 < δ) (small : δ < 1) :
    0 < long δ ∧ Real.exp (-(long δ)) + δ/10000 +
    Real.exp (-3*long δ/2) + Real.exp (-(long δ)/2) ≤ 4*(δ/10000) := by
  have hl : 0 < long δ := mul_pos (by norm_num) (Real.log_pos
    (by rw [lt_div_iff₀ pos]; linarith))
  have eq : Real.exp (-(long δ)/2) = δ/10000 := by
    rw [long, show -(2*Real.log (10000/δ))/2 = -Real.log (10000/δ) by ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  refine ⟨hl, ?_⟩
  linarith [Real.exp_le_exp.mpr (show -(long δ) ≤ -(long δ)/2 by linarith),
    Real.exp_le_exp.mpr (show -3*long δ/2 ≤ -(long δ)/2 by linarith)]

theorem five (p a o u v : ℝ) (hp : 0 < p) (hi : p < 1)
    (ha : |a+ab (expect p usual 1) (expect p usual 2)| ≤ 12*(gap p/10000))
    (ho : |o| ≤ 12*(gap p/10000)) (hu : |u+ac (expect p usual 1)| ≤ 12*(gap p/10000))
    (hv : |v| ≤ 12*(gap p/10000)) :
    0 < o-a+u-v ∧ a < o ∧ a < u := by
  obtain ⟨eq, h, pos, _⟩ := standardGap p hp hi
  unfold ab ac at h
  exact high _ _ _ _ _ _ _ (eq.symm ▸ hp : 0 < expect p usual 1) (by linarith) ha ho hu hv

theorem quartet (p D E r s t u : ℝ) (hp : 0 < p) (hi : p < 1) (de : E < D)
    (rt : t ≤ r) (su : u ≤ s) : four p E t u < four p D r s := by
  have h := sub_pos.mpr hi
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left de (by positivity : 0 < p^2))
    (mul_le_mul_of_nonneg_left (add_le_add rt su) (by positivity : 0 ≤ p*(1-p)))

theorem caterpillar (s t : ℝ) (hs : 0 < s) :
    let T := fun r : ℝ => 1 - 2 * Real.exp (-r) / 3
    let U := fun r : ℝ => Real.exp (-r) / 3
    T s + T (s+t) + U t + U t - (U s + U (s+t) + T t + U t) =
      (1 - Real.exp (-s)) * (1 + Real.exp (-t)) ∧
    U s + U (s+t) + T t + U t < T s + T (s+t) + U t + U t := by
  dsimp only
  rw [neg_add, Real.exp_add]
  constructor
  · ring
  have a : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  linarith [mul_pos a (show 0 < 1 + Real.exp (-t) by positivity)]

theorem split (p A B C D r s t u v w x y : ℝ) (hp : 0 < p) (hi : p < 1)
    (de : C+D < A+B) (h : v+w+x+y ≤ r+s+t+u) :
    four p C v w + four p D x y < four p A r s + four p B t u := by
  have ht := sub_pos.mpr hi
  unfold four
  linarith [mul_lt_mul_of_pos_left de (by positivity : 0 < p^2),
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ p*(1-p))]

end SideSTAR
