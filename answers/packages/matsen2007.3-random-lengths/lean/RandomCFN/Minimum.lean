module
public import RandomCFN.Envelope
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomCFN
open Finset
open scoped Classical

theorem sideMin (y z w : ℝ) (hy : z ≤ y) (hz : 0 < z) (hw : 0 ≤ w) :
    (y-z)^2 ≤ env y w + env z w ∧
    (env y w + env z w ≤ (y-z)^2 → w = (y+z)/2) := by
  unfold env
  rcases le_total z (2*w) with a|a
  · rw [max_eq_left (sub_nonneg.mpr a)]
    rcases le_total y (2*w) with b|b
    · rw [max_eq_left (sub_nonneg.mpr b)]
      constructor
      · nlinarith [sq_nonneg (2*w-y-z)]
      · intro h
        nlinarith [sq_nonneg (2*w-y-z)]
    · rw [max_eq_right (sub_nonpos.mpr b)]
      have h := mul_nonneg (show 0 ≤ y-2*w by linarith) hz.le
      constructor <;> intros <;> nlinarith
  · rw [max_eq_right (sub_nonpos.mpr (a.trans hy)),max_eq_right (sub_nonpos.mpr a)]
    constructor <;> intros <;> nlinarith [mul_le_mul_of_nonneg_right hy hz.le]

theorem within (x D r v : ℝ) (pos : 0 < r) (up : r < 1) (hv : 0 ≤ v)
    (d : 0 ≤ D) (cap : D ≤ r^2) (h : x = r*(1+r^2-D)) (ne : v ≠ r) :
    2*(r-x)^2 + (r^2-D)^2 < env x v + (v^2-D)^2 := by
  have eq : 2*(v-x)^2 + (v^2-D)^2 - (2*(r-x)^2 + (r^2-D)^2) =
      (v-r)^2*(2-2*D+v^2+2*r*v+3*r^2) := by rw [h]; ring
  have lt : r^2-D < 1 := by nlinarith
  have g : (1+r^2-D)^2 < 2-2*D+v^2+2*r*v+3*r^2 := by
    nlinarith [mul_self_lt_mul_self (sub_nonneg.mpr cap) lt,mul_nonneg pos.le hv]
  have gap := mul_lt_mul_of_pos_left g (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  unfold env
  rcases le_total x (2*v) with a|a
  · rw [max_eq_left (sub_nonneg.mpr a)]
    linarith [mul_nonneg (sq_nonneg (v-r)) (sq_nonneg (1+r^2-D))]
  · rw [max_eq_right (sub_nonpos.mpr a)]
    have l : x-2*v ≤ (r-v)*(1+r^2-D) := by
      rw [h]
      nlinarith [mul_le_mul_of_nonneg_left lt.le hv]
    have e := pow_le_pow_left₀ (sub_nonneg.mpr a) l 2
    rw [mul_pow,sub_sq_comm r v] at e
    linarith

theorem minimum (x y z D r v w : ℝ) (s : Phase x y z D r)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (low : relax x y z D v w ≤ minLoss x y z D r) :
    v = r ∧ w = (y+z)/2 ∧ relax x y z D v w = minLoss x y z D r := by
  have h := sideMin y z w s.order s.yz hw
  have hi : x < 2*r := by
    rw [s.cubic]
    nlinarith [mul_lt_mul_of_pos_left
      (show 1+r^2-D < 2 by nlinarith [s.range.1,s.range.2,s.moment.1]) s.range.1]
  unfold relax minLoss symLoss at low ⊢
  by_cases eq : v = r
  · subst v
    have e : env x r = 2*(r-x)^2 := by
      unfold env
      rw [max_eq_left (by linarith : 0 ≤ 2*r-x)]
      ring
    refine ⟨rfl,h.2 (by linarith),?_⟩
    linarith [h.1]
  · have a := within x D r v s.range.1 s.range.2 hv s.moment.1 s.moment.2 s.cubic eq
    exfalso
    linarith [h.1]

end RandomCFN
