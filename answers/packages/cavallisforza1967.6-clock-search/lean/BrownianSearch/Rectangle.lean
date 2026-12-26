module
public import BrownianSearch.Threshold
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BrownianSearch
open Finset
open scoped Classical

theorem productBound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (sum : x+y+z = 6) :
    x*y*z ≤ 8 ∧ (x*y*z = 8 → x = 2 ∧ y = 2 ∧ z = 2) := by
  have diff : 4*(8 - x*y*z) = (z-2)^2*(8-z) + z*(x-y)^2 := by
    rw [show z = 6-x-y by linarith]
    ring
  have rest : 0 < 8-z := by linarith
  have l : 0 ≤ (z-2)^2*(8-z) := by positivity
  have r : 0 ≤ z*(x-y)^2 := by positivity
  refine ⟨by linarith, fun h => ?_⟩
  have a := (mul_eq_zero.mp (show (z-2)^2*(8-z) = 0 by linarith)).resolve_right rest.ne'
  have b := (mul_eq_zero.mp (show z*(x-y)^2 = 0 by linarith)).resolve_left hz.ne'
  have az := sq_eq_zero_iff.mp a
  have bx := sq_eq_zero_iff.mp b
  exact ⟨by linarith, by linarith, by linarith⟩

theorem splitBound (L R B d q : ℝ) (l : 0 < L) (r : 0 < R) (b : 0 < B)
    (pd : 0 < d) (pq : 0 < q) (fit : d/L + d/R + q/B = 6) :
    d^2*q ≤ 8*(L*R*B) ∧
      (d^2*q = 8*(L*R*B) → L = d/2 ∧ R = d/2 ∧ B = q/2) := by
  have bound := productBound _ _ _ (div_pos pd l) (div_pos pd r) (div_pos pq b) fit
  have eq : d/L*(d/R)*(q/B) = d^2*q / (L*R*B) := by ring
  rw [eq] at bound
  have den : 0 < L*R*B := by positivity
  refine ⟨(div_le_iff₀ den).mp bound.1, fun e => ?_⟩
  have h := bound.2 ((div_eq_iff den.ne').mpr e)
  exact ⟨by linarith [(div_eq_iff l.ne').mp h.1], by linarith [(div_eq_iff r.ne').mp h.2.1],
    by linarith [(div_eq_iff b.ne').mp h.2.2]⟩

theorem horizontal (L R B u v : ℝ) (l : 0 < L) (r : 0 < R) (b : 0 < B)
    (fit : 1/L + 1/R + (4+(u-v)^2)/B = 6) :
    1/2 ≤ L*R*B ∧ (L*R*B = 1/2 ↔ L = 1/2 ∧ R = 1/2 ∧ B = 2 ∧ u = v) := by
  have a := splitBound L R B 1 (4+(u-v)^2) l r b (by norm_num) (by positivity) fit
  refine ⟨by nlinarith [a.1], ?_⟩
  constructor
  · intro e
    have eq : u = v := sub_eq_zero.mp (sq_eq_zero_iff.mp (show (u-v)^2 = 0 by nlinarith [a.1]))
    obtain ⟨p,q,w⟩ := a.2 (by rw [eq]; nlinarith)
    exact ⟨p, q, by rw [eq] at w; linarith, eq⟩
  · rintro ⟨rfl,rfl,rfl,_⟩
    norm_num

theorem vertical (L R B u v : ℝ) (l : 0 < L) (r : 0 < R) (b : 0 < B)
    (fit : 4/L + 4/R + (1+4*(u-v)^2)/B = 6) : 2 ≤ L*R*B := by
  have a := splitBound L R B 4 (1+4*(u-v)^2) l r b (by norm_num) (by positivity) fit
  nlinarith [a.1]

theorem diagonal (L R B u v : ℝ) (l : 0 < L) (r : 0 < R) (b : 0 < B)
    (pu : 0 ≤ u*(1-u)) (pv : 0 ≤ v*(1-v))
    (length : L*(u*(1-u)) + R*(v*(1-v)) ≤ B)
    (fit : 5/L + 5/R + ((u+v-1)^2+4*(u-v)^2)/B = 6) : 1/2 < L*R*B := by
  have h : 5/L + 5/R ≤ 6 := by
    rw [← fit]
    exact le_add_of_nonneg_right (by positivity)
  have hl := (div_le_iff₀ l).mp (show 5/L ≤ 6 by linarith [show 0 < 5/R by positivity])
  have hr := (div_le_iff₀ r).mp (show 5/R ≤ 6 by linarith [show 0 < 5/L by positivity])
  rcases le_or_gt (1/5) B with hi | lo
  · have pair : 25/9 ≤ L*R := by
      have step : 5*R + 5*L ≤ 6*L*R := by
        field_simp at h
        linarith
      have sum : 10/3 ≤ L+R := by
        by_contra! e
        have ps := mul_pos (show 0 < L+R by positivity) (show 0 < 10/3-(L+R) by linarith)
        nlinarith [sq_nonneg (L-R)]
      linarith
    nlinarith [mul_le_mul pair hi (by norm_num) (by positivity)]
  · have bound : 1/2 < (u+v-1)^2+4*(u-v)^2 := by
      nlinarith [sq_nonneg (u-v), mul_nonneg (show 0 ≤ 6*L-5 by linarith) pu,
        mul_nonneg (show 0 ≤ 6*R-5 by linarith) pv]
    have a := splitBound L R B 5 ((u+v-1)^2+4*(u-v)^2) l r b
      (by norm_num) (by linarith) fit
    linarith [a.1]

end BrownianSearch
