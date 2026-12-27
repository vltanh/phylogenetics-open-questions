module
public import StarMixture.Calc
@[expose] public noncomputable section
namespace StarMixture
open Finset

theorem scalar (p q : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (h : 0 < p → 0 < q) :
    3*(p-q)^2 ≤ 2*(p+2*q)*(p*Real.log (p/q) - p + q) := by
  rcases a.eq_or_lt with e|e
  · rw [← e]
    nlinarith [sq_nonneg q]
  have g := h e
  have u : 0 < p+2*q := by positivity
  have eq : 2*(p+2*q)*(p*Real.log (p/q) - p + q) - 3*(p-q)^2 =
      q*(p+2*q)*phi (p/q) := by
    unfold phi
    rw [show p/q + 2 = (p+2*q)/q by field_simp]
    field_simp
    ring
  exact sub_nonneg.mp (eq.symm ▸ mul_nonneg (mul_nonneg b u.le) (phi_nonneg _ (div_pos e g)))

theorem dual (p q t : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (h : 0 < p → 0 < q) :
    (6*t) * |p-q| ≤ 6 * (p*Real.log (p/q) - p + q) + t^2*(p+2*q) := by
  rcases (show 0 ≤ p + 2*q by linarith).eq_or_lt with e|e
  · have u : p = 0 := by linarith
    have v : q = 0 := by linarith
    simp [u,v]
  have g := scalar p q a b h
  have z := sq_nonneg (3*|p-q| - t*(p+2*q))
  rw [sub_sq,mul_pow,sq_abs] at z
  apply le_of_mul_le_mul_left _ e
  linarith only [g,z]

theorem pinsker {A : Type} [Fintype A] (p q : A → ℝ) (a : probability p)
    (b : probability q) (h : supported p q) : full p q ^ 2 ≤ 2 * relative p q := by
  have z := sum_le_sum (s := univ) fun i _ => dual (p i) (q i) (full p q) (a.1 i) (b.1 i) (h i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,
    sum_sub_distrib,a.2,b.2,sum_add_distrib,← mul_sum,a.2,b.2] at z
  unfold relative full at *
  linarith

theorem transfer {A : Type} [Fintype A] (p q : A → ℝ) (a : probability p)
    (b : probability q) (h : supported p q) (ε : ℝ) (e : 0 ≤ ε)
    (v : relative p q ≤ ε^2/2) : full p q ≤ ε := by
  nlinarith [pinsker p q a b h]

end StarMixture
