import RateCurvature.Defs

namespace RateCurvature

noncomputable section

theorem positive_mul_negative_iff {c y : ℝ} (hc : 0 < c) : c * y < 0 ↔ y < 0 := by
  constructor
  · intro h
    by_contra hn
    have hy : 0 ≤ y := le_of_not_gt hn
    have := mul_nonneg hc.le hy
    linarith
  · exact mul_neg_of_pos_of_neg hc

theorem hasDerivAt_gammaDistance {β x : ℝ} {L M₁ : ℝ → ℝ}
    (hβ : β ≠ 0) (hL : 0 < L x) (h : HasDerivAt L (-M₁ x) x) :
    HasDerivAt (gammaDistance β L) (gammaSlope β L M₁ x) x := by
  have he := ((h.log (ne_of_gt hL)).neg.div_const β).exp
  convert (he.sub_const 1).const_mul β using 1 <;>
    first | rfl | simp only [gammaDistance, gammaSlope, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, id_eq]
  all_goals
    field_simp [hβ, ne_of_gt hL] <;> ring

theorem hasDerivAt_gammaSlope {β x : ℝ} {L M₁ M₂ : ℝ → ℝ}
    (hβ : β ≠ 0) (hL : 0 < L x)
    (h₀ : HasDerivAt L (-M₁ x) x) (h₁ : HasDerivAt M₁ (-M₂ x) x) :
    HasDerivAt (gammaSlope β L M₁) (gammaCurvature β L M₁ M₂ x) x := by
  have he := ((h₀.log (ne_of_gt hL)).neg.div_const β).exp
  convert (he.mul h₁).div h₀ (ne_of_gt hL) using 1 <;>
    first | rfl | simp only [gammaSlope, gammaCurvature, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, id_eq]
  all_goals
    field_simp [hβ, ne_of_gt hL] <;> ring

theorem gamma_second_derivative {β : ℝ} {L M₁ M₂ : ℝ → ℝ}
    (hβ : β ≠ 0) (hL : ∀ x, 0 < L x)
    (h₀ : ∀ x, HasDerivAt L (-M₁ x) x)
    (h₁ : ∀ x, HasDerivAt M₁ (-M₂ x) x) (x : ℝ) :
    deriv (deriv (gammaDistance β L)) x = gammaCurvature β L M₁ M₂ x := by
  have hd : deriv (gammaDistance β L) = gammaSlope β L M₁ := by
    funext y
    exact (hasDerivAt_gammaDistance hβ (hL y) (h₀ y)).deriv
  rw [hd]
  exact (hasDerivAt_gammaSlope hβ (hL x) (h₀ x) (h₁ x)).deriv

theorem twoLaplace_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a b t : ℝ) :
    0 < twoLaplace p a b t := by
  unfold twoLaplace slowMass fastMass
  positivity

theorem twoLaplace_derivative (p a b t : ℝ) :
    HasDerivAt (twoLaplace p a b) (-twoMoment₁ p a b t) t := by
  have ha := (((hasDerivAt_id t).const_mul (-a)).exp).const_mul p
  have hb := (((hasDerivAt_id t).const_mul (-b)).exp).const_mul (1 - p)
  convert ha.add hb using 1 <;>
    first | rfl | simp only [twoLaplace, twoMoment₁, slowMass, fastMass, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, id_eq]
  all_goals ring

theorem twoMoment₁_derivative (p a b t : ℝ) :
    HasDerivAt (twoMoment₁ p a b) (-twoMoment₂ p a b t) t := by
  have ha := ((((hasDerivAt_id t).const_mul (-a)).exp).const_mul p).const_mul a
  have hb := ((((hasDerivAt_id t).const_mul (-b)).exp).const_mul (1 - p)).const_mul b
  convert ha.add hb using 1 <;>
    first | rfl | simp only [twoMoment₁, twoMoment₂, slowMass, fastMass, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, id_eq]
  all_goals ring

theorem two_rate_numerator (a b β U V : ℝ) (hU : U ≠ 0) :
    (β + 1) * (a * U + b * V) ^ 2 - β * (U + V) * (a ^ 2 * U + b ^ 2 * V) =
      U ^ 2 * curvaturePolynomial a b β (V / U) := by
  unfold curvaturePolynomial
  field_simp [hU]
  ring

theorem two_rate_curvature {p β : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hβ : 0 < β) (a b t : ℝ) :
    deriv (deriv (gammaDistance β (twoLaplace p a b))) t =
      Real.exp (-(Real.log (twoLaplace p a b t)) / β) /
          (β * (twoLaplace p a b t) ^ 2) *
        (slowMass p a t ^ 2 * curvaturePolynomial a b β
          (fastMass p b t / slowMass p a t)) := by
  rw [gamma_second_derivative (ne_of_gt hβ) (twoLaplace_pos hp hp' a b)
    (twoLaplace_derivative p a b) (twoMoment₁_derivative p a b)]
  have hU : slowMass p a t ≠ 0 := by unfold slowMass; positivity
  simpa only [gammaCurvature, twoLaplace, twoMoment₁, twoMoment₂] using
    congrArg (fun y : ℝ =>
      Real.exp (-(Real.log (twoLaplace p a b t)) / β) /
        (β * (twoLaplace p a b t) ^ 2) * y)
      (two_rate_numerator a b β (slowMass p a t) (fastMass p b t) hU)

theorem two_rate_curvature_negative_iff {p β : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hβ : 0 < β) (a b t : ℝ) :
    deriv (deriv (gammaDistance β (twoLaplace p a b))) t < 0 ↔
      curvaturePolynomial a b β (fastMass p b t / slowMass p a t) < 0 := by
  rw [two_rate_curvature hp hp' hβ a b t]
  have hU : 0 < slowMass p a t := by unfold slowMass; positivity
  have hL := twoLaplace_pos hp hp' a b t
  have hP : 0 < Real.exp (-(Real.log (twoLaplace p a b t)) / β) /
      (β * (twoLaplace p a b t) ^ 2) := by positivity
  simpa only [mul_assoc] using
    (positive_mul_negative_iff (mul_pos hP (sq_pos_of_pos hU)))

theorem mass_ratio_eq_odds {p : ℝ} (hp : p ≠ 0) (a b t : ℝ) :
    fastMass p b t / slowMass p a t = odds ((1 - p) / p) (b - a) t := by
  unfold fastMass slowMass odds
  have he := Real.exp_ne_zero (-a * t)
  rw [show -(b - a) * t = -b * t - (-a * t) by ring, Real.exp_sub]
  field_simp [hp, he]

theorem odds_pos {z₀ : ℝ} (hz : 0 < z₀) (δ t : ℝ) : 0 < odds z₀ δ t := by
  unfold odds
  positivity

theorem odds_strictAnti {z₀ δ : ℝ} (hz : 0 < z₀) (hδ : 0 < δ) :
    StrictAnti (odds z₀ δ) := by
  intro x y hxy
  apply mul_lt_mul_of_pos_left _ hz
  apply Real.exp_lt_exp.mpr
  nlinarith

theorem odds_at_crossing {z₀ δ z : ℝ} (h₀ : 0 < z₀) (hδ : δ ≠ 0) (hz : 0 < z) :
    odds z₀ δ (crossingTime z₀ δ z) = z := by
  unfold odds crossingTime
  have hr : 0 < z₀ / z := div_pos h₀ hz
  rw [show -δ * (Real.log (z₀ / z) / δ) = -Real.log (z₀ / z) by field_simp [hδ]]
  rw [Real.exp_neg, Real.exp_log hr]
  field_simp [ne_of_gt h₀, ne_of_gt hz]

theorem crossing_positive {z₀ δ z : ℝ} (hδ : 0 < δ) (hz : 0 < z) (hzz : z < z₀) :
    0 < crossingTime z₀ δ z := by
  unfold crossingTime
  apply div_pos _ hδ
  apply Real.log_pos
  exact (lt_div_iff₀ hz).mpr (by linarith)

theorem odds_crossing_iff {z₀ δ z : ℝ} (h₀ : 0 < z₀) (hδ : 0 < δ)
    (hz : 0 < z) (t : ℝ) :
    odds z₀ δ t = z ↔ t = crossingTime z₀ δ z := by
  have hc := odds_at_crossing h₀ (ne_of_gt hδ) hz
  constructor
  · intro h
    exact (odds_strictAnti h₀ hδ).injective (h.trans hc.symm)
  · intro h
    rw [h]
    exact hc

end
end RateCurvature
