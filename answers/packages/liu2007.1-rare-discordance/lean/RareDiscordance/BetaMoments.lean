module

public import RareDiscordance.Predictive
public import RareDiscordance.ContinuousDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


open ProbabilityTheory

lemma betaIntegral_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, betaPDFReal a b x = 1 := by
  have h : ∀ x, 0 ≤ betaPDFReal a b x := by
    intro x
    by_cases h : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos h.1 h.2 ha hb).le
    · simp [betaPDFReal, h]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h)
    (measurable_betaPDFReal a b).aestronglyMeasurable]
  change (∫⁻ x, betaPDF a b x).toReal = 1
  rw [lintegral_betaPDF_eq_one ha hb, ENNReal.toReal_one]

lemma shape_shift {a : ℕ} (ha : 0 < a) (u : ℕ) :
    Real.Gamma ((a : ℝ) + u) = Real.Gamma a * (rising a u : ℝ) := by
  induction u with
  | zero => simp [rising]
  | succ u ih =>
    have h : (a : ℝ) + u ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one h, ih, rising, rising,
      Finset.prod_range_succ]
    push_cast
    ring

lemma beta_shift {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u v : ℕ) :
    beta ((a : ℝ) + u) ((b : ℝ) + v) / beta a b = (betaMoment a b u v : ℝ) := by
  have ha' := Real.Gamma_pos_of_pos (show 0 < (a : ℝ) by positivity)
  have hb' := Real.Gamma_pos_of_pos (show 0 < (b : ℝ) by positivity)
  have hab' := Real.Gamma_pos_of_pos (show 0 < (a : ℝ) + b by positivity)
  rw [beta, beta, shape_shift ha, shape_shift hb,
    show (a : ℝ) + u + ((b : ℝ) + v) = ↑(a + b : ℕ) + ↑(u + v : ℕ) by push_cast; ring,
    shape_shift (add_pos ha hb), Nat.cast_add, betaMoment, Rat.cast_div, Rat.cast_mul]
  field_simp

/-- `lem:moments` Mixed beta moments equal rising factorial ratios. -/
theorem beta_integral {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u v : ℕ) :
    ∫ x, x ^ u * (1 - x) ^ v ∂betaMeasure a b = (betaMoment a b u v : ℝ) := by
  have h₁ : 0 < (a : ℝ) := by positivity
  have h₂ : 0 < (b : ℝ) := by positivity
  have h₃ : 0 < (a : ℝ) + u := by positivity
  have h₄ : 0 < (b : ℝ) + v := by positivity
  have hβ := beta_pos h₃ h₄
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := betaPDF a b) ((measurable_betaPDFReal _ _).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  rw [← beta_shift ha hb u v]
  conv_rhs =>
    rw [← mul_one (_ / _), ← betaIntegral_one h₃ h₄, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [betaPDF]
  by_cases hx : 0 < x ∧ x < 1
  · have hy : 0 < 1 - x := sub_pos.mpr hx.2
    rw [ENNReal.toReal_ofReal (betaPDFReal_pos hx.1 hx.2 h₁ h₂).le,
      smul_eq_mul, betaPDFReal, betaPDFReal, ite_eq_left hx, ite_eq_left hx,
      add_sub_right_comm, add_sub_right_comm (b : ℝ), Real.rpow_add hx.1,
      Real.rpow_add hy, Real.rpow_natCast, Real.rpow_natCast]
    field_simp
  · simp [betaPDFReal, hx]

/-- `lem:moments` A beta stick and the residual mixed moment give the joint moment. -/
theorem dirichlet_split {m : ℕ} (a d : Counts (m + 1)) (ha : 0 < total (Fin.tail a)) :
    dirichletMoment a d = betaMoment (a 0) (total (Fin.tail a)) (d 0)
      (total (Fin.tail d)) * dirichletMoment (Fin.tail a) (Fin.tail d) := by
  have hp := rising_pos ha (total (Fin.tail d))
  have h (x : Counts (m + 1)) : total x = x 0 + total (Fin.tail x) := Fin.sum_univ_succ _
  rw [dirichletMoment, dirichletMoment, h a, h d, Fin.prod_univ_succ, betaMoment]
  rw [div_mul_div_comm]
  field_simp
  rfl

end RareDiscordance
