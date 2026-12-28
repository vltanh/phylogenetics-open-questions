module

public import InheritanceMoments.LawDefs
public import InheritanceMoments.Moments

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem beta_density (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (x : ℝ) :
    (betaPDF α β x).toReal = betaPDFReal α β x := by
  apply ENNReal.toReal_ofReal
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · simp [betaPDFReal, h]

theorem beta_integral (α β : ℝ) (ha : 0 < α) (hb : 0 < β)
    (f : ℝ → ℝ) : (∫ x, f x ∂betaMeasure α β) = ∫ x, betaPDFReal α β x * f x := by
  have hm : Measurable (betaPDF α β) := (measurable_betaPDFReal α β).ennreal_ofReal
  have hf : ∀ᵐ x ∂volume, betaPDF α β x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hm hf]
  simp only [beta_density α β ha hb, smul_eq_mul]

theorem beta_shift (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (a b : ℕ) (x : ℝ) :
    betaPDFReal α β x * ((clampP x : ℝ) ^ a * (1 - (clampP x : ℝ)) ^ b) =
      betaRatio α β a b * betaPDFReal (α+a) (β+b) x := by
  by_cases h : 0 < x ∧ x < 1
  · have hc : (clampP x : ℝ) = x := by
      unfold clampP
      rw [Set.projIcc_of_mem zero_le_one ⟨h.1.le, h.2.le⟩]
    have hn := (beta_pos (show 0 < α + a by positivity) (show 0 < β + b by positivity)).ne'
    have ha' : x ^ (α + a - 1) = x ^ (α - 1) * x ^ a := by
      rw [show α + a - 1 = α - 1 + a by ring, Real.rpow_add h.1, Real.rpow_natCast]
    have hb' : (1-x) ^ (β + b - 1) = (1-x) ^ (β - 1) * (1-x) ^ b := by
      rw [show β + b - 1 = β - 1 + b by ring, Real.rpow_add (sub_pos.mpr h.2), Real.rpow_natCast]
    rw [hc, betaPDFReal, ite_eq_left h, betaPDFReal, ite_eq_left h, ha', hb', betaRatio]
    have hd := (beta_pos ha hb).ne'
    field_simp
  · simp [betaPDFReal, h]

theorem beta_mixed (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (a b : ℕ) :
    mixedMoment (betaLaw α β ha hb) a b = betaRatio α β a b := by
  have hα : 0 < α+a := by positivity
  have hβ : 0 < β+b := by positivity
  have norm : (∫ x, betaPDFReal (α+a) (β+b) x) = 1 := by
    have := isProbabilityMeasureBeta hα hβ
    simpa using (beta_integral _ _ hα hβ (fun _ => 1)).symm
  have hc : Continuous clampP := continuous_projIcc
  change (∫ p, (p : ℝ)^a * (1-(p : ℝ))^b ∂(betaMeasure α β).map clampP) = _
  rw [integral_map hc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      beta_integral _ _ ha hb]
  simp_rw [beta_shift α β ha hb a b]
  rw [integral_const_mul, norm, mul_one]

theorem beta_left (α β : ℝ) (ha : 0 < α) (hb : 0 < β) :
    beta (α+1) β = beta α β * (α / (α+β)) := by
  unfold beta
  rw [show α+1+β = α+β+1 by ring, Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (add_pos ha hb).ne', div_mul_eq_div_div]
  ring

theorem beta_right (α β : ℝ) (ha : 0 < α) (hb : 0 < β) :
    beta α (β+1) = beta α β * (β / (α+β)) := by
  unfold beta
  rw [← add_assoc, Real.Gamma_add_one hb.ne', Real.Gamma_add_one (add_pos ha hb).ne', div_mul_eq_div_div]
  ring

theorem beta_recurrence (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (a b : ℕ) :
    betaRatio α β 0 0 = 1 ∧
    betaRatio α β (a+1) b = betaRatio α β a b * ((α+a) / (α+β+a+b)) ∧
    betaRatio α β a (b+1) = betaRatio α β a b * ((β+b) / (α+β+a+b)) := by
  have hα : 0 < α+a := by positivity
  have hβ : 0 < β+b := by positivity
  have ht : α+β+a+b = α+a+(β+b) := by ring
  unfold betaRatio
  rw [Nat.cast_zero, add_zero, add_zero, div_self (beta_pos ha hb).ne', ht,
    Nat.cast_succ, Nat.cast_succ, ← add_assoc α, ← add_assoc β,
    beta_left _ _ hα hβ, beta_right _ _ hα hβ]
  exact ⟨rfl, by ring, by ring⟩

end

end InheritanceMoments
