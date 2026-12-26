import PopulationPhase.Algebra

noncomputable section

namespace PopulationPhase

lemma lowTilt_facts {θ : ℝ} (hθ : 0 < θ) (h2 : θ < 2) :
    Tilt (lowTilt θ) ∧ lowTilt θ < θ ∧ θ / 2 < lowTilt θ := by
  have hd : 0 < θ + 2 := by linarith
  unfold lowTilt Tilt
  constructor
  · constructor
    · positivity
    · apply (div_lt_iff₀ hd).mpr
      nlinarith
  · constructor
    · apply (div_lt_iff₀ hd).mpr
      nlinarith [sq_pos_of_pos hθ]
    · apply (lt_div_iff₀ hd).mpr
      nlinarith [mul_pos hθ (show 0 < 2 - θ by linarith)]

lemma low_constants_pos {θ : ℝ} (hθ : 0 < θ) (h2 : θ < 2) :
    0 < lowA θ ∧ 0 < lowB θ ∧ 0 < lowGap θ := by
  have hf := lowTilt_facts hθ h2
  have hp : 0 < 1 + lowTilt θ := by linarith [hf.1.1]
  have hd : 0 < θ - lowTilt θ := by linarith [hf.2.1]
  exact ⟨div_pos hθ (mul_pos hp hd), rootCoefficient_pos hf.1, sub_pos.mpr hf.2.2⟩

lemma low_horizon_bounds {θ x : ℝ} (hθ : 0 < θ) (h2 : θ < 2)
    (hx : lowHorizon θ ≤ x) :
    1 ≤ x ∧ Real.log (6 * lowA θ) ≤ lowGap θ * x ∧
      Real.log (6 * lowB θ) ≤ (θ / 2) * x := by
  have hp := low_constants_pos hθ h2
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have ha : Real.log (6 * lowA θ) / lowGap θ ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hb : Real.log (6 * lowB θ) / (θ / 2) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  exact ⟨hx1, by nlinarith [(div_le_iff₀ hp.2.2).mp ha],
    by nlinarith [(div_le_iff₀ (show 0 < θ / 2 by linarith)).mp hb]⟩

/-- Below the population threshold, one explicit tilt beats plurality by a uniform factor. -/
theorem low_rate_certificate {θ x : ℝ} (hθ : 0 < θ) (h2 : θ < 2)
    (hx : lowHorizon θ ≤ x) :
    mgf θ x (lowTilt θ) ≤ Real.exp (-θ * x / 2) / 3 ∧
      Real.exp (-θ * x / 2) / 3 < plurality (survival θ x) := by
  have hf := lowTilt_facts hθ h2
  have hp := low_constants_pos hθ h2
  have hb := low_horizon_bounds hθ h2 hx
  have hx0 : 0 ≤ x := by linarith [hb.1]
  have ha := exp_decay_bound hp.1 hb.2.1
  have hc := exp_decay_bound hp.2.1 hb.2.2
  have hy : 0 < Real.exp (-θ * x / 2) := Real.exp_pos _
  have hv : Real.exp (-lowTilt θ * x) =
      Real.exp (-θ * x / 2) * Real.exp (-lowGap θ * x) := by
    rw [← Real.exp_add]
    congr 1
    unfold lowGap
    ring
  have hq : survival θ x =
      Real.exp (-θ * x / 2) * Real.exp (-(θ / 2) * x) := by
    rw [← Real.exp_add]
    unfold survival
    congr 1
    ring
  have hm : mgf θ x (lowTilt θ) ≤ Real.exp (-θ * x / 2) / 3 := by
    rw [mgf_split (ne_of_lt hf.2.1)]
    change lowA θ * (Real.exp (-lowTilt θ * x) - survival θ x) +
      survival θ x * lowB θ ≤ _
    calc
      _ ≤ lowA θ * Real.exp (-lowTilt θ * x) + survival θ x * lowB θ := by
        nlinarith [mul_nonneg hp.1.le (survival_pos θ x).le]
      _ = Real.exp (-θ * x / 2) *
          (lowA θ * Real.exp (-lowGap θ * x) +
            lowB θ * Real.exp (-(θ / 2) * x)) := by rw [hv, hq]; ring
      _ ≤ Real.exp (-θ * x / 2) / 3 := by
        have hsum : lowA θ * Real.exp (-lowGap θ * x) +
            lowB θ * Real.exp (-(θ / 2) * x) ≤ 1 / 3 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hsum hy.le]
  have hr := (plurality_bounds (survival_pos θ x).le
    (survival_le_one hθ.le hx0) hy.le (half_survival_sq θ x)).1
  exact ⟨hm, by linarith⟩

theorem low_rate_phase {θ x : ℝ} (hθ : 0 < θ) (h2 : θ < 2)
    (hx : lowHorizon θ ≤ x) :
    pluralityExponent θ x < steacExponent θ x := by
  have hf := lowTilt_facts hθ h2
  have hb := low_horizon_bounds hθ h2 hx
  have hc := low_rate_certificate hθ h2 hx
  apply coefficient_order_exponent hθ.le (by linarith [hb.1])
  exact lt_of_le_of_lt (coefficient_le hθ.le (by linarith [hb.1]) hf.1)
    (lt_of_le_of_lt hc.1 hc.2)

lemma high_horizon_bounds {θ x : ℝ} (hθ : 2 < θ) (hx : highHorizon θ ≤ x) :
    1 ≤ x ∧ 16 * Real.exp (-θ * x / 2) ≤ Real.exp (-x) := by
  have hd : 0 < θ / 2 - 1 := by linarith
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hh : Real.log 16 / (θ / 2 - 1) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hlog : Real.log 16 ≤ (θ / 2 - 1) * x := by
    nlinarith [(div_le_iff₀ hd).mp hh]
  have he : Real.exp (-(θ / 2 - 1) * x) ≤ 1 / 16 := by
    have h : Real.exp (-(θ / 2 - 1) * x) ≤ Real.exp (-Real.log (16 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hv : Real.exp (-Real.log (16 : ℝ)) = 1 / 16 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rwa [hv] at h
  have hf : Real.exp (-θ * x / 2) =
      Real.exp (-x) * Real.exp (-(θ / 2 - 1) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  exact ⟨hx1, by
    rw [hf]
    nlinarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (-x)).le]⟩

/-- Above the threshold every tilt has a larger coefficient than plurality. -/
theorem high_rate_certificate {θ x z : ℝ} (hθ : 2 < θ)
    (hx : highHorizon θ ≤ x) (hz : Tilt z) :
    plurality (survival θ x) ≤ Real.exp (-x) / 8 ∧
      15 * Real.exp (-x) / 32 ≤ mgf θ x z := by
  have hb := high_horizon_bounds hθ hx
  have hx0 : 0 ≤ x := by linarith [hb.1]
  have hθ0 : 0 ≤ θ := by linarith
  have hy : 0 ≤ Real.exp (-θ * x / 2) := (Real.exp_pos _).le
  have hq0 := (survival_pos θ x).le
  have hq1 := survival_le_one hθ0 hx0
  have hyq := half_survival_sq θ x
  have hqy : survival θ x ≤ Real.exp (-θ * x / 2) := by
    have hy1 : Real.exp (-θ * x / 2) ≤ 1 := by
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
  have hqu : survival θ x ≤ Real.exp (-x) / 16 := by nlinarith [hb.2]
  have hp : 0 < 1 + z := by linarith [hz.1]
  have hd : 0 < θ - z := by linarith [hz.2]
  have hD : 0 < (1 + z) * (θ - z) := mul_pos hp hd
  have hA : 1 / 2 ≤ θ / ((1 + z) * (θ - z)) := by
    apply (le_div_iff₀ hD).mpr
    nlinarith [mul_nonneg (show 0 ≤ θ by linarith)
      (show 0 ≤ 1 - z by linarith [hz.2]),
      mul_nonneg (show 0 ≤ z by linarith [hz.1]) hp.le]
  have hv : Real.exp (-x) ≤ Real.exp (-z * x) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hz.2]
  have hdiff : 0 ≤ Real.exp (-z * x) - survival θ x := by
    linarith [Real.exp_pos (-x)]
  have hroot : 0 ≤ survival θ x * rootCoefficient z :=
    mul_nonneg hq0 (rootCoefficient_pos hz).le
  constructor
  · have hr := (plurality_bounds hq0 hq1 hy hyq).2
    nlinarith [hb.2]
  · rw [mgf_split (by linarith [hz.2])]
    have hm := mul_le_mul_of_nonneg_right hA hdiff
    nlinarith

theorem high_rate_phase {θ x : ℝ} (hθ : 2 < θ)
    (hx : highHorizon θ ≤ x) :
    steacExponent θ x < pluralityExponent θ x := by
  have hb := high_horizon_bounds hθ hx
  have hr := (high_rate_certificate hθ hx (show Tilt (1 / 2) by norm_num [Tilt])).1
  have hl := le_coefficient (fun z hz => (high_rate_certificate hθ hx hz).2)
  apply exponent_order_coefficient (by linarith) (by linarith [hb.1])
  linarith [Real.exp_pos (-x)]

end PopulationPhase
