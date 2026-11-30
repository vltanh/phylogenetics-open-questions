import PopulationPhase.Phase

noncomputable section

namespace PopulationPhase

lemma exp_small_bound : Real.exp (1 / 64 : ℝ) < 17 / 16 := by
  by_contra h
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 17 / 16 by norm_num)
    (le_of_not_gt h) 64
  have he : Real.exp (1 / 64 : ℝ) ^ 64 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num
  rw [he] at hp
  have hn : (3 : ℝ) < (17 / 16 : ℝ) ^ 64 := by norm_num
  linarith [Real.exp_one_lt_three]

lemma exp_polynomial_lower {x : ℝ} (hx : 0 ≤ x) : x ^ 4 / 256 ≤ Real.exp x := by
  have hb : x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have hp := pow_le_pow_left₀ (show 0 ≤ x / 4 by positivity) hb 4
  have he : Real.exp (x / 4) ^ 4 = Real.exp x := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [he] at hp
  nlinarith

lemma boundary_small_terms {x : ℝ} (hx : 64 ≤ x) :
    Real.exp (-x) ≤ 1 / 4 ∧
      Real.exp (-x) * (2 + 64 * x) / 3 ≤ 1 / 32 := by
  have hx0 : 0 ≤ x := by linarith
  have hu := (Real.exp_pos (-x)).le
  have he : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hl : 4 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hmul := mul_le_mul_of_nonneg_right hl hu
  have hx4 := mul_le_mul_of_nonneg_right (exp_polynomial_lower hx0) hu
  have hcube := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show (0 : ℝ) ≤ 64 by norm_num) hx 3) hx0
  have hpoly : 8192 * (2 + 64 * x) ≤ 3 * x ^ 4 := by
    nlinarith
  have hpoly' := mul_le_mul_of_nonneg_right hpoly hu
  constructor <;> nlinarith

lemma boundaryTilt_facts {x : ℝ} (hx : 64 ≤ x) : Tilt (boundaryTilt x) := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < 64 * x := by positivity
  have hfrac : 0 < 1 / (64 * x) := by positivity
  have hfrac1 : 1 / (64 * x) < 1 := (div_lt_one hd).mpr (by linarith)
  unfold boundaryTilt Tilt
  exact ⟨by linarith, by linarith⟩

lemma boundary_coefficients {x : ℝ} (hx : 64 ≤ x) :
    0 ≤ 2 / ((1 + boundaryTilt x) * (2 - boundaryTilt x)) ∧
      2 / ((1 + boundaryTilt x) * (2 - boundaryTilt x)) ≤ 1 ∧
      rootCoefficient (boundaryTilt x) ≤ (2 + 64 * x) / 3 := by
  have hz := boundaryTilt_facts hx
  have hz2 : boundaryTilt x < 2 := by linarith [hz.2]
  have hd : 0 < (1 + boundaryTilt x) * (2 - boundaryTilt x) := by
    have := hz.1
    positivity
  have hden : 2 ≤ (1 + boundaryTilt x) * (2 - boundaryTilt x) := by
    nlinarith [mul_nonneg hz.1.le (show 0 ≤ 1 - boundaryTilt x by linarith [hz.2])]
  refine ⟨by positivity, (div_le_one hd).mpr hden, ?_⟩
  have hrec : 1 / (1 - boundaryTilt x) = 64 * x := by
    unfold boundaryTilt
    have hx0 : x ≠ 0 := by linarith
    field_simp
    ring
  simpa only [hrec] using rootCoefficient_upper hz

lemma boundary_exp_identity {x : ℝ} (hx : 64 ≤ x) :
    Real.exp (-boundaryTilt x * x) = Real.exp (-x) * Real.exp (1 / 64 : ℝ) := by
  rw [← Real.exp_add]
  congr 1
  unfold boundaryTilt
  have hx0 : x ≠ 0 := by linarith
  field_simp
  ring

/-- The equality case belongs to the STEAC side, with an explicit finite witness. -/
theorem boundary_certificate {x : ℝ} (hx : 64 ≤ x) :
    mgf 2 x (boundaryTilt x) < 35 * Real.exp (-x) / 32 ∧
      9 * Real.exp (-x) / 8 ≤ plurality (survival 2 x) := by
  have hz := boundaryTilt_facts hx
  have hc := boundary_coefficients hx
  have ht := boundary_small_terms hx
  have hu := Real.exp_pos (-x)
  have hq : survival 2 x = Real.exp (-x) ^ 2 := by
    unfold survival
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hq0 := (survival_pos 2 x).le
  have hqsmall : survival 2 x ≤ 1 / 16 := by rw [hq]; nlinarith
  have hAq : 0 ≤ 2 / ((1 + boundaryTilt x) * (2 - boundaryTilt x)) * survival 2 x :=
    mul_nonneg hc.1 hq0
  have hAv := mul_le_mul_of_nonneg_right hc.2.1
    (Real.exp_pos (-boundaryTilt x * x)).le
  have hBq := mul_le_mul_of_nonneg_left hc.2.2 hq0
  have hsmall := mul_le_mul_of_nonneg_left ht.2 hu.le
  have hv := mul_lt_mul_of_pos_left exp_small_bound hu
  constructor
  · rw [mgf_split (by linarith [hz.2])]
    rw [boundary_exp_identity hx] at hAv
    rw [hq] at hBq
    rw [boundary_exp_identity hx]
    nlinarith
  · exact plurality_boundary_lower hq0 hqsmall hu.le hq.symm

theorem boundary_phase {x : ℝ} (hx : 64 ≤ x) :
    pluralityExponent 2 x < steacExponent 2 x := by
  have hc := boundary_certificate hx
  have hz := boundaryTilt_facts hx
  have hm := coefficient_le (show (0 : ℝ) ≤ 2 by norm_num)
    (show 0 ≤ x by linarith) hz
  apply coefficient_order_exponent (by norm_num) (by linarith)
  linarith [Real.exp_pos (-x)]

/-- Complete eventual comparison; no optimizer or asymptotic conclusion is assumed. -/
theorem eventual_population_phase {θ : ℝ} (hθ : 0 < θ) :
    ∃ H : ℝ, 0 < H ∧ ∀ x : ℝ, H ≤ x →
      (pluralityExponent θ x < steacExponent θ x ↔ θ ≤ 2) := by
  rcases lt_trichotomy θ 2 with hlo | heq | hhi
  · refine ⟨lowHorizon θ, ?_, ?_⟩
    · have h : 1 ≤ lowHorizon θ := le_max_left _ _
      linarith
    · intro x hx
      exact ⟨fun _ => hlo.le, fun _ => low_rate_phase hθ hlo hx⟩
  · subst θ
    refine ⟨64, by norm_num, ?_⟩
    intro x hx
    exact ⟨fun _ => le_rfl, fun _ => boundary_phase hx⟩
  · refine ⟨highHorizon θ, ?_, ?_⟩
    · have h : 1 ≤ highHorizon θ := le_max_left _ _
      linarith
    · intro x hx
      constructor
      · intro h
        have hh := high_rate_phase hhi hx
        linarith
      · intro h
        linarith

end PopulationPhase
