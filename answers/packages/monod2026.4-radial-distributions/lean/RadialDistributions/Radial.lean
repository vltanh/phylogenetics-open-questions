import RadialDistributions.Atlas

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology Real

namespace RadialDistributions

theorem radial_moment (d : ℕ) (hd : 0 < d) (p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    radialMoment d p b =
      b ^ (-(d : ℝ) / p) * (1 / p) * Real.Gamma ((d : ℝ) / p) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  simpa [radialMoment, radialKernel] using
    integral_rpow_mul_exp_neg_mul_rpow (p := p) (q := (d : ℝ) - 1) hp (by linarith) hb

theorem dimension_radial_moment (d : ℕ) (hd : 0 < d) (p b : ℝ)
    (hp : 0 < p) (hb : 0 < b) :
    (d : ℝ) * radialMoment d p b = gammaScale d p b := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [radial_moment d hd p b hp hb]
  unfold gammaScale
  rw [add_comm 1 ((d : ℝ) / p), Real.Gamma_add_one (ne_of_gt (div_pos hd' hp))]
  ring

theorem gammaScale_pos (d : ℕ) (hd : 0 < d) (p b : ℝ)
    (hp : 0 < p) (hb : 0 < b) : 0 < gammaScale d p b := by
  unfold gammaScale
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  exact mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos (by positivity))

theorem shell_power_identity (d : ℕ) (p b r : ℝ) (hr : 0 < r) :
    shellWeight p b r * r ^ d =
      (p * b) * (r ^ (p + (d : ℝ) - 1) * radialKernel p b r) := by
  unfold shellWeight
  rw [← Real.rpow_natCast r d]
  have heq : p + (d : ℝ) - 1 = (p - 1) + (d : ℝ) := by ring
  rw [heq, Real.rpow_add hr]
  ring

theorem shell_power_integrable (d : ℕ) (p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    IntegrableOn (fun r => shellWeight p b r * r ^ d) (Ioi (0 : ℝ)) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := p + (d : ℝ) - 1) (by have := Nat.cast_nonneg (α := ℝ) d; linarith) hp hb).const_mul (p * b)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (shell_power_identity d p b r hr).symm

theorem shell_power_integral (d : ℕ) (p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    (∫ r in Ioi (0 : ℝ), shellWeight p b r * r ^ d) = gammaScale d p b := by
  have heq : (∫ r in Ioi (0 : ℝ), shellWeight p b r * r ^ d) =
      (p * b) * (∫ r in Ioi (0 : ℝ),
        r ^ (p + (d : ℝ) - 1) * radialKernel p b r) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => shell_power_identity d p b r hr)
  rw [heq]
  unfold radialKernel
  rw [integral_rpow_mul_exp_neg_mul_rpow hp
    (by have := Nat.cast_nonneg (α := ℝ) d; linarith : -1 < p + (d : ℝ) - 1) hb]
  have ha : (p + (d : ℝ) - 1 + 1) / p = 1 + (d : ℝ) / p := by
    field_simp [ne_of_gt hp]
    <;> ring
  have he : -(p + (d : ℝ) - 1 + 1) / p = -(d : ℝ) / p - 1 := by
    field_simp [ne_of_gt hp]
    <;> ring
  rw [ha, he, Real.rpow_sub hb, Real.rpow_one]
  unfold gammaScale
  field_simp [ne_of_gt hp, ne_of_gt hb]
  <;> ring

theorem ballIntegral_power_volume (d : ℕ) (p b c : ℝ)
    (hp : 0 < p) (hb : 0 < b) (V : ℝ → ℝ)
    (hV : ∀ r, 0 < r → V r = c * r ^ d) :
    ballIntegral p b V = c * gammaScale d p b := by
  unfold ballIntegral
  calc
    (∫ r in Ioi (0 : ℝ), shellWeight p b r * V r) =
        ∫ r in Ioi (0 : ℝ), c * (shellWeight p b r * r ^ d) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [hV r hr]
      ring
    _ = c * gammaScale d p b := by rw [integral_const_mul, shell_power_integral d p b hp hb]

theorem fan_star_normalizer {J E : Type*} [Fintype J] [Fintype E] [Nonempty E]
    {d : ℕ} (rank : J → E → Fin (d + 1))
    (hsurj : ∀ j, Function.Surjective (rank j))
    (p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    fanNormalizer rank p b (fun _ => 0) =
      (Fintype.card J : ℝ) * gammaScale d p b / (d.factorial : ℝ) := by
  have hV (r : ℝ) (hr : 0 < r) : (fanBallVolume rank (fun _ => 0) r).toReal =
      ((Fintype.card J : ℝ) / (d.factorial : ℝ)) * r ^ d := by
    have heq := congrArg ENNReal.toReal (fan_star_ball_volume rank hsurj r hr.le)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le] at heq
    have hf : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    apply (mul_left_cancel₀ hf)
    calc
      (d.factorial : ℝ) * (fanBallVolume rank (fun _ => 0) r).toReal =
          (Fintype.card J : ℝ) * r ^ d := heq
      _ = (d.factorial : ℝ) * (((Fintype.card J : ℝ) / (d.factorial : ℝ)) * r ^ d) := by
        field_simp
  unfold fanNormalizer
  rw [ballIntegral_power_volume d p b _ hp hb _ hV]
  ring

/-- The one-dimensional sampler law is exactly Mathlib's shape-d/p, rate-one Gamma law. -/
theorem gamma_coordinate_density (d : ℕ) (p q : ℝ) (hq : 0 ≤ q) :
    gammaCoordinateDensity d p q = ProbabilityTheory.gammaPDFReal ((d : ℝ) / p) 1 q := by
  simp only [gammaCoordinateDensity, ProbabilityTheory.gammaPDFReal, if_pos hq,
    Real.one_rpow, one_mul, div_eq_mul_inv]
  ring

theorem gammaScale_sigma (d : ℕ) (p σ : ℝ) (hp : 0 < p) (hσ : 0 < σ) :
    gammaScale d p (σ ^ (-p)) = σ ^ d * Real.Gamma (1 + (d : ℝ) / p) := by
  unfold gammaScale
  rw [← Real.rpow_mul hσ.le]
  have he : (-p) * (-(d : ℝ) / p) = (d : ℝ) := by
    field_simp [ne_of_gt hp]
  rw [he, Real.rpow_natCast]

theorem gamma_sampler_probability (d : ℕ) (hd : 0 < d) (p : ℝ) (hp : 0 < p) :
    IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ((d : ℝ) / p) 1) := by
  apply ProbabilityTheory.isProbabilityMeasure_gammaMeasure
  · exact div_pos (by exact_mod_cast hd) hp
  · norm_num

end RadialDistributions
