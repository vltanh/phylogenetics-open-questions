module

public import HybridConsistency.Histories

@[expose] public section
namespace HybridConsistency

theorem exponential_power_bound (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f) :
    k * (Real.exp f - 1) ≤ Real.exp (k * f) - 1 := by
  have hE : 0 ≤ Real.exp f := (Real.exp_pos f).le
  have hsmall := Real.add_one_le_exp (-f)
  have hsmall' := mul_le_mul_of_nonneg_left hsmall hE
  have hcancel : Real.exp f * Real.exp (-f) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hcancel] at hsmall'
  have hfd : Real.exp f - 1 ≤ f * Real.exp f := by nlinarith
  have hlarge := Real.add_one_le_exp ((k - 1) * f)
  have hlarge' := mul_le_mul_of_nonneg_left hlarge hE
  have hprod : Real.exp f * Real.exp ((k - 1) * f) = Real.exp (k * f) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hprod] at hlarge'
  have hscaled := mul_le_mul_of_nonneg_left hfd (sub_nonneg.mpr hk)
  nlinarith

theorem tilt_odds_dominates (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f) :
    3 * (Real.exp f - 1) ≤ tiltOdds k f := by
  have hk0 : 0 < k := by linarith
  have hE : 0 ≤ Real.exp f - 1 := by
    have h := Real.add_one_le_exp f
    linarith
  have hp := exponential_power_bound k f hk hf
  have hkp : 0 ≤ (k + 2) / k := by positivity
  have hm := mul_le_mul_of_nonneg_left hp hkp
  have hc : 3 ≤ k + 2 := by linarith
  have hm2 := mul_le_mul_of_nonneg_right hc hE
  have heq : (k + 2) / k * (k * (Real.exp f - 1)) =
      (k + 2) * (Real.exp f - 1) := by field_simp [ne_of_gt hk0]; ring
  rw [heq] at hm
  exact hm2.trans hm

theorem tilt_contrast_dominates (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f) :
    mscContrast f ≤ tiltContrast k f := by
  have hE : 1 ≤ Real.exp f := by
    have h := Real.add_one_le_exp f
    linarith
  have ho := tilt_odds_dominates k f hk hf
  have ho0 : 0 ≤ tiltOdds k f := by linarith
  have hd : 0 < tiltOdds k f + 3 := by linarith
  unfold mscContrast tiltContrast
  rw [Real.exp_neg]
  apply (le_div_iff₀ hd).2
  have hE0 : Real.exp f ≠ 0 := ne_of_gt (Real.exp_pos f)
  apply (mul_le_mul_right (Real.exp_pos f)).mp
  have hid : ((1 - (Real.exp f)⁻¹) * (tiltOdds k f + 3)) * Real.exp f =
      tiltOdds k f * Real.exp f + 3 * (Real.exp f - 1) - tiltOdds k f := by
    field_simp [hE0]
    <;> ring
  rw [hid]
  linarith

theorem tilt_contrast_strict (k f : ℝ) (hk : 1 < k) (hf : 0 < f) :
    mscContrast f < tiltContrast k f := by
  have hk0 : 0 < k := by linarith
  have hE : 0 < Real.exp f - 1 := by
    have h := Real.one_lt_exp_iff.mpr hf
    linarith
  have hp := exponential_power_bound k f hk.le hf.le
  have hkp : 0 ≤ (k + 2) / k := by positivity
  have hm := mul_le_mul_of_nonneg_left hp hkp
  have heq : (k + 2) / k * (k * (Real.exp f - 1)) =
      (k + 2) * (Real.exp f - 1) := by field_simp [ne_of_gt hk0]; ring
  rw [heq] at hm
  have hstrict : 3 * (Real.exp f - 1) < (k + 2) * (Real.exp f - 1) :=
    mul_lt_mul_of_pos_right (by linarith) hE
  have ho : 3 * (Real.exp f - 1) < tiltOdds k f := hstrict.trans_le hm
  have ho0 : 0 < tiltOdds k f := by linarith
  have hd : 0 < tiltOdds k f + 3 := by linarith
  unfold mscContrast tiltContrast
  rw [Real.exp_neg]
  apply (lt_div_iff₀ hd).2
  apply (mul_lt_mul_right (Real.exp_pos f)).mp
  have hE0 : Real.exp f ≠ 0 := ne_of_gt (Real.exp_pos f)
  have hid : ((1 - (Real.exp f)⁻¹) * (tiltOdds k f + 3)) * Real.exp f =
      tiltOdds k f * Real.exp f + 3 * (Real.exp f - 1) - tiltOdds k f := by
    field_simp [hE0]
    <;> ring
  rw [hid]
  linarith

theorem contrast_from_mass (k f : ℝ) (hk : 0 < k) (hf : 0 ≤ f) :
    signalMass k (Real.exp (-(k * f))) /
      totalMass k (Real.exp (-(k * f))) = tiltContrast k f := by
  have hz : 0 < Real.exp (-(k * f)) := Real.exp_pos _
  have hz1 : Real.exp (-(k * f)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith
  have hp := mass_positive k (Real.exp (-(k * f))) hk hz hz1
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hk2 : k + 2 ≠ 0 := ne_of_gt (by linarith : 0 < k + 2)
  have hE0 : Real.exp (k * f) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have ho : 0 ≤ tiltOdds k f := by
    unfold tiltOdds
    apply mul_nonneg (by positivity)
    have h := Real.add_one_le_exp (k * f)
    nlinarith
  have hod : tiltOdds k f + 3 ≠ 0 := ne_of_gt (by linarith : 0 < tiltOdds k f + 3)
  unfold tiltContrast
  apply (div_eq_div_iff (ne_of_gt hp.2.2) hod).2
  simp only [signalMass, totalMass, discordantMass, tiltOdds]
  rw [Real.exp_neg]
  field_simp [hk0, hk2, hE0]
  <;> ring

end HybridConsistency
