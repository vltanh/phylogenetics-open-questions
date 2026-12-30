module
public import FastMulRFSCritical.Defs

@[expose] public noncomputable section

namespace FastMulRFSCritical

lemma inv_bounds (C : ℝ) (hC : 10000 ≤ C) : 0 < C⁻¹ ∧ C⁻¹ ≤ 1/10000 := by
  have h : 0 < C := by linarith
  rw [one_div]
  exact ⟨inv_pos.mpr h, (inv_le_inv₀ h (by norm_num)).mpr hC⟩

lemma pendant_bounds (C : ℝ) (hC : 10000 ≤ C) :
    0 ≤ pendantSurvival C ∧ pendantSurvival C ≤ C⁻¹^6 := by
  have h : 0 < C := by linarith
  rw [pendantSurvival, inv_pow, ← one_div (C^6)]
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by linarith)⟩

lemma outgroup_bounds (C : ℝ) (hC : 10000 ≤ C) :
    0 ≤ outgroupSurvival C ∧ outgroupSurvival C ≤ C⁻¹^6 := by
  have h : 0 < C := by linarith
  rw [outgroupSurvival, inv_pow, ← one_div (C^6)]
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by
    linarith [show 0 < C^5 by positivity])⟩

lemma singleton_bounds (C : ℝ) (hC : 10000 ≤ C) :
    5*C⁻¹^6 ≤ singletonRetention C ∧ singletonRetention C ≤ 6*C⁻¹^6 := by
  have h : 0 < C := by linarith
  obtain ⟨hx, hx'⟩ := inv_bounds C hC
  obtain ⟨hs, hs'⟩ := pendant_bounds C hC
  have ht : C⁻¹^6 ≤ 1/10000 :=
    (pow_le_of_le_one hx.le (by linarith) (by decide : 6 ≠ 0)).trans hx'
  have hsp : 0 ≤ 1 - pendantSurvival C := by linarith
  have eq : pendantSurvival C = C⁻¹^6/(1 + C⁻¹^6) := by
    unfold pendantSurvival
    field_simp
    ring
  have hlo : (99/100)*C⁻¹^6 ≤ pendantSurvival C := by
    rw [eq, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ C⁻¹^6 by positivity)]
  unfold singletonRetention
  constructor
  · have hm : (99/100 : ℝ)^5 ≤ (1 - pendantSurvival C)^5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 6))
      hm (by norm_num) (by positivity)
    linarith [show 0 < C⁻¹^6 by positivity]
  · have hm : (1 - pendantSurvival C)^5 ≤ 1 :=
      pow_le_one₀ hsp (by linarith)
    exact (mul_le_of_le_one_right (by positivity) hm).trans (by linarith)

private lemma scaled_inv (C a : ℝ) (h : 0 < C) :
    C^5 * (a*C⁻¹^6) = a*C⁻¹ := by
  field_simp

lemma nonempty_bounds (C : ℝ) (hC : 10000 ≤ C) :
    4*C⁻¹^6 ≤ nonemptyMass (C^5) (singletonRetention C) ∧
    nonemptyMass (C^5) (singletonRetention C) ≤ 6*C⁻¹^6 := by
  have h : 0 < C := by linarith
  obtain ⟨hx, hx'⟩ := inv_bounds C hC
  obtain ⟨hu, hu'⟩ := singleton_bounds C hC
  have hu0 : 0 ≤ singletonRetention C := le_trans (by positivity) hu
  have hu5 := mul_le_mul_of_nonneg_left hu' (show 0 ≤ C^5 by positivity)
  rw [scaled_inv C 6 h] at hu5
  unfold nonemptyMass
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have hm : 1 + C^5 * singletonRetention C ≤ 5/4 := by linarith
    have hp := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*C⁻¹^6)
    linarith
  · exact (div_le_self hu0 (le_add_of_nonneg_right (by positivity))).trans hu'

lemma ratio_bounds (C : ℝ) (hC : 10000 ≤ C) :
    4*C⁻¹ ≤ geometricRatio (C^5) (singletonRetention C) ∧
    geometricRatio (C^5) (singletonRetention C) ≤ 6*C⁻¹ := by
  have h : 0 < C := by linarith
  obtain ⟨ht, ht'⟩ := nonempty_bounds C hC
  have eq : geometricRatio (C^5) (singletonRetention C) =
      C^5 * nonemptyMass (C^5) (singletonRetention C) := by
    rw [geometricRatio, nonemptyMass, mul_div_assoc]
  rw [eq, ← scaled_inv C 4 h, ← scaled_inv C 6 h]
  exact ⟨mul_le_mul_of_nonneg_left ht (by positivity),
    mul_le_mul_of_nonneg_left ht' (by positivity)⟩

lemma fifth_bounds (C : ℝ) (hC : 10000 ≤ C) :
    0 ≤ fifthMoment (C^5) ∧ fifthMoment (C^5) ≤ 541*C^20 := by
  have h : 1 ≤ C := by linarith
  have hp : 0 < C := by linarith
  have h0 : 1 ≤ C^20 := one_le_pow₀ h
  have h1 : C^5 ≤ C^20 := pow_le_pow_right₀ h (by decide)
  have h2 : C^10 ≤ C^20 := pow_le_pow_right₀ h (by decide)
  have h3 : C^15 ≤ C^20 := pow_le_pow_right₀ h (by decide)
  unfold fifthMoment
  exact ⟨by positivity, by linarith⟩

end FastMulRFSCritical
