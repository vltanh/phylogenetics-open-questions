module
public import FastMulRFSCritical.Size

@[expose] public noncomputable section

namespace FastMulRFSCritical

private lemma leading_lower (C : ℝ) (hC : 10000 ≤ C) (a : ℝ) (ha : 1/3000 ≤ a) :
    4096/3000*C⁻¹^11 ≤ nonemptyMass (C^5) (singletonRetention C) *
      geometricRatio (C^5) (singletonRetention C)^5 * a := by
  have hx := (inv_bounds C hC).1
  have ht := (nonempty_bounds C hC).1
  have hz := (ratio_bounds C hC).1
  have ht0 : 0 ≤ nonemptyMass (C^5) (singletonRetention C) := le_trans (by positivity) ht
  have hz0 : 0 ≤ geometricRatio (C^5) (singletonRetention C) := le_trans (by positivity) hz
  calc
    4096/3000*C⁻¹^11 = (4*C⁻¹^6)*(4*C⁻¹)^5*(1/3000) := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul ht (pow_le_pow_left₀ (by positivity) hz 5) (by positivity) ht0)
      ha (by norm_num) (by positivity)

private lemma common_error (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1/10000) :
    44*x^20 + 30*x^12 + 864*x^14 < 1096/3000*x^11 := by
  have hx1 : x ≤ 1 := by linarith
  have h14 := pow_le_pow_of_le_one hx.le hx1 (show 12 ≤ 14 by decide)
  have h20 := pow_le_pow_of_le_one hx.le hx1 (show 12 ≤ 20 by decide)
  have h12 := mul_le_mul_of_nonneg_left hx' (show 0 ≤ x^11 by positivity)
  rw [← pow_succ] at h12
  linarith [show 0 < x^11 by positivity]

private lemma common_lower (C : ℝ) (hC : 10000 ≤ C) (g : ℝ) (hg : g ≤ 2*C⁻¹^6) :
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    1/C^11 < t*z^5*((1-z)/972-z) -
      2*(shortError C + 15*pendantSurvival C^2 + g*t*z^2) := by
  dsimp only
  obtain ⟨hx,hx'⟩ := inv_bounds C hC
  obtain ⟨hs,hs'⟩ := pendant_bounds C hC
  obtain ⟨ht,ht'⟩ := nonempty_bounds C hC
  obtain ⟨hz,hz'⟩ := ratio_bounds C hC
  let z := geometricRatio (C^5) (singletonRetention C)
  have ht0 : 0 ≤ nonemptyMass (C^5) (singletonRetention C) := le_trans (by positivity) ht
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have lead := leading_lower C hC ((1-z)/972-z) (by unfold z; linarith)
  have hgt := mul_le_mul hg ht' ht0 (by positivity)
  have hgtz := mul_le_mul hgt (pow_le_pow_left₀ hz0 hz' 2) (by positivity) (by positivity)
  have hs2 := pow_le_pow_left₀ hs hs' 2
  rw [one_div, ← inv_pow, shortError, div_eq_mul_inv 22, ← inv_pow]
  unfold z at lead
  linarith only [lead, hgtz, hs2, common_error C⁻¹ hx hx']

private lemma complete_error (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1/10000) :
    44*x^20 + 16230*x^16 < 1096/3000*x^11 := by
  have hx1 : x ≤ 1 := by linarith
  have h16 := pow_le_pow_of_le_one hx.le hx1 (show 13 ≤ 16 by decide)
  have h20 := pow_le_pow_of_le_one hx.le hx1 (show 13 ≤ 20 by decide)
  have h13 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hx' 2)
    (show 0 ≤ x^11 by positivity)
  rw [← pow_add] at h13
  linarith [show 0 < x^11 by positivity]

/-- Lemma 4, the rational lower bound before screening. -/
theorem ungated_score_lower (C : ℝ) (hC : 10000 ≤ C) :
    1 / C ^ (11 : ℕ) < ungatedLower C := by
  exact common_lower C hC (outgroupSurvival C)
    ((outgroup_bounds C hC).2.trans (by linarith [show 0 ≤ C⁻¹^6 by positivity]))

/-- Lemma 5, the lower bound for a complete-ingroup-gated observation
conditional on survival of the outgroup. -/
theorem complete_score_lower (C : ℝ) (hC : 10000 ≤ C) :
    1 / C ^ (11 : ℕ) < completeLower C := by
  have h : 0 < C := by linarith
  obtain ⟨hx,hx'⟩ := inv_bounds C hC
  obtain ⟨hs,hs'⟩ := pendant_bounds C hC
  obtain ⟨hm,hm'⟩ := fifth_bounds C hC
  have hz' := (ratio_bounds C hC).2
  let z := geometricRatio (C^5) (singletonRetention C)
  have lead := leading_lower C hC (5*(1-z)/3888-z) (by unfold z; linarith)
  have hsm := mul_le_mul (pow_le_pow_left₀ hs hs' 6) hm' hm (by positivity)
  rw [show (C⁻¹^6)^6 * (541*C^20) = 541*C⁻¹^16 by field_simp] at hsm
  unfold completeLower
  dsimp only
  rw [one_div, ← inv_pow, shortError, div_eq_mul_inv 22, ← inv_pow]
  unfold z at lead
  linarith only [lead, hsm, complete_error C⁻¹ hx hx']

/-- The expanded ten-taxon construction retains positive score drift. -/
theorem expanded_score_lower (C : ℝ) (hC : 10000 ≤ C) :
    1 / C ^ (11 : ℕ) < expandedLower C := by
  exact common_lower C hC (2 / C^6) (by rw [div_eq_mul_inv, inv_pow])

end FastMulRFSCritical
