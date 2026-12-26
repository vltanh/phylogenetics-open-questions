module
public import FastMulRFSCritical.FiveDefs
public import FastMulRFSCritical.Adverse

@[expose] public noncomputable section

namespace FastMulRFSCritical.Five

private lemma retention_bounds (C : ℝ) (hC : 10000 ≤ C) :
    7/2*C⁻¹^6 ≤ retention C ∧ retention C ≤ 4*C⁻¹^6 := by
  have h : 0 < C := by linarith
  obtain ⟨hx,hx'⟩ := inv_bounds C hC
  obtain ⟨hs,hs'⟩ := pendant_bounds C hC
  have ht := decaying_power _ hx hx' (show 0 < 6 by decide)
  rw [pow_zero] at ht
  have eq : pendantSurvival C = C⁻¹^6/(1 + C⁻¹^6) := by
    unfold pendantSurvival
    field_simp
    ring
  have hlo : (99/100)*C⁻¹^6 ≤ pendantSurvival C := by
    rw [eq, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ C⁻¹^6 by positivity)]
  unfold retention
  constructor
  · have hm : (99/100 : ℝ)^3 ≤ (1 - pendantSurvival C)^3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 4))
      hm (by norm_num) (by positivity)
    linarith [show 0 < C⁻¹^6 by positivity]
  · have hm : (1 - pendantSurvival C)^3 ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    exact (mul_le_of_le_one_right (by positivity) hm).trans (by linarith)

theorem size_bounds (C : ℝ) (hC : 10000 ≤ C) :
    let t := nonemptyMass (C^5) (retention C)
    let z := geometricRatio (C^5) (retention C)
    3*C⁻¹^6 ≤ t ∧ t ≤ 4*C⁻¹^6 ∧ 3*C⁻¹ ≤ z ∧ z ≤ 4*C⁻¹ := by
  have h : 0 < C := by linarith
  obtain ⟨hx,hx'⟩ := inv_bounds C hC
  obtain ⟨hu,hu'⟩ := retention_bounds C hC
  have hu0 : 0 ≤ retention C := le_trans (by positivity) hu
  have eq (a : ℝ) : C^5 * (a*C⁻¹^6) = a*C⁻¹ := by field_simp
  have hu5 := mul_le_mul_of_nonneg_left hu' (show 0 ≤ C^5 by positivity)
  rw [eq] at hu5
  have ht : 3*C⁻¹^6 ≤ nonemptyMass (C^5) (retention C) := by
    rw [nonemptyMass, le_div_iff₀ (by positivity)]
    have hm : 1 + C^5 * retention C ≤ 7/6 := by linarith
    have hp := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*C⁻¹^6)
    linarith
  have ht' : nonemptyMass (C^5) (retention C) ≤ 4*C⁻¹^6 :=
    (div_le_self hu0 (le_add_of_nonneg_right (by positivity))).trans hu'
  refine ⟨ht,ht',?_⟩
  have hz : geometricRatio (C^5) (retention C) = C^5 * nonemptyMass (C^5) (retention C) := by
    rw [geometricRatio, nonemptyMass, mul_div_assoc]
  rw [hz, ← eq 3, ← eq 4]
  exact ⟨mul_le_mul_of_nonneg_left ht (by positivity), mul_le_mul_of_nonneg_left ht' (by positivity)⟩

theorem score_lower (C : ℝ) (hC : 10000 ≤ C) :
    1 / (20*C^9) < drift C := by
  obtain ⟨hx,hx'⟩ := inv_bounds C hC
  obtain ⟨hs,hs'⟩ := pendant_bounds C hC
  obtain ⟨ht,ht',hz,hz'⟩ := size_bounds C hC
  let z := geometricRatio (C^5) (retention C)
  have ht0 : 0 ≤ nonemptyMass (C^5) (retention C) := le_trans (by positivity) ht
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have coeff : 1/300 ≤ (1-z)/192-z := by unfold z; linarith
  have htz := mul_le_mul ht (pow_le_pow_left₀ (by positivity) hz 3) (by positivity) ht0
  have lead := mul_le_mul htz coeff (by norm_num) (by unfold z at hz0; positivity)
  unfold z at lead
  have hs2 := pow_le_pow_left₀ hs hs' 2
  unfold drift
  dsimp only
  rw [show 1/(20*C^9) = C⁻¹^9/20 by rw [inv_pow]; ring, div_eq_mul_inv 9, ← inv_pow]
  linarith only [lead, hs2, decaying_power _ hx hx' (show 9 < 20 by decide),
    decaying_power _ hx hx' (show 9 < 12 by decide), show 0 < C⁻¹^9 by positivity]

theorem expanded_mass_bound (C h : ℝ) (hC : 10000 ≤ C) (hh : h ≤ 2/C^6) :
    rawAdverse C h ≤ 300/C^9 := by
  obtain ⟨hx,hx'⟩ := inv_bounds C hC
  obtain ⟨hs,hs'⟩ := pendant_bounds C hC
  obtain ⟨ht,ht',hz,hz'⟩ := size_bounds C hC
  have ht0 : 0 ≤ nonemptyMass (C^5) (retention C) := le_trans (by positivity) ht
  have hz0 : 0 ≤ geometricRatio (C^5) (retention C) := le_trans (by positivity) hz
  rw [div_eq_mul_inv, ← inv_pow] at hh
  have hs2 := pow_le_pow_left₀ hs hs' 2
  have t3 := mul_le_mul ht' (pow_le_pow_left₀ hz0 hz' 3) (by positivity) (by positivity)
  have h2 := mul_le_mul (mul_le_mul hh ht' ht0 (by positivity))
    (pow_le_pow_left₀ hz0 hz' 2) (by positivity) (by positivity)
  unfold rawAdverse
  dsimp only
  rw [div_eq_mul_inv 12, ← inv_pow, div_eq_mul_inv 9, ← inv_pow, div_eq_mul_inv 300, ← inv_pow]
  linarith only [t3,h2,hs2,decaying_power _ hx hx' (show 9 < 20 by decide),
    decaying_power _ hx hx' (show 9 < 12 by decide),
    decaying_power _ hx hx' (show 9 < 14 by decide), show 0 < C⁻¹^9 by positivity]

theorem expanded_gate_bound (C adverse accepted : ℝ) (hC : 10000 ≤ C)
    (rawBound : adverse ≤ rawAdverse C (1/(1+C^5+C^6-2/C^20)))
    (acceptedBound : 1/(1+C^5+C^6-2/C^20) - 12/C^20 ≤ accepted) :
    adverse / accepted ≤ 1200/C^3 := by
  have pos : 0 < C := by linarith
  have hh := (expanded_survival_bounds C hC).2
  have ha := (expanded_mass_bounds C hC).2.trans acceptedBound
  have hr := rawBound.trans (expanded_mass_bound C _ hC hh)
  calc
    adverse / accepted ≤ (300/C^9)/(1/(4*C^6)) :=
      div_le_div₀ (by positivity) hr (by positivity) ha
    _ = _ := by field_simp; ring

end FastMulRFSCritical.Five
