module
public import FastMulRFSCritical.Adverse

@[expose] public noncomputable section

open Filter Topology

namespace FastMulRFSCritical

private lemma quartet_remainder (x s g t z : ℝ)
    (lo : 0 < x) (hi : x ≤ 1/10000)
    (hs : 0 ≤ s) (hs' : s ≤ x^6) (hg : g ≤ x^6)
    (ht : 4*x^6 ≤ t) (ht' : t ≤ 6*x^6)
    (hz : 4*x ≤ z) (hz' : z ≤ 6*x) :
    let main := (1 - g) * t * (1 - z) * z^3 * (5/18)
    0 < main ∧ 22*x^20 + 15*s^2 + t*z^4 + g*t*z^2 ≤ 31*x*main := by
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have big : 9/10 ≤ 1 - g := by
    linarith [pow_le_of_le_one lo.le (show x ≤ 1 by linarith) (show 6 ≠ 0 by decide)]
  have keep : 9/10 ≤ 1 - z := by linarith
  let main := (1 - g) * t * (1 - z) * z^3 * (5/18)
  have lower : t*z^3/5 ≤ main := by
    have a := mul_le_mul big keep (by norm_num) (by linarith)
    have b := mul_le_mul_of_nonneg_right a (show 0 ≤ t*z^3 by positivity)
    unfold main
    linarith only [b, show 0 < t*z^3 by positivity]
  have scale : 256*x^9 ≤ t*z^3 := by
    calc
      _ = (4*x^6)*(4*x)^3 := by ring
      _ ≤ _ := mul_le_mul ht (pow_le_pow_left₀ (by positivity) hz _) (by positivity) t0.le
  have lowerX := mul_le_mul_of_nonneg_left lower lo.le
  have scaleX := mul_le_mul_of_nonneg_left scale lo.le
  have s2 := pow_le_pow_left₀ hs hs' 2
  have tail := mul_le_mul_of_nonneg_left hz' (show 0 ≤ t*z^3 by positivity)
  have out := mul_le_mul (mul_le_mul hg ht' t0.le (by positivity))
    (pow_le_pow_left₀ z0.le hz' 2) (by positivity) (by positivity)
  refine ⟨lt_of_lt_of_le (by positivity) lower, ?_⟩
  change 22*x^20 + 15*s^2 + t*z^4 + g*t*z^2 ≤ 31*x*main
  linarith only [lowerX, scaleX, s2, tail, out, show 0 < x^10 by positivity,
    decaying_power x lo hi (show 10 < 12 by decide),
    decaying_power x lo hi (show 10 < 14 by decide),
    decaying_power x lo hi (show 10 < 20 by decide)]

private lemma complete_remainder (x f t z : ℝ)
    (lo : 0 < x) (hi : x ≤ 1/10000)
    (hf : f ≤ 541*x^16) (ht : 4*x^6 ≤ t)
    (hz : 4*x ≤ z) (hz' : z ≤ 6*x) :
    let main := t * (1 - z) * z^5 * (5/324)
    0 < main ∧ 22*x^20 + 15*f + t*z^6 ≤ 433*x*main := by
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have keep : 9/10 ≤ 1 - z := by linarith
  let main := t * (1 - z) * z^5 * (5/324)
  have lower : t*z^5/72 ≤ main := by
    have a := mul_le_mul_of_nonneg_right keep (show 0 ≤ t*z^5 by positivity)
    unfold main
    linarith only [a]
  have scale : 4096*x^11 ≤ t*z^5 := by
    calc
      _ = (4*x^6)*(4*x)^5 := by ring
      _ ≤ _ := mul_le_mul ht (pow_le_pow_left₀ (by positivity) hz _) (by positivity) t0.le
  have lowerX := mul_le_mul_of_nonneg_left lower lo.le
  have scaleX := mul_le_mul_of_nonneg_left scale lo.le
  have tail := mul_le_mul_of_nonneg_left hz' (show 0 ≤ t*z^5 by positivity)
  refine ⟨lt_of_lt_of_le (by positivity) lower, ?_⟩
  change 22*x^20 + 15*f + t*z^6 ≤ 433*x*main
  linarith only [lowerX, scaleX, hf, tail, show 0 < x^12 by positivity,
    decaying_power x lo hi (show 12 < 16 by decide),
    decaying_power x lo hi (show 12 < 20 by decide)]

theorem quartet_mass_control (C : ℝ) (hC : 10000 ≤ C) :
    let s := pendantSurvival C
    let g := outgroupSurvival C
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    let main := (1 - g) * t * (1 - z) * z^3 * (5/18)
    let e := shortError C + 15*s^2 + t*z^4 + g*t*z^2
    0 < main ∧ e ≤ (31/C)*main := by
  obtain ⟨lo,hi⟩ := inv_bounds C hC
  obtain ⟨hs,hs'⟩ := pendant_bounds C hC
  obtain ⟨ht,ht'⟩ := nonempty_bounds C hC
  obtain ⟨hz,hz'⟩ := ratio_bounds C hC
  have hg := (outgroup_bounds C hC).2
  dsimp only [shortError]
  rw [show 22/C^20 = 22*C⁻¹^20 by rw [inv_pow]; ring, div_eq_mul_inv (31:ℝ) C]
  exact quartet_remainder _ _ _ _ _ lo hi hs hs' hg ht ht' hz hz'

theorem complete_mass_control (C : ℝ) (hC : 10000 ≤ C) :
    let s := pendantSurvival C
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    let main := t * (1 - z) * z^5 * (5/324)
    let e := shortError C + 15*s^6*fifthMoment (C^5) + t*z^6
    0 < main ∧ e ≤ (433/C)*main := by
  obtain ⟨lo,hi⟩ := inv_bounds C hC
  obtain ⟨hs,hs'⟩ := pendant_bounds C hC
  obtain ⟨ht,_⟩ := nonempty_bounds C hC
  obtain ⟨hz,hz'⟩ := ratio_bounds C hC
  obtain ⟨hf,hf'⟩ := fifth_bounds C hC
  have pos : 0 < C := by linarith
  have err : (pendantSurvival C)^6 * fifthMoment (C^5) ≤ 541*C⁻¹^16 := by
    calc
      _ ≤ (C⁻¹^6)^6 * (541*C^20) := mul_le_mul (pow_le_pow_left₀ hs hs' _) hf' hf (by positivity)
      _ = _ := by field_simp
  dsimp only [shortError]
  rw [show 22/C^20 = 22*C⁻¹^20 by rw [inv_pow]; ring, div_eq_mul_inv (433:ℝ) C, mul_assoc 15]
  exact complete_remainder _ _ _ _ lo hi err ht hz hz'

theorem quartet_gate_error (C accepted adverse : ℝ) (hC : 10000 ≤ C) :
    let s := pendantSurvival C
    let g := outgroupSurvival C
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    let main := (1 - g) * t * (1 - z) * z^3 * (5/18)
    let e := shortError C + 15*s^2 + t*z^4 + g*t*z^2
    |accepted - main| ≤ e → |adverse - (2/3)*main| ≤ e →
      0 < accepted ∧ |adverse / accepted - 2/3| ≤ 62/(C-31) := by
  intro s g t z main e ha hb
  obtain ⟨hm,he⟩ := quartet_mass_control C hC
  have bound := adverse_ratio_relative C 31 main accepted adverse (2/3)
    (by linarith) (by linarith) hm (by norm_num) (by norm_num) (ha.trans he) (hb.trans he)
  rw [show (2:ℝ)*31 = 62 by norm_num] at bound
  exact bound

theorem quartet_gate_limit_from_errors (accepted adverse : ℝ → ℝ)
    (errors : ∀ᶠ C in atTop,
      let s := pendantSurvival C
      let g := outgroupSurvival C
      let t := nonemptyMass (C^5) (singletonRetention C)
      let z := geometricRatio (C^5) (singletonRetention C)
      let main := (1 - g) * t * (1 - z) * z^3 * (5/18)
      let e := shortError C + 15*s^2 + t*z^4 + g*t*z^2
      |accepted C - main| ≤ e ∧ |adverse C - (2/3)*main| ≤ e) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 (2/3)) := by
  let leading (C : ℝ) :=
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    (1 - outgroupSurvival C) * t * (1 - z) * z^3 * (5/18)
  apply adverse_ratio_tendsto leading accepted adverse 31 (2/3) (by norm_num) (by norm_num)
  filter_upwards [errors, eventually_ge_atTop 10000] with C herr hC
  obtain ⟨hm,he⟩ := quartet_mass_control C hC
  exact ⟨hm,herr.1.trans he,herr.2.trans he⟩

theorem complete_gate_error (C accepted adverse : ℝ) (hC : 10000 ≤ C) :
    let s := pendantSurvival C
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    let main := t * (1 - z) * z^5 * (5/324)
    let e := shortError C + 15*s^6*fifthMoment (C^5) + t*z^6
    |accepted - main| ≤ e → |adverse - (2699/2700)*main| ≤ e →
      0 < accepted ∧ |adverse / accepted - 2699/2700| ≤ 866/(C-433) := by
  intro s t z main e ha hb
  obtain ⟨hm,he⟩ := complete_mass_control C hC
  have bound := adverse_ratio_relative C 433 main accepted adverse (2699/2700)
    (by linarith) (by linarith) hm (by norm_num) (by norm_num) (ha.trans he) (hb.trans he)
  rw [show (2:ℝ)*433 = 866 by norm_num] at bound
  exact bound

theorem complete_gate_limit_from_errors (accepted adverse : ℝ → ℝ)
    (errors : ∀ᶠ C in atTop,
      let s := pendantSurvival C
      let t := nonemptyMass (C^5) (singletonRetention C)
      let z := geometricRatio (C^5) (singletonRetention C)
      let main := t * (1 - z) * z^5 * (5/324)
      let e := shortError C + 15*s^6*fifthMoment (C^5) + t*z^6
      |accepted C - main| ≤ e ∧ |adverse C - (2699/2700)*main| ≤ e) :
    Tendsto (fun C => adverse C / accepted C) atTop (𝓝 (2699/2700)) := by
  let leading (C : ℝ) :=
    let t := nonemptyMass (C^5) (singletonRetention C)
    let z := geometricRatio (C^5) (singletonRetention C)
    t * (1 - z) * z^5 * (5/324)
  apply adverse_ratio_tendsto leading accepted adverse 433 (2699/2700) (by norm_num) (by norm_num)
  filter_upwards [errors, eventually_ge_atTop 10000] with C herr hC
  obtain ⟨hm,he⟩ := complete_mass_control C hC
  exact ⟨hm,herr.1.trans he,herr.2.trans he⟩

end FastMulRFSCritical
