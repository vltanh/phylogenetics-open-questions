module

public import AnchorThreshold.Defs
import all AnchorThreshold.Defs

set_option autoImplicit false

public noncomputable section

namespace AnchorThresholdChallenge

open AnchorThreshold

open Filter
open scoped BigOperators

theorem paired_order (x y z w : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w) :
    x*z+y*w ≤ x*y+z*w ∧ x*w+y*z ≤ x*y+z*w := by
  constructor
  · have hp := mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr (hxy.trans (hyz.trans hzw)))
    nlinarith
  · have hp := mul_nonneg (sub_nonneg.mpr (hyz.trans hzw)) (sub_nonneg.mpr (hxy.trans hyz))
    nlinarith

theorem relative_threshold (D : ℝ) (_h : 0 ≤ D) :
    gamma .classes * D = (4/15) * (gamma .exclusion * D) := by
  norm_num [gamma]
  ring

theorem strict_phase (h μ : ℝ) (T c : Taxon → ℝ) (flavor : Flavor) :
    let R := fun i => terminalFactor μ (T i) (c i)
    let critical := gamma flavor * (maxAlternative R-pairing R .ab_cd)
    (h > critical → (∀ s, s ≠ .ab_cd → 0 < leading flavor h μ T c s)) ∧
      (h < critical → (∃ s, s ≠ .ab_cd ∧ leading flavor h μ T c s < 0)) := by
  let R := fun i => terminalFactor μ (T i) (c i)
  have hg : 0 ≤ gamma flavor := by cases flavor <;> norm_num [gamma]
  change (h > gamma flavor * (maxAlternative R - pairing R .ab_cd) → _) ∧
    (h < gamma flavor * (maxAlternative R - pairing R .ab_cd) → _)
  constructor
  · intro above s hs
    have hm : pairing R s ≤ maxAlternative R := by
      cases s with
      | ab_cd => exact (hs rfl).elim
      | ac_bd => exact le_max_left _ _
      | ad_bc => exact le_max_right _ _
    have hbound := mul_le_mul_of_nonneg_left
      (sub_le_sub_right hm (pairing R .ab_cd)) hg
    change 0 < h + gamma flavor * (pairing R .ab_cd - pairing R s)
    linarith only [above, hbound]
  · intro below
    by_cases hmax : pairing R .ac_bd ≤ pairing R .ad_bc
    · refine ⟨.ad_bc, by decide, ?_⟩
      change h + gamma flavor * (pairing R .ab_cd - pairing R .ad_bc) < 0
      rw [show maxAlternative R = pairing R .ad_bc from max_eq_right hmax] at below
      linarith only [below]
    · refine ⟨.ac_bd, by decide, ?_⟩
      change h + gamma flavor * (pairing R .ab_cd - pairing R .ac_bd) < 0
      rw [show maxAlternative R = pairing R .ac_bd from max_eq_left (le_of_not_ge hmax)] at below
      linarith only [below]

/-- A normalized quadratic contrast transfers its strict limiting sign. -/
theorem eventual_contrast_sign (g : ℝ → ℝ) (scale limit : ℝ) (hscale : 0 < scale)
    (hlimit : Tendsto (fun d => g d / (scale * d^2)) towardZero (nhds limit)) :
    (0 < limit → ∀ᶠ d in towardZero, 0 < g d) ∧
      (limit < 0 → ∀ᶠ d in towardZero, g d < 0) := by
  have hd : ∀ᶠ d in towardZero, 0 < d := self_mem_nhdsWithin
  constructor
  · intro hp
    filter_upwards [hd, (tendsto_order.mp hlimit).1 0 hp] with d hd hg
    exact (div_pos_iff_of_pos_right (mul_pos hscale (by positivity))).mp hg
  · intro hn
    filter_upwards [hd, (tendsto_order.mp hlimit).2 0 hn] with d hd hg
    by_contra! hp
    exact (not_lt_of_ge (div_nonneg hp (mul_nonneg hscale.le (sq_nonneg d)))) hg

/-- The separator's scaled signal lies between its two bias thresholds. -/
theorem separator_thresholds (e : ℝ) (he₁ : 5/2 < e) (he₂ : e < 3) :
    gamma .classes * (1 / e^4) < 1/2500 ∧ 1/2500 < gamma .exclusion * (1 / e^4) := by
  have he : 0 < e := by linarith
  have hlo := pow_lt_pow_left₀ he₁ (by positivity : (0 : ℝ) ≤ 5/2) (by decide : 4 ≠ 0)
  have hhi := pow_lt_pow_left₀ he₂ he.le (by decide : 4 ≠ 0)
  constructor
  · have hdiv : (1 : ℝ) / e^4 ≤ 1 / (5/2)^4 := by
      exact one_div_le_one_div_of_le (by positivity) hlo.le
    norm_num [gamma] at hdiv ⊢
    nlinarith
  · have hdiv : (1 : ℝ) / (3:ℝ)^4 ≤ 1 / e^4 := by
      exact one_div_le_one_div_of_le (by positivity) hhi.le
    norm_num [gamma] at hdiv ⊢
    nlinarith


end AnchorThresholdChallenge
