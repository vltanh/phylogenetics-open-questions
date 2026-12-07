module

public import AnchorThreshold.Defs

set_option autoImplicit false

public noncomputable section

namespace AnchorThresholdChallenge

open AnchorThreshold
open Filter

theorem paired_order (x y z w : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w) :
    x*z+y*w ≤ x*y+z*w ∧ x*w+y*z ≤ x*y+z*w := by
  sorry

theorem relative_threshold (D : ℝ) (_h : 0 ≤ D) :
    gamma .classes * D = (4/15) * (gamma .exclusion * D) := by
  sorry

theorem strict_phase (h μ : ℝ) (T c : Taxon → ℝ) (flavor : Flavor) :
    let R := fun i => terminalFactor μ (T i) (c i)
    let critical := gamma flavor * (maxAlternative R-pairing R .ab_cd)
    (h > critical → (∀ s, s ≠ .ab_cd → 0 < leading flavor h μ T c s)) ∧
      (h < critical → (∃ s, s ≠ .ab_cd ∧ leading flavor h μ T c s < 0)) := by
  sorry

theorem eventual_contrast_sign (g : ℝ → ℝ) (scale limit : ℝ) (hscale : 0 < scale)
    (hlimit : Tendsto (fun d => g d / (scale * d^2)) towardZero (nhds limit)) :
    (0 < limit → ∀ᶠ d in towardZero, 0 < g d) ∧
      (limit < 0 → ∀ᶠ d in towardZero, g d < 0) := by
  sorry

theorem separator_thresholds (e : ℝ) (he₁ : 5/2 < e) (he₂ : e < 3) :
    gamma .classes * (1 / e^4) < 1/2500 ∧ 1/2500 < gamma .exclusion * (1 / e^4) := by
  sorry

end AnchorThresholdChallenge
