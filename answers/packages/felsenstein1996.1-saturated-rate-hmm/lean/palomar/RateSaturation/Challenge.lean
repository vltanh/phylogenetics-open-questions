module

public import RateSaturation.Defs

public section

namespace RateSaturation

open scoped BigOperators

theorem forward_eq_paths {H : Type} [Fintype H] [DecidableEq H] {n : ℕ}
    (frequency : H → ℝ) (persistence : ℝ) (emission : Fin (n + 1) → H → ℝ) :
    forwardLikelihood frequency persistence emission =
      pathLikelihood frequency persistence emission := by
  sorry

theorem rate_link_bounds (link : Link) (gamma : ℝ) (positive : 0 < gamma) :
    boundedRate link gamma 0 = 0 ∧ HasDerivAt (boundedRate link gamma) 1 0 ∧
    StrictMonoOn (boundedRate link gamma) (Set.Ici 0) ∧
    Filter.Tendsto (boundedRate link gamma) Filter.atTop (nhds (1 / gamma)) ∧
    (∀ x, 0 ≤ x → boundedRate link 0 x = x) := by
  sorry

theorem rate_contrast_at_infinity (link : Link) (gamma p q : ℝ)
    (cap : 0 < gamma) (hp : 0 < p) (hq : 0 < q) :
    Filter.Tendsto (rateRatio link gamma p q) Filter.atTop (nhds 1) := by
  sorry

theorem rate_contrast_below_product (link : Link) (gamma p q r : ℝ)
    (cap : 0 < gamma) (hp : 0 < p) (hOrder : p < q) (hr : 0 < r) :
    rateRatio link gamma p q r < q / p := by
  sorry

theorem mismatch_inverse (distance rate : ℝ) (calibrated : 0 < distance) :
    fromMismatch distance (mismatch distance rate) = rate := by
  sorry

theorem rational_doubled (gamma x : ℝ) (cap : 0 ≤ gamma) (hx : 0 ≤ x) :
    boundedRate .rational gamma (2 * x) =
      2 * boundedRate .rational gamma x / (1 + gamma * boundedRate .rational gamma x) := by
  sorry

theorem exponential_doubled (gamma x : ℝ) :
    boundedRate .exponential gamma (2 * x) =
      2 * boundedRate .exponential gamma x - gamma * (boundedRate .exponential gamma x)^2 := by
  sorry

theorem doubled_links_identify_boundary (gammaR gammaE a b : ℝ)
    (hR : 0 ≤ gammaR) (ha : 0 < a) (hab : a < b)
    (hA : 2 * a / (1 + gammaR * a) = 2 * a - gammaE * a^2)
    (hB : 2 * b / (1 + gammaR * b) = 2 * b - gammaE * b^2) :
    gammaR = 0 ∧ gammaE = 0 := by
  sorry

theorem phase_moment_identities (link : Link) (m : Model) (distance phase : ℝ)
    (period : ℕ) :
    let theta := m.persistence ^ period
    let u0 := mismatch distance (boundedRate link m.gamma (phase * m.slow))
    let u1 := mismatch distance (boundedRate link m.gamma (phase * m.fast))
    moments (phaseLaw link m distance phase period) =
      ⟨u0 + m.highMass * (u1 - u0), m.highMass * (1 - m.highMass) * (u1 - u0)^2 * theta,
        m.highMass * (1 - m.highMass) * (u1 - u0)^2 * theta^2,
        m.highMass * (1 - m.highMass) * (1 - 2 * m.highMass) * (u1 - u0)^3 * theta^2⟩ := by
  sorry

theorem phase_inversion (link : Link) (m : Model) (valid : m.valid)
    (distance phase : ℝ) (calibrated : 0 < distance) (positive : 0 < phase)
    (period : ℕ) (nonzero : 0 < period) :
    decodePhase (moments (phaseLaw link m distance phase period)) period distance =
      (m.highMass, m.persistence, boundedRate link m.gamma (phase * m.slow),
        boundedRate link m.gamma (phase * m.fast)) := by
  sorry

theorem rational_cap_recovery (p q r gamma : ℝ)
    (positive : 0 < p) (distinct : p < q) (rate : 0 < r) (cap : 0 ≤ gamma) :
    rationalCap p q (boundedRate .rational gamma (p * r))
      (boundedRate .rational gamma (q * r)) = gamma := by
  sorry

theorem rational_two_phase_recovery (m₁ m₂ : Model)
    (valid₁ : m₁.valid) (valid₂ : m₂.valid)
    (distance p q : ℝ) (calibrated : 0 < distance) (positive : 0 < p) (distinct : p < q)
    (period : ℕ) (nonzero : 0 < period)
    (pLaw : phaseLaw .rational m₁ distance p period = phaseLaw .rational m₂ distance p period)
    (qLaw : phaseLaw .rational m₁ distance q period = phaseLaw .rational m₂ distance q period) :
    m₁ = m₂ := by
  sorry

theorem rational_product_separation (m productModel : Model)
    (hm : m.valid) (hp : productModel.valid) (cap : 0 < m.gamma) (product : productModel.gamma = 0)
    (distance p q : ℝ) (calibrated : 0 < distance) (positive : 0 < p) (distinct : p < q)
    (period : ℕ) (nonzero : 0 < period)
    (pLaw : phaseLaw .rational m distance p period = phaseLaw .rational productModel distance p period) :
    phaseLaw .rational m distance q period ≠ phaseLaw .rational productModel distance q period := by
  sorry

theorem constant_design_ambiguity (link : Link) (m : Model) (valid : m.valid)
    (distance p gamma : ℝ) (calibrated : 0 < distance) (positive : 0 < p)
    (cap : 0 ≤ gamma) (below : gamma * boundedRate link m.gamma (p * m.fast) < 1) :
    ∃ m' : Model, m'.valid ∧ m'.gamma = gamma ∧ m'.highMass = m.highMass ∧
      m'.persistence = m.persistence ∧
      m'.slow = inverseRegional link p gamma (boundedRate link m.gamma (p * m.slow)) ∧
      m'.fast = inverseRegional link p gamma (boundedRate link m.gamma (p * m.fast)) ∧
      ∀ n : ℕ, constantLaw (n := n) link m' distance p = constantLaw (n := n) link m distance p := by
  sorry

theorem calibration_scaling (link : Link) (distance gamma x : ℝ)
    (nonzero : 0 < distance) :
    distance * boundedRate link gamma x = boundedRate link (gamma / distance) (distance * x) := by
  sorry

theorem doubled_phase_links_identify_product (rModel eModel : Model)
    (rValid : rModel.valid) (eValid : eModel.valid) (twoPositive : 0 < rModel.slow)
    (distance p : ℝ) (calibrated : 0 < distance) (positive : 0 < p)
    (period : ℕ) (nonzero : 0 < period)
    (pLaw : phaseLaw .rational rModel distance p period = phaseLaw .exponential eModel distance p period)
    (qLaw : phaseLaw .rational rModel distance (2 * p) period =
      phaseLaw .exponential eModel distance (2 * p) period) :
    rModel.gamma = 0 ∧ eModel.gamma = 0 := by
  sorry

end RateSaturation
