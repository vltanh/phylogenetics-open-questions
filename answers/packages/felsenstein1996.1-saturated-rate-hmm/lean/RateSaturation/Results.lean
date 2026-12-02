module

public import RateSaturation.Defs

@[expose] public section

open RateSaturation

namespace RateSaturation

-- BEGIN TARGET STATEMENTS

/-- Theorem 1. Forward likelihood equals the sum over all hidden paths. -/
theorem forward_eq_paths {H : Type} [Fintype H] [DecidableEq H] {n : ℕ}
    (frequency : H → ℝ) (persistence : ℝ) (emission : Fin (n + 1) → H → ℝ) :
    forwardLikelihood frequency persistence emission =
      pathLikelihood frequency persistence emission := by
  sorry

/-- The basic rate-link properties preceding Theorem 1. -/
theorem rate_link_bounds (link : Link) (gamma : ℝ) (positive : 0 < gamma) :
    boundedRate link gamma 0 = 0 ∧ HasDerivAt (boundedRate link gamma) 1 0 ∧
    StrictMonoOn (boundedRate link gamma) (Set.Ici 0) ∧
    Filter.Tendsto (boundedRate link gamma) Filter.atTop (nhds (1 / gamma)) ∧
    (∀ x, 0 ≤ x → boundedRate link 0 x = x) := by
  sorry

/-- Theorem 1. The effective rate contrast decreases between the two stated limits. -/
theorem rate_compression (link : Link) (gamma p q : ℝ)
    (cap : 0 < gamma) (lower : 0 < p) (distinct : p < q) :
    StrictAntiOn (rateRatio link gamma p q) (Set.Ioi 0) ∧
    Filter.Tendsto (rateRatio link gamma p q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (q / p)) ∧
    Filter.Tendsto (rateRatio link gamma p q) Filter.atTop (nhds 1) := by
  sorry

/-- Equation (JC). The tree mismatch transformation is inverted by its logarithm. -/
theorem mismatch_inverse (distance rate : ℝ) (calibrated : 0 < distance) :
    fromMismatch distance (mismatch distance rate) = rate := by
  sorry

/-- Theorem 2. Explicit inversion of the three-observation phase law. -/
theorem phase_inversion (link : Link) (m : Model) (valid : m.valid)
    (distance phase : ℝ) (calibrated : 0 < distance) (positive : 0 < phase)
    (period : ℕ) (nonzero : 0 < period) :
    decodePhase (moments (phaseLaw link m distance phase period)) period distance =
      (m.highMass, m.persistence, boundedRate link m.gamma (phase * m.slow),
        boundedRate link m.gamma (phase * m.fast)) := by
  sorry

/-- Theorem 2. Two multipliers determine the rational cap. -/
theorem rational_cap_recovery (p q r gamma : ℝ)
    (positive : 0 < p) (distinct : p < q) (rate : 0 < r) (cap : 0 ≤ gamma) :
    rationalCap p q (boundedRate .rational gamma (p * r))
      (boundedRate .rational gamma (q * r)) = gamma := by
  sorry

/-- Theorem 2. For the exponential link, the fast class determines gamma through its contrast. -/
theorem exponential_cap_recovery (p q r gamma : ℝ)
    (positive : 0 < p) (distinct : p < q) (rate : 0 < r) (cap : 0 ≤ gamma) :
    (gamma = 0 ↔ rateRatio .exponential gamma p q r = q / p) ∧
    (0 < gamma →
      (∃! z : ℝ, 0 < z ∧ rateRatio .exponential 1 p q z = rateRatio .exponential gamma p q r) ∧
      (1 - Real.exp (-p * (gamma * r))) / boundedRate .exponential gamma (p * r) = gamma) := by
  sorry

/-- Theorem 2. Two same-phase triple laws determine all five parameters. -/
theorem two_phase_recovery (link : Link) (m₁ m₂ : Model)
    (valid₁ : m₁.valid) (valid₂ : m₂.valid)
    (distance p q : ℝ) (calibrated : 0 < distance) (positive : 0 < p) (distinct : p < q)
    (period : ℕ) (nonzero : 0 < period)
    (pLaw : phaseLaw link m₁ distance p period = phaseLaw link m₂ distance p period)
    (qLaw : phaseLaw link m₁ distance q period = phaseLaw link m₂ distance q period) :
    m₁ = m₂ := by
  sorry

/-- Theorem 2. One multiplier leaves a continuum of equivalent cap parameters. -/
theorem constant_design_ambiguity (link : Link) (m : Model) (valid : m.valid)
    (distance p gamma : ℝ) (calibrated : 0 < distance) (positive : 0 < p)
    (cap : 0 ≤ gamma) (below : gamma * boundedRate link m.gamma (p * m.fast) < 1) :
    ∃ m' : Model, m'.valid ∧ m'.gamma = gamma ∧ m'.highMass = m.highMass ∧
      m'.persistence = m.persistence ∧
      m'.slow = inverseRegional link p gamma (boundedRate link m.gamma (p * m.slow)) ∧
      m'.fast = inverseRegional link p gamma (boundedRate link m.gamma (p * m.fast)) ∧
      ∀ n : ℕ, constantLaw (n := n) link m' distance p = constantLaw (n := n) link m distance p := by
  sorry

/-- Theorem 2. The finite block also identifies parameters in a periodic design. -/
theorem block_recovery {periodMinusOne : ℕ} (link : Link) (m₁ m₂ : Model)
    (valid₁ : m₁.valid) (valid₂ : m₂.valid) (distance : ℝ) (calibrated : 0 < distance)
    (phases : Fin (periodMinusOne + 1) → ℝ) (positive : ∀ j, 0 < phases j)
    (p q : Fin (periodMinusOne + 1)) (distinct : phases p < phases q)
    (law : blockLaw link m₁ distance phases = blockLaw link m₂ distance phases) :
    m₁ = m₂ := by
  sorry

/-- The scale identity following Theorem 2. -/
theorem calibration_scaling (link : Link) (distance gamma x : ℝ)
    (nonzero : 0 < distance) :
    distance * boundedRate link gamma x = boundedRate link (gamma / distance) (distance * x) := by
  sorry

/-- Theorem 3. Positive distance from the complete two-rate product family. -/
theorem positive_distance_from_product {periodMinusOne : ℕ} (link : Link) (m : Model)
    (valid : m.valid) (saturated : 0 < m.gamma) (distance : ℝ) (calibrated : 0 < distance)
    (phases : Fin (periodMinusOne + 1) → ℝ) (positive : ∀ j, 0 < phases j)
    (p q : Fin (periodMinusOne + 1)) (distinct : phases p < phases q) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ m' : Model, m'.valid → m'.gamma = 0 →
      epsilon ≤ totalVariation (blockLaw link m distance phases)
        (blockLaw link m' distance phases) := by
  sorry

/-- Expected log likelihood gap for the block in Theorem 3. -/
theorem expected_log_gap {periodMinusOne : ℕ} (link : Link) (m : Model)
    (valid : m.valid) (saturated : 0 < m.gamma) (distance : ℝ) (calibrated : 0 < distance)
    (phases : Fin (periodMinusOne + 1) → ℝ) (positive : ∀ j, 0 < phases j)
    (p q : Fin (periodMinusOne + 1)) (distinct : phases p < phases q) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ m' : Model, m'.valid → m'.gamma = 0 →
      expectedLog (blockLaw link m distance phases) (blockLaw link m distance phases) ≥
        expectedLog (blockLaw link m distance phases) (blockLaw link m' distance phases) + epsilon := by
  sorry

/-- Theorem 3. Two positive rates distinguish the two bounded links at a 2-to-1 design. -/
theorem distinct_bounded_links {periodMinusOne : ℕ} (rationalModel exponentialModel : Model)
    (rValid : rationalModel.valid) (eValid : exponentialModel.valid)
    (twoPositive : 0 < rationalModel.slow) (distance : ℝ) (calibrated : 0 < distance)
    (phases : Fin (periodMinusOne + 1) → ℝ) (positive : ∀ j, 0 < phases j)
    (p q : Fin (periodMinusOne + 1)) (doubled : phases q = 2 * phases p)
    (law : blockLaw .rational rationalModel distance phases =
      blockLaw .exponential exponentialModel distance phases) :
    rationalModel.gamma = 0 ∧ exponentialModel.gamma = 0 := by
  sorry

-- END TARGET STATEMENTS

end RateSaturation
