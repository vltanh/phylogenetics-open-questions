module

public import GrowthMigration.Defs

set_option autoImplicit false

public section

namespace GrowthMigration

universe u

open scoped BigOperators
open MeasureTheory Set
open scoped ENNReal
universe uHistory

variable {History : Type uHistory} [MeasurableSpace History]

theorem integrate_hazard (v g u : ℝ) (_hDelay : 0 ≤ u) :
    (∫ t in (0 : ℝ)..u, hazard v g t) = cumulativeHazard v g u := by
  sorry

theorem inverse_clock (v g e : ℝ) (hRate : 0 < v) (hThreshold : 0 ≤ e)
    (hReach : g < 0 → e < -v / g) :
    0 ≤ inverseClock v g e ∧ cumulativeHazard v g (inverseClock v g e) = e := by
  sorry

theorem clock_exhausted (v g e u : ℝ)
    (hRate : 0 < v) (hSlope : g < 0) (_hDelay : 0 ≤ u) (hBeyond : -v / g ≤ e) :
    cumulativeHazard v g u < e := by
  sorry

theorem gamma_scale_posterior {I : Type u} [Fintype I]
    (counts : I → ℕ) (exposure : I → ℝ) (α β z : ℝ)
    (_hShape : 0 < α) (_hRate : 0 < β) (hScale : 0 < z)
    (_hExposure : ∀ i, 0 ≤ exposure i) :
    gammaKernel α β z * (∏ i, scaleKernel (counts i) (exposure i) z) =
      gammaKernel (α + ((∑ i, counts i : ℕ) : ℝ)) (β + ∑ i, exposure i) z := by
  sorry

theorem refresh_balance (qx qy lx ly : ℝ) (hx : 0 < lx) (hy : 0 < ly) :
    qx * lx * qy * refreshAccept lx ly =
      qy * ly * qx * refreshAccept ly lx := by
  sorry

theorem refresh_acceptance_bound (lx ly M : ℝ) (hx : 0 < lx) (hy : 0 ≤ ly)
    (hxM : lx ≤ M) (hyM : ly ≤ M) : ly / M ≤ refreshAccept lx ly := by
  sorry

theorem geometric_error (error : ℕ → ℝ) (δ : ℝ) (_hδ : 0 < δ) (hδOne : δ ≤ 1)
    (hStart : error 0 ≤ 1)
    (hStep : ∀ n, error (n + 1) ≤ (1 - δ) * error n) :
    ∀ n, error n ≤ (1 - δ) ^ n := by
  sorry

theorem evidence_le_one (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hbounded : ∀ h, weight h ≤ 1) :
    evidence proposal weight ≤ 1 := by
  sorry

theorem posterior_is_probability (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) : IsProbabilityMeasure (posterior proposal weight) := by
  sorry

omit [MeasurableSpace History] in
theorem acceptance_lower_bound (weight : History → ℝ≥0∞) (hbounded : ∀ h, weight h ≤ 1)
    (current candidate : History) :
    weight candidate ≤ acceptance weight current candidate := by
  sorry

theorem step_minorization (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) (current : History) :
    evidence proposal weight • posterior proposal weight ≤ step proposal weight current := by
  sorry

theorem measurable_step (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) :
    Measurable (step proposal weight) := by
  sorry

theorem step_is_probability (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (x : History) : IsProbabilityMeasure (step proposal weight x) := by
  sorry

omit [MeasurableSpace History] in
theorem accepted_flow (weight : History → ℝ≥0∞) (hbounded : ∀ x, weight x ≤ 1)
    (x y : History) : weight x * acceptance weight x y = weight y * acceptance weight y x := by
  sorry

theorem posterior_stationary (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight)
    (hbounded : ∀ h, weight h ≤ 1) : (posterior proposal weight).bind (step proposal weight) =
      posterior proposal weight := by
  sorry

theorem independence_metropolis_tv (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) (initial : Measure History)
    [IsProbabilityMeasure initial] (k : ℕ) :
    tv (after (step proposal weight) k initial) (posterior proposal weight) ≤
      ((1 - evidence proposal weight).toReal)^k := by
  sorry

theorem mixed_refresh_minorization (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hbounded : ∀ x, weight x ≤ 1)
    (hevidence : 0 < evidence proposal weight) (fraction : ℝ≥0∞)
    (localStep : History → Measure History) (x : History) :
    (fraction * evidence proposal weight) • posterior proposal weight ≤
      mixedRefresh proposal weight fraction localStep x := by
  sorry

theorem mixed_refresh_stationary (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) (hbounded : ∀ x, weight x ≤ 1)
    (fraction : ℝ≥0∞) (hfraction : fraction ≤ 1)
    (localStep : History → Measure History) (hlocal : Measurable localStep)
    (hstationary : (posterior proposal weight).bind localStep = posterior proposal weight) :
    (posterior proposal weight).bind (mixedRefresh proposal weight fraction localStep) =
      posterior proposal weight := by
  sorry

theorem mixed_refresh_tv (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) (hbounded : ∀ x, weight x ≤ 1)
    (hevidence : 0 < evidence proposal weight) (fraction : ℝ≥0∞) (hfraction : fraction ≤ 1)
    (localStep : History → Measure History) (hlocal : Measurable localStep)
    (hprob : ∀ x, IsProbabilityMeasure (localStep x))
    (hstationary : (posterior proposal weight).bind localStep = posterior proposal weight)
    (initial : Measure History) [IsProbabilityMeasure initial] (k : ℕ) :
    tv (after (mixedRefresh proposal weight fraction localStep) k initial)
      (posterior proposal weight) ≤ ((1 - fraction * evidence proposal weight).toReal)^k := by
  sorry

end GrowthMigration
