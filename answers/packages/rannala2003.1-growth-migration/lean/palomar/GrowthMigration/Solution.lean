import GrowthMigration.Core

open scoped BigOperators
open GrowthMigration

namespace GrowthMigrationChallenge

/-- The exponential group hazard under constant lineage occupancy. -/
theorem integrate_hazard (v g u : ℝ) (hDelay : 0 ≤ u) :
    (∫ t in (0 : ℝ)..u, hazard v g t) = cumulativeHazard v g u := by
  apply GrowthMigration.integrate_hazard <;> assumption

/-- The explicit delay is a nonnegative inverse for all reachable thresholds. -/
theorem inverse_clock (v g e : ℝ) (hRate : 0 < v) (hThreshold : 0 ≤ e)
    (hReach : g < 0 → e < -v / g) :
    0 ≤ inverseClock v g e ∧ cumulativeHazard v g (inverseClock v g e) = e := by
  apply GrowthMigration.inverse_clock <;> assumption

/-- A decaying hazard can run out of cumulative mass before the next event. -/
theorem clock_exhausted (v g e u : ℝ)
    (hRate : 0 < v) (hSlope : g < 0) (hDelay : 0 ≤ u) (hBeyond : -v / g ≤ e) :
    cumulativeHazard v g u < e := by
  apply GrowthMigration.clock_exhausted <;> assumption

/-- Multiplying history kernels across loci adds event counts and exposure times. -/
theorem gamma_scale_posterior {I : Type*} [Fintype I]
    (counts : I → ℕ) (exposure : I → ℝ) (α β z : ℝ)
    (hShape : 0 < α) (hRate : 0 < β) (hScale : 0 < z)
    (hExposure : ∀ i, 0 ≤ exposure i) :
    gammaKernel α β z * (∏ i, scaleKernel (counts i) (exposure i) z) =
      gammaKernel (α + ((∑ i, counts i : ℕ) : ℝ)) (β + ∑ i, exposure i) z := by
  apply GrowthMigration.gamma_scale_posterior <;> assumption

/-- A prior independence proposal cancels its prior factors in detailed balance. -/
theorem refresh_balance (qx qy lx ly : ℝ) (hx : 0 < lx) (hy : 0 < ly) :
    qx * lx * qy * refreshAccept lx ly =
      qy * ly * qx * refreshAccept ly lx := by
  apply GrowthMigration.refresh_balance <;> assumption

/-- The acceptance factor dominates the likelihood divided by its upper bound. -/
theorem refresh_acceptance_bound (lx ly M : ℝ) (hx : 0 < lx) (hy : 0 ≤ ly)
    (hxM : lx ≤ M) (hyM : ly ≤ M) :
    ly / M ≤ refreshAccept lx ly := by
  apply GrowthMigration.refresh_acceptance_bound <;> assumption

/-- A one-step contraction gives the geometric bound used for the residual mixture. -/
theorem geometric_error (error : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδOne : δ ≤ 1)
    (hStart : error 0 ≤ 1)
    (hStep : ∀ n, error (n + 1) ≤ (1 - δ) * error n) :
    ∀ n, error n ≤ (1 - δ) ^ n := by
  apply GrowthMigration.geometric_error <;> assumption

end GrowthMigrationChallenge
