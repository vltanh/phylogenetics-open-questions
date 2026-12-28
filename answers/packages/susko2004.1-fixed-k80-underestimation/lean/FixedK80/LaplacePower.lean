import FixedK80.Laplace
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace FixedK80

/-- The power moment bound for the Laplace transform of an arbitrary rate law.
The proof verifies both integrability hypotheses of Jensen's inequality. -/
theorem probabilityLaplace_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ)
    {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) :
    (probabilityLaplace M 1 t) ^ a ≤ probabilityLaplace M a t := by
  have he : (fun ω => (Real.exp (-1 * t * M.rate ω)) ^ a) =
      (fun ω => Real.exp (-a * t * M.rate ω)) := by
    funext ω
    rw [← Real.exp_mul]
    congr 1
    ring
  have hgi : Integrable ((fun y : ℝ => y ^ a) ∘
      (fun ω => Real.exp (-1 * t * M.rate ω))) μ := by
    change Integrable (fun ω => (Real.exp (-1 * t * M.rate ω)) ^ a) μ
    rw [he]
    exact probability_laplace_integrable M (by linarith) ht
  have h := (convexOn_rpow ha).map_integral_le
    (Real.continuous_rpow_const (by linarith : 0 ≤ a)).continuousOn
    isClosed_Ici
    (Filter.Eventually.of_forall (fun ω => (Real.exp_pos (-1 * t * M.rate ω)).le))
    (probability_laplace_integrable M (a := 1) (by norm_num) ht) hgi
  change (∫ ω, Real.exp (-1 * t * M.rate ω) ∂μ) ^ a ≤
    ∫ ω, (Real.exp (-1 * t * M.rate ω)) ^ a ∂μ at h
  rw [he] at h
  exact h

end FixedK80
