module

public import AnnotationLikelihood.Model

@[expose] public section

namespace AnnotationLikelihood

open MeasureTheory
open scoped BigOperators

universe uF uT uJ uX uY

variable {F : Type uF} {T : Type uT} {J : Type uJ} {X : Type uX} {Y : Type uY}

theorem reversible_branches [Fintype F]
    (π : F → ℝ) (Left Right Total : F → F → ℝ) (u v : F → ℝ)
    (detailed : ∀ a b, π a * Left a b = π b * Left b a)
    (compose : ∀ a b, Total a b = ∑ c, Left a c * Right c b) :
    twoBranches π Left Right u v = pairLikelihood π Total u v := by
  sorry

theorem unchanged_marginals [Fintype F]
    (π : F → ℝ) (P : F → F → ℝ) (u v : F → ℝ)
    (rows : ∀ a, (∑ b, P a b) = 1)
    (stationary : ∀ b, (∑ a, π a * P a b) = π b) :
    pairLikelihood π P u (fun _ => 1) = average π u ∧
      pairLikelihood π P (fun _ => 1) v = average π v := by
  sorry

theorem posterior_sums_to_one [Fintype T] (ξ L : T → ℝ) (hSum : (∑ t, ξ t * L t) ≠ 0) :
    ∑ t, timePosterior ξ L t = 1 := by
  sorry

theorem mixture_factorization [Fintype T] (ξ L k : T → ℝ)
    (seqNull u v : ℝ) (h0 : seqNull ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hSum : (∑ t, ξ t * L t) ≠ 0) :
    mixture ξ L k / (seqNull * u * v) =
      ((∑ t, ξ t * L t) / seqNull) * correction ξ L k u v := by
  sorry

theorem missing_cancels [Fintype T] (ξ L : T → ℝ) (hSum : (∑ t, ξ t * L t) ≠ 0)
    (μ : ℝ) (hμ : μ ≠ 0) :
    correction ξ L (fun _ => μ) μ 1 = 1 ∧
      correction ξ L (fun _ => μ) 1 μ = 1 := by
  sorry

theorem mixed_spectrum [Fintype T] [Fintype J] (ξ L k : T → ℝ)
    (a b : J → ℝ) (decay : T → J → ℝ) (μ ν : ℝ) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hSum : (∑ t, ξ t * L t) ≠ 0)
    (spectral : ∀ t, k t = μ * ν + ∑ j, decay t j * a j * b j) :
    correction ξ L k μ ν = 1 +
      (∑ j, (∑ t, timePosterior ξ L t * decay t j) * a j * b j) / (μ * ν) := by
  sorry

theorem spectral_bound [Fintype J] (m a b : J → ℝ) (bound : ℝ)
    (hb : 0 ≤ bound) (decay_bound : ∀ j, 0 ≤ m j ∧ m j ≤ bound) :
    |∑ j, m j * a j * b j| ≤
      bound * Real.sqrt ((∑ j, a j ^ 2) * (∑ j, b j ^ 2)) := by
  sorry

theorem expected_log_evidence [Fintype X] [Fintype Y]
    (joint : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (nonneg : ∀ x y, 0 ≤ joint x y) (p_pos : ∀ x, 0 < p x) (q_pos : ∀ y, 0 < q y)
    (_p_marginal : ∀ x, (∑ y, joint x y) = p x)
    (q_marginal : ∀ y, (∑ x, joint x y) = q y)
    (psum : (∑ x, p x) = 1) (qsum : (∑ y, q y) = 1) :
    0 ≤ observationInformation joint p q := by
  sorry

theorem reversible_kernel_self_adjoint [Fintype F]
    (π : F → ℝ) (P : F → F → ℝ) (u v : F → ℝ)
    (detailed : ∀ a b, π a * P a b = π b * P b a) :
    pairLikelihood π P u v = pairLikelihood π P v u := by
  sorry

theorem mixed_report_marginals [Fintype T] [Fintype X] [Fintype Y]
    (ξ L : T → ℝ) (reports : T → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hSum : (∑ t, ξ t * L t) ≠ 0)
    (hp : ∀ t x, (∑ y, reports t x y) = p x)
    (hq : ∀ t y, (∑ x, reports t x y) = q y) :
    (∀ x, (∑ y, mixedReports ξ L reports x y) = p x) ∧
    (∀ y, (∑ x, mixedReports ξ L reports x y) = q y) := by
  sorry

theorem predictive_reports_sum_to_one [Fintype T] [Fintype X] [Fintype Y]
    (ξ L : T → ℝ) (reports : T → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) (x : X)
    (hSum : (∑ t, ξ t * L t) ≠ 0) (hx : p x ≠ 0)
    (hp : ∀ t x, (∑ y, reports t x y) = p x)
    (hq : ∀ t y, (∑ x, reports t x y) = q y) :
    (∑ y, mixedReports ξ L reports x y / p x) = 1 := by
  sorry

theorem mixed_expected_log_evidence [Fintype T] [Fintype X] [Fintype Y]
    (ξ L : T → ℝ) (reports : T → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hSum : 0 < ∑ t, ξ t * L t) (hξ : ∀ t, 0 ≤ ξ t) (hL : ∀ t, 0 ≤ L t)
    (hR : ∀ t x y, 0 ≤ reports t x y)
    (hp : ∀ t x, (∑ y, reports t x y) = p x)
    (hq : ∀ t y, (∑ x, reports t x y) = q y)
    (hP : ∀ x, 0 < p x) (hQ : ∀ y, 0 < q y)
    (psum : (∑ x, p x) = 1) (qsum : (∑ y, q y) = 1) :
    0 ≤ observationInformation (mixedReports ξ L reports) p q := by
  sorry

theorem bayes_factor_calibration [Fintype X] (alternative null : X → ℝ)
    (hAC : ∀ x, null x = 0 → alternative x = 0) (hA : ∑ x, alternative x = 1) :
    (∑ x, null x * (alternative x / null x)) = 1 := by
  sorry

theorem integrated_posterior_sums_to_one [MeasurableSpace T]
    (ξ : Measure T) (L : T → ℝ) (hSum : (∫ t, L t ∂ξ) ≠ 0) :
    (∫ t, integratedPosterior ξ L t ∂ξ) = 1 := by
  sorry

theorem integrated_mixture_factorization [MeasurableSpace T]
    (ξ : Measure T) (L k : T → ℝ)
    (seqNull u v : ℝ) (h0 : seqNull ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hSum : (∫ t, L t ∂ξ) ≠ 0) :
    integratedMixture ξ L k / (seqNull * u * v) =
      ((∫ t, L t ∂ξ) / seqNull) * integratedCorrection ξ L k u v := by
  sorry

theorem integrated_missing_cancels [MeasurableSpace T]
    (ξ : Measure T) (L : T → ℝ) (hSum : (∫ t, L t ∂ξ) ≠ 0)
    (μ : ℝ) (hμ : μ ≠ 0) :
    integratedCorrection ξ L (fun _ => μ) μ 1 = 1 ∧
      integratedCorrection ξ L (fun _ => μ) 1 μ = 1 := by
  sorry

theorem integrated_mixed_spectrum [MeasurableSpace T] [Fintype J]
    (ξ : Measure T) (L k : T → ℝ)
    (a b : J → ℝ) (decay : T → J → ℝ) (μ ν : ℝ) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hSum : (∫ t, L t ∂ξ) ≠ 0)
    (hL : Integrable L ξ)
    (hD : ∀ j, Integrable (fun t => L t * decay t j) ξ)
    (spectral : ∀ t, k t = μ * ν + ∑ j, decay t j * a j * b j) :
    integratedCorrection ξ L k μ ν = 1 +
      (∑ j, (∫ t, integratedPosterior ξ L t * decay t j ∂ξ) * a j * b j) / (μ * ν) := by
  sorry

end AnnotationLikelihood
