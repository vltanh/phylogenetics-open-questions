module

public import AnnotationLikelihood.Model

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace AnnotationLikelihood

universe uF uT uJ uX uY

variable {F : Type uF} {T : Type uT} {J : Type uJ} {X : Type uX} {Y : Type uY}

private theorem integrated_posterior_mul [MeasurableSpace T]
    (ξ : Measure T) (L k : T → ℝ) :
    (∫ t, integratedPosterior ξ L t * k t ∂ξ) =
      integratedMixture ξ L k / (∫ t, L t ∂ξ) := by
  rw [integratedMixture, ← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by unfold integratedPosterior; ring)

theorem integrated_posterior_sums_to_one [MeasurableSpace T]
    (ξ : Measure T) (L : T → ℝ) (hSum : (∫ t, L t ∂ξ) ≠ 0) :
    (∫ t, integratedPosterior ξ L t ∂ξ) = 1 := by
  change (∫ t, L t / (∫ s, L s ∂ξ) ∂ξ) = 1
  rw [integral_div, div_self hSum]

theorem integrated_mixture_factorization [MeasurableSpace T]
    (ξ : Measure T) (L k : T → ℝ)
    (seqNull u v : ℝ) (h0 : seqNull ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hSum : (∫ t, L t ∂ξ) ≠ 0) :
    integratedMixture ξ L k / (seqNull * u * v) =
      ((∫ t, L t ∂ξ) / seqNull) * integratedCorrection ξ L k u v := by
  rw [integratedCorrection, integrated_posterior_mul]
  field_simp

theorem integrated_missing_cancels [MeasurableSpace T]
    (ξ : Measure T) (L : T → ℝ) (hSum : (∫ t, L t ∂ξ) ≠ 0)
    (μ : ℝ) (hμ : μ ≠ 0) :
    integratedCorrection ξ L (fun _ => μ) μ 1 = 1 ∧
      integratedCorrection ξ L (fun _ => μ) 1 μ = 1 := by
  simp [integratedCorrection, integral_mul_const, integrated_posterior_sums_to_one ξ L hSum, hμ]

theorem integrated_mixed_spectrum [MeasurableSpace T] [Fintype J]
    (ξ : Measure T) (L k : T → ℝ)
    (a b : J → ℝ) (decay : T → J → ℝ) (μ ν : ℝ) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hSum : (∫ t, L t ∂ξ) ≠ 0)
    (hL : Integrable L ξ)
    (hD : ∀ j, Integrable (fun t => L t * decay t j) ξ)
    (spectral : ∀ t, k t = μ * ν + ∑ j, decay t j * a j * b j) :
    integratedCorrection ξ L k μ ν = 1 +
      (∑ j, (∫ t, integratedPosterior ξ L t * decay t j ∂ξ) * a j * b j) / (μ * ν) := by
  let P := integratedPosterior ξ L
  have hP : Integrable P ξ := hL.div_const _
  have hDj (j : J) : Integrable (fun t => P t * decay t j) ξ := by
    convert (hD j).div_const (∫ t, L t ∂ξ) using 1
    ext t
    dsimp [P, integratedPosterior]
    ring
  let term (j : J) (t : T) := P t * decay t j * a j * b j
  have hterm (j : J) : Integrable (term j) ξ := ((hDj j).mul_const _).mul_const _
  have h : (∫ t, P t * k t ∂ξ) = μ * ν +
      ∑ j, (∫ t, P t * decay t j ∂ξ) * a j * b j := by
    calc
      _ = ∫ t, P t * (μ * ν) + ∑ j, term j t ∂ξ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => by
          change P t * k t = P t * (μ * ν) + ∑ j, term j t
          rw [spectral, mul_add, mul_sum]
          congr 1
          exact sum_congr rfl fun j _ => by dsimp [term]; ring)
      _ = (∫ t, P t * (μ * ν) ∂ξ) + ∫ t, ∑ j, term j t ∂ξ :=
        integral_add (hP.mul_const _) (integrable_finsetSum _ (fun j _ => hterm j))
      _ = _ := by
        rw [integral_mul_const, integrated_posterior_sums_to_one ξ L hSum, one_mul,
          integral_finsetSum _ (fun j _ => hterm j)]
        simp [term, integral_mul_const]
  unfold integratedCorrection
  change (∫ t, P t * k t ∂ξ) / (μ * ν) = _
  rw [h, add_div, div_self (mul_ne_zero hμ hν)]

end AnnotationLikelihood
