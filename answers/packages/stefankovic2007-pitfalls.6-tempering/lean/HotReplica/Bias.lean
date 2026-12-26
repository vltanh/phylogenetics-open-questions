module
public import HotReplica.Warm
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HotReplica
open MeasureTheory Set
open scoped Classical

theorem bias {X : Type*} [MeasurableSpace X] (π μ ρ : Measure X)
    [IsProbabilityMeasure π] [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (f : X → ℝ) (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1)
    {M : ℝ} (pos : 0 ≤ M) (warm : μ ≤ ENNReal.ofReal M • π)
    (part : μ.real univ ≤ 1) (bad : ρ.real univ ≤ 1/8)
    (small : M * (∫ x, (f x)^2 ∂π) ≤ 1/64) :
    |∫ x, f x ∂(μ + ρ)| ≤ 1/4 := by
  have int (ν : Measure X) [IsFiniteMeasure ν] : Integrable f ν :=
    Integrable.of_bound mf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa using hf x)
  have sq (ν : Measure X) [IsFiniteMeasure ν] : Integrable (fun x => (f x)^2) ν := by
    apply Integrable.of_bound (by fun_prop) 1
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (f x), hf x, abs_nonneg (f x)]
  have good : (∫ x, (f x)^2 ∂μ) ≤ 1/64 := by
    apply le_trans (integral_mono_measure warm (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
      ((sq π).smul_measure ENNReal.ofReal_ne_top))
    rw [integral_smul_measure, ENNReal.toReal_ofReal pos, smul_eq_mul]
    exact small
  have a : |∫ x, f x ∂μ| ≤ 1/8 := by
    apply (abs_integral_le_integral_abs).trans
    have ub : (∫ x, |f x| ∂μ) ≤ ∫ x, 1/16 + 4*(f x)^2 ∂μ := by
      apply integral_mono (int μ).abs ((integrable_const _).add ((sq μ).const_mul _))
      intro x
      change |f x| ≤ 1/16 + 4*(f x)^2
      nlinarith [sq_nonneg (|f x| - (1/8 : ℝ)), sq_abs (f x)]
    rw [integral_add (integrable_const _) ((sq μ).const_mul _), integral_const, integral_const_mul,
      smul_eq_mul] at ub
    linarith
  have c : |∫ x, f x ∂ρ| ≤ 1/8 := by
    apply abs_integral_le_integral_abs.trans
    have le := integral_mono (int ρ).abs (integrable_const 1) hf
    rw [integral_const, smul_eq_mul, mul_one] at le
    exact le.trans bad
  rw [integral_add_measure (int μ) (int ρ)]
  exact (abs_add_le _ _).trans (by linarith)

end HotReplica
