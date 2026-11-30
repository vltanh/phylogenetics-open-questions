import InheritanceMoments.ExtendedDefs
import InheritanceMoments.Moments

noncomputable section

open MeasureTheory

namespace InheritanceMoments

/-- The full continuous genealogy integral admits the same moment reduction.
Joint integrability is explicit, so the use of Fubini is not hidden. -/
theorem genealogyAverage_eq {G : Type*} [MeasurableSpace G] (μ : Law)
    (ρ : Measure G) [SFinite ρ] (left right : G → ℕ) (coefficient : G → ℝ)
    (hi : Integrable (Function.uncurry (genealogyDensity left right coefficient))
      ((μ : Measure unitInterval).prod ρ)) :
    genealogyAverage μ ρ left right coefficient =
      ∫ g, coefficient g * mixedMoment μ (left g) (right g) ∂ρ := by
  unfold genealogyAverage genealogyLikelihood
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => by
    simp only [genealogyDensity, mixedMoment, mul_assoc, integral_const_mul]

theorem genealogyAverage_eq_of_sameMoments {G : Type*} [MeasurableSpace G]
    {μ ν : Law} {n : ℕ} (h : SameMoments μ ν n) (ρ : Measure G) [SFinite ρ]
    (left right : G → ℕ) (coefficient : G → ℝ)
    (hcap : ∀ g, left g + right g ≤ n)
    (hμ : Integrable (Function.uncurry (genealogyDensity left right coefficient))
      ((μ : Measure unitInterval).prod ρ))
    (hν : Integrable (Function.uncurry (genealogyDensity left right coefficient))
      ((ν : Measure unitInterval).prod ρ)) :
    genealogyAverage μ ρ left right coefficient =
      genealogyAverage ν ρ left right coefficient := by
  rw [genealogyAverage_eq μ ρ left right coefficient hμ,
    genealogyAverage_eq ν ρ left right coefficient hν]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => by
    dsimp only
    rw [mixedMoment_eq_of_sameMoments h _ _ (hcap g)]

end InheritanceMoments
