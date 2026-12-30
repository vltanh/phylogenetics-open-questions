module

public import QuartetKmer.Boundary

@[expose] public section
namespace QuartetKmer

section

open Finset

theorem nonsingular_certificate :
    jac12.det ≠ 0 ∧ jac14.det ≠ 0 := by
  exact ⟨QuartetKmer.det12_ne_zero, QuartetKmer.det14_ne_zero⟩

theorem inward_certificate :
    Matrix.mulVec jac12 inward12 = observationDirection ∧
    Matrix.mulVec jac14 inward14 = observationDirection ∧
    0 < inward12 4 ∧ 0 < inward14 4 := by
  exact ⟨QuartetKmer.inward12_certificate, QuartetKmer.inward14_certificate,
    by norm_num [inward12], by norm_num [inward14]⟩

theorem population_ratio_derivative (k : ℕ) (hk : 2 ≤ k) :
    HasDerivAt (populationRatio k) (((k : ℝ)-1)/3) 0 := by
  exact QuartetKmer.populationRatio_hasDerivAt hk

theorem quotient_injectivity (w : E) (ha : 0 < quotientA w)
    (hd : 0 < quotientB w - quotientA w) :
    Function.Injective (normal12 w) ∧ Function.Injective (normal14 w) := by
  exact ⟨QuartetKmer.normal12_injective w (ne_of_gt hd),
    QuartetKmer.normal14_injective w (ne_of_gt ha)⟩

theorem quotient_inward_coordinate (w : E) (ha : quotientA w ≠ 0)
    (z : E) (hz : normal14 w z = normalInward) :
    z 4 = (quotientB w - quotientA w) / quotientA w := by
  exact QuartetKmer.normal14_inward_coordinate w ha z hz

theorem small_fidelity_ordering {w : ℝ → ℝ} {d : ℝ}
    (hw : HasDerivAt w d 0) (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧
      w (3*ε^2) + w (8*ε^2) < w (2*ε^2) + w (12*ε^2) ∧
      w (4*ε^2) + w (6*ε^2) < w (3*ε^2) + w (8*ε^2) := by
  exact QuartetKmer.exists_fidelity_below_of_deriv_pos hw hd η hη

theorem rational_derivatives :
    HasStrictFDerivAt chart12 (Matrix.toLin' jac12).toContinuousLinearMap star ∧
    HasStrictFDerivAt chart14 (Matrix.toLin' jac14).toContinuousLinearMap star := by
  exact ⟨chart12_hasStrictFDerivAt, chart14_hasStrictFDerivAt⟩

theorem two_mer_charts :
    merChart12 2 = chart12 ∧ merChart14 2 = chart14 ∧
    merNormalizedDistance 2 = normalizedDistance := by
  constructor
  · ext p i
    exact merSignal_two _ _
  constructor
  · ext p i
    exact merSignal_two _ _
  · ext p i
    norm_num [merNormalizedDistance, normalizedDistance]

end

end QuartetKmer
