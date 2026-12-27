module
public import YuleFit.StrictInverseOrder
@[expose] public noncomputable section
namespace YuleFit
open Matrix

/-- Inverting the projected information gives the moment estimator's sandwich covariance. -/
lemma projected_information_inverse (Sigma J : Mat) (hSigma : IsUnit Sigma) (hJ : IsUnit J) :
    (J.transpose*Sigma⁻¹*J)⁻¹=J⁻¹*Sigma*(J⁻¹).transpose := by
  have detJ : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have detSigma : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  apply Matrix.inv_eq_right_inv
  rw [Matrix.transpose_nonsing_inv]
  have first : J*J⁻¹=1 := Matrix.mul_nonsing_inv J detJ
  have second : Sigma⁻¹*Sigma=1 := Matrix.nonsing_inv_mul Sigma detSigma
  have third : J.transpose*(J.transpose)⁻¹=1 := Matrix.mul_nonsing_inv _
    (by simpa only [Matrix.det_transpose] using detJ)
  calc
    (J.transpose*Sigma⁻¹*J)*(J⁻¹*Sigma*(J.transpose)⁻¹)=
      J.transpose*Sigma⁻¹*(J*J⁻¹)*Sigma*(J.transpose)⁻¹ := by noncomm_ring
    _ = J.transpose*(Sigma⁻¹*Sigma)*(J.transpose)⁻¹ := by rw [first]; noncomm_ring
    _ = 1 := by rw [second,Matrix.mul_one,third]

lemma covariance_strict_of_projection (A Sigma J : Mat) (hSigma : Sigma.PosDef)
    (hJ : IsUnit J) (hgap : (A-J.transpose*Sigma⁻¹*J).PosDef) :
    (J⁻¹*Sigma*(J⁻¹).transpose-A⁻¹).PosDef := by
  have hB : (J.transpose*Sigma⁻¹*J).PosDef := by
    have starJ : star J=J.transpose := Matrix.star_eq_conjTranspose J
    simpa only [starJ] using (hJ.posDef_star_left_conjugate_iff (x := Sigma⁻¹)).2 hSigma.inv
  have positive := strict_inverse_order A (J.transpose*Sigma⁻¹*J) hB hgap
  rwa [projected_information_inverse Sigma J hSigma.isUnit hJ] at positive

end YuleFit
