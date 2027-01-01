module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def dualCov {d : ℕ} (L : Frame d) (V : Channel d) : Channel d :=
  let T := LinearMap.toMatrix' L.toLinearMap
  ((2 * Real.pi)^2 • (T * V * T.transpose))⁻¹

private theorem form_congruence {d : ℕ} (U V : Channel d) (t : Vec d) :
    form (U * V * U.transpose) t = form V (U.transpose.mulVec t) := by
  rw [form, form, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec t,
    ← Matrix.mulVec_transpose]

theorem frame_forms {d : ℕ} (L : Frame d) {V : Channel d} (hV : V.PosDef) :
    (dualCov L V).PosDef ∧
    (∀ t, form (dualCov L V)⁻¹ t =
      form V ((2 * Real.pi) • (LinearMap.toMatrix' L.toLinearMap).transpose.mulVec t)) ∧
    ∀ z, form (dualCov L V) ((-(2 * Real.pi)) • L z) = form V⁻¹ z := by
  let U := (2 * Real.pi) • LinearMap.toMatrix' L.toLinearMap
  have hu (x : Vec d) : U.mulVec x = (2 * Real.pi) • L x := by
    unfold U
    rw [Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec]
    rfl
  have hU : IsUnit U := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    rw [hu, hu, smul_right_inj (by positivity : 2 * Real.pi ≠ 0)] at hxy
    exact L.injective hxy
  have hG : (U * V * U.transpose).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hV.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hU)
  have heq : dualCov L V = (U * V * U.transpose)⁻¹ := by
    simp only [dualCov, U, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pow_two]
  rw [heq]
  refine ⟨hG.inv, fun t => ?_, fun z => ?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit),
      form_congruence]
    simp only [U, Matrix.transpose_smul, Matrix.smul_mulVec]
  · have hcancel : U⁻¹.mulVec (U.mulVec z) = z := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det _).mp hU),
        Matrix.one_mulVec]
    rw [neg_smul, ← hu, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
      ← Matrix.mul_assoc]
    have hform := form_congruence U⁻¹.transpose V⁻¹ (-(U.mulVec z))
    rw [Matrix.transpose_transpose, Matrix.mulVec_neg, hcancel] at hform
    simpa only [form, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] using hform

end CriticalCensus
