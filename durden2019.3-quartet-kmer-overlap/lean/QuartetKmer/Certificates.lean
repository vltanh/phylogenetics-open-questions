import QuartetKmer.Defs

/-! Exact rational certificates. No computation outside Lean is trusted here.
The Python/SymPy calculation independently reproduces the matrices. -/

noncomputable section
namespace QuartetKmer

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem star_same_image : chart12 star = chart14 star := by
  ext i
  fin_cases i <;> norm_num [chart12, chart14, path12, path14, star, signal]

theorem inverse12_right : jac12 * inv12 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jac12, inv12, Matrix.mul_apply, Fin.sum_univ_succ]

theorem inverse12_left : inv12 * jac12 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jac12, inv12, Matrix.mul_apply, Fin.sum_univ_succ]

theorem inverse14_right : jac14 * inv14 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jac14, inv14, Matrix.mul_apply, Fin.sum_univ_succ]

theorem inverse14_left : inv14 * jac14 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jac14, inv14, Matrix.mul_apply, Fin.sum_univ_succ]

theorem det12_ne_zero : jac12.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse inverse12_right

theorem det14_ne_zero : jac14.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse inverse14_right

def equivalence12 : E ≃L[ℝ] E :=
  (Matrix.toLin'OfInv inverse12_left inverse12_right).toContinuousLinearEquiv

def equivalence14 : E ≃L[ℝ] E :=
  (Matrix.toLin'OfInv inverse14_left inverse14_right).toContinuousLinearEquiv

@[simp] theorem equivalence12_apply (v : E) :
    equivalence12 v = jac12 *ᵥ v := rfl

@[simp] theorem equivalence14_apply (v : E) :
    equivalence14 v = jac14 *ᵥ v := rfl

theorem inward12_certificate : equivalence12 inward12 = observationDirection := by
  ext i
  fin_cases i <;>
    norm_num [equivalence12_apply, jac12, inward12, observationDirection,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem inward14_certificate : equivalence14 inward14 = observationDirection := by
  ext i
  fin_cases i <;>
    norm_num [equivalence14_apply, jac14, inward14, observationDirection,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem inverse12_inward : 0 < (equivalence12.symm observationDirection) 4 := by
  rw [← inward12_certificate, ContinuousLinearEquiv.symm_apply_apply]
  norm_num [inward12]

theorem inverse14_inward : 0 < (equivalence14.symm observationDirection) 4 := by
  rw [← inward14_certificate, ContinuousLinearEquiv.symm_apply_apply]
  norm_num [inward14]

theorem outerDomain_open : IsOpen outerDomain := by
  unfold outerDomain
  repeat' apply IsOpen.inter
  all_goals first | exact isOpen_lt (by fun_prop) (by fun_prop)

theorem star_in_outerDomain : star ∈ outerDomain := by
  norm_num [outerDomain, star]

end QuartetKmer
