module

public import TwoCycleChains.BlockDefs

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

open scoped ContDiff

lemma block_analytic : ContDiff ℝ ⊤ blockMap := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [blockMap,survive2,survive3,survive4,offset4] <;> fun_prop

lemma linear_component (p h : Summary) (i : Fin 4) :
    (fderiv ℝ blockMap p) h i = fderiv ℝ (fun v => blockMap v i) p h := by
  rw [fderiv_apply (block_analytic.differentiable (by simp) p) i]
  rfl

private lemma partial_eval (p : Summary) (i : Fin 4) :
    fderiv ℝ (fun v : Summary => v i) p = ContinuousLinearMap.proj i :=
  (hasFDerivAt_apply _ _).fderiv

lemma derivative_at_reference (h : Summary) :
    fderiv ℝ blockMap referencePoint h =
      ![h 0/8+h 1/8+h 2/8+11*h 3/16,
        69*h 0/2048+15*h 1/256+51*h 2/1024+459*h 3/2048,
        959*h 0/524288+75*h 1/16384+1923*h 2/524288+16323*h 3/1048576,
        41*h 0/384-3*h 1/32-h 2/128] := by
  funext i
  rw [linear_component]
  fin_cases i <;> simp [blockMap,survive2,survive3,survive4,offset4]
  all_goals
    simp (disch := fun_prop) only [fderiv_fun_add,fderiv_fun_sub,fderiv_fun_mul,
      fderiv_fun_pow,fderiv_const_apply,partial_eval]
    norm_num [referencePoint,smul_eq_mul]
    ring

theorem reference_det :
    (jacobian referencePoint).det = -240141/2199023255552 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,jacobian,
    LinearMap.toMatrix'_apply,derivative_at_reference,Fin.succAbove,Pi.single_apply]

end TwoCycleChains
