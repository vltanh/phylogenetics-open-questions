module
public import CavenderQuartet.Moments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical

set_option maxHeartbeats 8000000
open Matrix

def lo : Matrix (Fin 8) (Fin 8) ℝ := fun i j =>
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![1/100, 1, 0, 0, 0, 0, 0, 0],
    ![19/2000, 19/200, 1, 0, 0, 0, 0, 0],
    ![19/2000, 19/200, 1/11, 1, 0, 0, 0, 0],
    ![19/2000, 19/200, 1/11, -1/54, 1, 0, 0, 0],
    ![19/2000, 19/200, -1/99, 5/54, 5/53, 1, 0, 0],
    ![1/100, 0, 200/1881, 50/513, 100/1007, 50/551, 1, 0],
    ![1/10000, 1/100, 2/209, 1/114, 9/1007, 9/1102, 1/140, 1]] i j

def up : Matrix (Fin 8) (Fin 8) ℝ := fun i j =>
  ![![1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 4/5, 2/25, 2/25, 2/25, 2/25, 0, 4/5],
    ![0, 0, 1881/2500, 171/2500, 171/2500, -19/2500, 19/250, 171/250],
    ![0, 0, 0, 1026/1375, -19/1375, 19/275, 19/275, 171/275],
    ![0, 0, 0, 0, 1007/1350, 19/270, 19/270, 19/30],
    ![0, 0, 0, 0, 0, 8816/11925, 152/2385, 152/265],
    ![0, 0, 0, 0, 0, 0, 112/145, 16/29],
    ![0, 0, 0, 0, 0, 0, 0, 544/875]] i j


lemma factored : parameterMatrix = lo * up := by
  ext i j
  simp only [parameterMatrix, regime, tree_moments, Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero => fin_cases j <;> norm_num [lo,up]
  | succ k =>
    simp only [Fin.cases_succ]
    fin_cases k <;> fin_cases j <;> norm_num [lo,up,highLeaves]

theorem matrix_determinant :
    parameterMatrix.det = (18149023744 : ℝ) / 152587890625 := by
  have hl : lo.IsLowerTriangular := by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)
  have hu : up.IsUpperTriangular := by
    intro i j h
    change j < i at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)
  rw [factored,Matrix.det_mul,Matrix.det_of_isLowerTriangular lo hl,Matrix.det_of_isUpperTriangular hu]
  norm_num [lo,up,Fin.prod_univ_succ]

end CavenderQuartet
