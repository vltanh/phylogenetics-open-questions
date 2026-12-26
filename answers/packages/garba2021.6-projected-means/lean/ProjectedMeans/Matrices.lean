import ProjectedMeans.Quartets

namespace ProjectedMeans

theorem hadamard_orthogonal : hadamard.transpose * hadamard = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

theorem pattern_diagonalization (x y z : ℝ) :
    hadamard.transpose * covariance (pattern x y z) * hadamard =
      Matrix.diagonal ![1 + x + y + z, 1 + x - y - z,
        1 - x + y - z, 1 - x - y + z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, covariance, pattern, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ] <;> ring

theorem sample_one_diagonalization (a b : ℝ) :
    hadamard.transpose * covariance (pattern a b b) * hadamard =
      Matrix.diagonal ![1 + a + 2 * b, 1 + a - 2 * b, 1 - a, 1 - a] := by
  rw [pattern_diagonalization]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

theorem sample_two_diagonalization (a b : ℝ) :
    hadamard.transpose * covariance (pattern b a b) * hadamard =
      Matrix.diagonal ![1 + a + 2 * b, 1 - a, 1 + a - 2 * b, 1 - a] := by
  rw [pattern_diagonalization]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

end ProjectedMeans
