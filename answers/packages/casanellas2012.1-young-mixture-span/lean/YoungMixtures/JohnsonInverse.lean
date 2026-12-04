import YoungMixtures.JohnsonTable

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures.Johnson

/-- Fifteen explicit orbital stars already span the all-tree mixture space. -/
def selectedColumns : Fin 15 → Fin 27 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 18, 19]

def minor {K : Type} [Field K] (z : K) : Matrix (Fin 15) (Fin 15) K :=
  fun i j => table z i.castSucc (selectedColumns j)

def denominator {K : Type} [Ring K] (z : K) : K := (z + 2) * (z + 3) * (z + 4)

/-- Denominator-cleared inverse, obtained by exact symbolic elimination. -/
def inverseNumerator {K : Type} [Ring K] (z : K) : Matrix (Fin 15) (Fin 15) K :=
![
  ![4 * z ^ 2 + 26 * z + 36, -4 * z ^ 2 - 24 * z - 32, 0, -4 * z ^ 2 - 24 * z - 32, -4 * z ^ 2 - 24 * z - 32, 4 * z ^ 2 + 28 * z + 48, 4 * z ^ 2 + 20 * z + 16, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2 * z ^ 2 + 14 * z + 20, z ^ 3 + 7 * z ^ 2 + 14 * z + 8, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, -3 * z ^ 2 - 18 * z - 24, -3 * z ^ 2 - 18 * z - 24, -z ^ 3 - 5 * z ^ 2 + 2 * z + 24, 2 * z ^ 2 + 8 * z, 0, 0, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, 0, 0, 0, 0, 0],
  ![3 * z ^ 3 + 27 * z ^ 2 + 80 * z + 76, -4 * z ^ 3 - 36 * z ^ 2 - 104 * z - 96, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -2 * z ^ 3 - 20 * z ^ 2 - 64 * z - 64, -2 * z ^ 3 - 20 * z ^ 2 - 64 * z - 64, 2 * z ^ 3 + 22 * z ^ 2 + 80 * z + 96, 2 * z ^ 3 + 18 * z ^ 2 + 48 * z + 32, 0, 0, 0, 0, 0, 0, 0, 0],
  ![z ^ 3 + 10 * z ^ 2 + 34 * z + 36, -2 * z ^ 3 - 20 * z ^ 2 - 64 * z - 64, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -z ^ 3 - 10 * z ^ 2 - 32 * z - 32, -3 * z ^ 2 - 18 * z - 24, z ^ 3 + 11 * z ^ 2 + 40 * z + 48, 3 * z ^ 2 + 16 * z + 16, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, 0, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 0, 0, 0, 0, 0],
  ![z ^ 3 + 9 * z ^ 2 + 28 * z + 28, -z ^ 3 - 10 * z ^ 2 - 32 * z - 32, 0, -z ^ 3 - 10 * z ^ 2 - 32 * z - 32, -2 * z ^ 2 - 12 * z - 16, 2 * z ^ 2 + 14 * z + 24, 2 * z ^ 2 + 10 * z + 8, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, 0, 0, 0, 0, 0, 0, 0],
  ![3 * z ^ 3 + 26 * z ^ 2 + 74 * z + 68, -4 * z ^ 3 - 36 * z ^ 2 - 104 * z - 96, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -2 * z ^ 3 - 19 * z ^ 2 - 58 * z - 56, -2 * z ^ 3 - 19 * z ^ 2 - 58 * z - 56, 2 * z ^ 3 + 20 * z ^ 2 + 66 * z + 72, z ^ 3 + 10 * z ^ 2 + 30 * z + 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 0, 0, 0, 0, 0],
  ![3 * z ^ 3 + 27 * z ^ 2 + 80 * z + 76, -2 * z ^ 3 - 20 * z ^ 2 - 64 * z - 64, 0, -4 * z ^ 3 - 36 * z ^ 2 - 104 * z - 96, -2 * z ^ 3 - 20 * z ^ 2 - 64 * z - 64, 2 * z ^ 3 + 22 * z ^ 2 + 80 * z + 96, 2 * z ^ 3 + 18 * z ^ 2 + 48 * z + 32, 0, 0, 0, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, 0, 0, 0, 0],
  ![3 * z ^ 3 + 26 * z ^ 2 + 74 * z + 68, -2 * z ^ 3 - 19 * z ^ 2 - 58 * z - 56, 0, -4 * z ^ 3 - 36 * z ^ 2 - 104 * z - 96, -2 * z ^ 3 - 19 * z ^ 2 - 58 * z - 56, 2 * z ^ 3 + 20 * z ^ 2 + 66 * z + 72, z ^ 3 + 10 * z ^ 2 + 30 * z + 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, 0, 0, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 0, 0],
  ![4 * z ^ 3 + 34 * z ^ 2 + 94 * z + 84, -4 * z ^ 3 - 36 * z ^ 2 - 104 * z - 96, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -4 * z ^ 3 - 36 * z ^ 2 - 104 * z - 96, -4 * z ^ 3 - 36 * z ^ 2 - 104 * z - 96, 4 * z ^ 3 + 36 * z ^ 2 + 104 * z + 96, z ^ 3 + 11 * z ^ 2 + 38 * z + 40, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24],
  ![-2 * z ^ 3 - 16 * z ^ 2 - 40 * z - 32, 2 * z ^ 3 + 16 * z ^ 2 + 40 * z + 32, 0, 2 * z ^ 3 + 16 * z ^ 2 + 40 * z + 32, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, -z ^ 3 - 7 * z ^ 2 - 14 * z - 8, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 0, 0, 0, 0, 0, 0, 0],
  ![-2 * z ^ 3 - 17 * z ^ 2 - 46 * z - 40, 3 * z ^ 3 + 26 * z ^ 2 + 72 * z + 64, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 2 * z ^ 3 + 17 * z ^ 2 + 46 * z + 40, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -2 * z ^ 3 - 18 * z ^ 2 - 52 * z - 48, -z ^ 3 - 8 * z ^ 2 - 20 * z - 16, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 0, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, 0, 0, 0, 0, 0],
  ![-z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 0, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -2 * z ^ 2 - 14 * z - 24, -z ^ 3 - 7 * z ^ 2 - 12 * z, 0, 0, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 0, 0, 0, 0, 0],
  ![-z ^ 3 - 9 * z ^ 2 - 26 * z - 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, 0, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -z ^ 3 - 10 * z ^ 2 - 33 * z - 36, -z ^ 3 - 8 * z ^ 2 - 19 * z - 12, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-z ^ 3 - 7 * z ^ 2 - 14 * z - 8, 2 * z ^ 3 + 16 * z ^ 2 + 40 * z + 32, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 2 * z ^ 3 + 16 * z ^ 2 + 40 * z + 32, 0, -2 * z ^ 3 - 14 * z ^ 2 - 24 * z, z ^ 3 + 7 * z ^ 2 + 10 * z - 8, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, 0, z ^ 3 + 9 * z ^ 2 + 26 * z + 24],
  ![-z ^ 3 - 8 * z ^ 2 - 20 * z - 16, 2 * z ^ 3 + 17 * z ^ 2 + 46 * z + 40, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 2 * z ^ 3 + 17 * z ^ 2 + 46 * z + 40, 0, -2 * z ^ 3 - 16 * z ^ 2 - 38 * z - 24, -z ^ 2 - 8 * z - 16, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 0, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, -z ^ 3 - 9 * z ^ 2 - 26 * z - 24, 0, z ^ 3 + 9 * z ^ 2 + 26 * z + 24, 0, 0]]

private theorem sum_fin15 {A : Type} [AddCommMonoid A] (f : Fin 15 → A) :
    (∑ i, f i) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
        (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

set_option maxHeartbeats 0 in
/-- The certificate is a polynomial identity, proved entry by entry. -/
theorem certificate_left {K : Type} [Field K] [CharZero K] (z : K) :
    inverseNumerator z * minor z = denominator z • (1 : Matrix (Fin 15) (Fin 15) K) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, sum_fin15]
  fin_cases i <;> fin_cases j <;>
    norm_num [minor, selectedColumns, table, internalCounts, mixedCounts,
      inverseNumerator, denominator, Fin.castSucc, Fin.castLE, Fin.castAdd, Fin.succ] <;> ring

theorem denominator_ne_zero {K : Type} [Field K] [CharZero K] (q : ℕ) :
    denominator (q : K) ≠ 0 := by
  have h₂ : (q : K) + 2 ≠ 0 := by exact_mod_cast (by omega : q + 2 ≠ 0)
  have h₃ : (q : K) + 3 ≠ 0 := by exact_mod_cast (by omega : q + 3 ≠ 0)
  have h₄ : (q : K) + 4 ≠ 0 := by exact_mod_cast (by omega : q + 4 ≠ 0)
  exact mul_ne_zero (mul_ne_zero h₂ h₃) h₄

def minorInverse {K : Type} [Field K] (q : ℕ) : Matrix (Fin 15) (Fin 15) K :=
  (denominator (q : K))⁻¹ • inverseNumerator (q : K)

theorem minorInverse_mul {K : Type} [Field K] [CharZero K] (q : ℕ) :
    minorInverse (K := K) q * minor (q : K) = 1 := by
  rw [minorInverse,smul_mul_assoc,certificate_left,smul_smul,
    inv_mul_cancel₀ (denominator_ne_zero q),one_smul]

theorem mul_minorInverse {K : Type} [Field K] [CharZero K] (q : ℕ) :
    minor (q : K) * minorInverse (K := K) q = 1 := by
  exact mul_eq_one_comm.mp (minorInverse_mul q)

end YoungMixtures.Johnson
