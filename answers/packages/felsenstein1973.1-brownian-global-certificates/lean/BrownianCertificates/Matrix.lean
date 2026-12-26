import BrownianCertificates.Defs

noncomputable section
open scoped BigOperators
open Matrix

namespace BrownianCertificates

variable {n E : Type*} [Fintype n] [Fintype E] [DecidableEq n]

/-- The elementary spectral inequality used for the certificate. -/
theorem logdet_le_trace_sub_card (K : Matrix n n ℝ) (hK : K.PosDef) :
    Real.log K.det ≤ K.trace - Fintype.card n := by
  rw [hK.isHermitian.det_eq_prod_eigenvalues, hK.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hK.eigenvalues_pos i).ne')]
  calc
    (∑ i, Real.log (hK.isHermitian.eigenvalues i)) ≤
        ∑ i, (hK.isHermitian.eigenvalues i - 1) :=
      Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hK.eigenvalues_pos i)
    _ = (∑ i, hK.isHermitian.eigenvalues i) - Fintype.card n := by
      simp [Finset.sum_sub_distrib]

theorem logdet_conjugate (A K : Matrix n n ℝ)
    (hA : A.det ≠ 0) (hK : K.det ≠ 0) :
    Real.log (Aᵀ * K * A).det = 2 * Real.log A.det + Real.log K.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Real.log_mul (mul_ne_zero hA hK) hA, Real.log_mul hA hK]
  ring

theorem trace_atom (A : Matrix n n ℝ) (v : n → ℝ) :
    (Aᵀ * Matrix.vecMulVec v v * A).trace = factorEnergy A v := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
    ← Matrix.mulVec_transpose]
  rfl

theorem trace_precision (A : Matrix n n ℝ) (v : E → n → ℝ) (w : E → ℝ) :
    (Aᵀ * precision v w * A).trace = ∑ e, w e * factorEnergy A (v e) := by
  simp only [precision, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_atom]

theorem conjugate_posDef (A K : Matrix n n ℝ)
    (hA : A.det ≠ 0) (hK : K.PosDef) : (Aᵀ * K * A).PosDef := by
  have hunit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hA)
  simpa using hK.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hunit)

theorem precision_scale (v : E → n → ℝ) (w : E → ℝ) (t : ℝ) :
    precision v (scaleWeights t w) = t • precision v w := by
  simp [precision, scaleWeights, mul_smul, Finset.smul_sum]

theorem linearCost_scale (D w : E → ℝ) (t : ℝ) :
    linearCost D (scaleWeights t w) = t * linearCost D w := by
  simp [linearCost, scaleWeights, Finset.mul_sum, mul_assoc]

theorem score_scale (v : E → n → ℝ) (D w : E → ℝ)
    (hK : (precision v w).PosDef) (t : ℝ) (ht : 0 < t) :
    score v D (scaleWeights t w) =
      score v D w + (Fintype.card n : ℝ) * Real.log t +
        (1 - t) * linearCost D w := by
  rw [score, precision_scale, linearCost_scale, Matrix.det_smul,
    Real.log_mul (pow_ne_zero _ ht.ne') hK.det_pos.ne', Real.log_pow]
  unfold score
  ring

theorem weightedFactor_det_ne (P : Matrix n n ℝ) (y : n → ℝ)
    (hP : P.det ≠ 0) (hy : ∀ i, 0 < y i) : (weightedFactor P y).det ≠ 0 := by
  rw [weightedFactor, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero hP (Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.2 (hy i)).ne')

theorem logdet_weightedFactor (P : Matrix n n ℝ) (y : n → ℝ)
    (hP : P.det ≠ 0) (hy : ∀ i, 0 < y i) :
    Real.log (weightedFactor P y).det =
      Real.log P.det + (∑ i, Real.log (y i)) / 2 := by
  rw [weightedFactor, Matrix.det_mul, Matrix.det_diagonal,
    Real.log_mul hP (Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.2 (hy i)).ne'),
    Real.log_prod (fun i _ => (Real.sqrt_pos.2 (hy i)).ne')]
  simp_rw [Real.log_sqrt (hy _).le]
  rw [Finset.sum_div]

theorem energy_weightedFactor (P : Matrix n n ℝ) (y : n → ℝ)
    (hy : ∀ i, 0 ≤ y i) (v : n → ℝ) :
    factorEnergy (weightedFactor P y) v = pathEnergy P y v := by
  unfold factorEnergy weightedFactor pathEnergy
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (Real.sqrt (y i) * (Pᵀ *ᵥ v) i) * (Real.sqrt (y i) * (Pᵀ *ᵥ v) i) =
        (Real.sqrt (y i)) ^ 2 * ((Pᵀ *ᵥ v) i) ^ 2 := by ring
    _ = y i * ((Pᵀ *ᵥ v) i) ^ 2 := by rw [Real.sq_sqrt (hy i)]

end BrownianCertificates
