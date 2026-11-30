import BrownianCertificates.Certificates

noncomputable section
open scoped BigOperators
open Matrix

namespace BrownianCertificates

variable {n E : Type*} [Fintype n] [Fintype E] [DecidableEq n]

/-- The atomic objective is the actual Gaussian log determinant/trace objective. -/
theorem gaussianScore_eq_atomic (S : Matrix n n ℝ)
    (v : E → n → ℝ) (w : E → ℝ) :
    gaussianScore S (precision v w) = score v (fun e => empiricalCost S (v e)) w := by
  have hatom : ∀ a : n → ℝ,
      (S * Matrix.vecMulVec a a).trace = empiricalCost S a := by
    intro a
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    rfl
  simp only [gaussianScore, score, linearCost, precision, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hatom]

/-- Positive edge variances and an invertible difference basis yield an actual SPD precision. -/
theorem basisPrecision_posDef (B : Matrix n n ℝ) (d : n → ℝ)
    (hB : B.det ≠ 0) (hd : ∀ i, 0 < d i) : (basisPrecision B d).PosDef := by
  exact conjugate_posDef B _ hB (Matrix.PosDef.diagonal fun i => inv_pos.2 (hd i))

/-- The observed-edge candidate attains the basis score, with its empirical edge variances. -/
theorem basisPrecision_attains (S B P : Matrix n n ℝ) (d : n → ℝ)
    (hB : B.det ≠ 0) (hP : P.det ≠ 0) (hBP : B * P = 1)
    (hd : ∀ i, 0 < d i)
    (hdata : ∀ i, (B * S * Bᵀ) i i = d i) :
    gaussianScore S (basisPrecision B d) = basisScore P d := by
  let G : Matrix n n ℝ := Matrix.diagonal (fun i => (d i)⁻¹)
  have hG : G.PosDef := Matrix.PosDef.diagonal fun i => inv_pos.2 (hd i)
  have hlogG : Real.log G.det = -(∑ i, Real.log (d i)) := by
    rw [Matrix.det_diagonal, Real.log_prod (fun i _ => inv_ne_zero (hd i).ne')]
    simp [Real.log_inv, Finset.sum_neg_distrib]
  have hdet : B.det * P.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hBP
  have hlogBP : Real.log B.det + Real.log P.det = 0 := by
    rw [← Real.log_mul hB hP, hdet, Real.log_one]
  have htrace : (S * basisPrecision B d).trace = (Fintype.card n : ℝ) := by
    change (S * (Bᵀ * G * B)).trace = _
    calc
      (S * (Bᵀ * G * B)).trace = (G * (B * S * Bᵀ)).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle S Bᵀ (G * B)
      _ = (Fintype.card n : ℝ) := by
        simp [G, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, hdata, (hd _).ne']
  have hlogK : Real.log (basisPrecision B d).det =
      2 * Real.log B.det - ∑ i, Real.log (d i) := by
    rw [basisPrecision, logdet_conjugate B G hB hG.det_pos.ne', hlogG]
    ring
  rw [gaussianScore, hlogK, htrace]
  unfold basisScore
  linarith

end BrownianCertificates
