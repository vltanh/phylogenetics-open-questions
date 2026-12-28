import BrownianCertificates.Matrix

noncomputable section
open scoped BigOperators
open Matrix

namespace BrownianCertificates

variable {n E : Type*} [Fintype n] [Fintype E] [DecidableEq n]

/-- A dual bound from checkable quadratic inequalities, proved directly by log-det/trace. -/
theorem scaled_global_factor_bound (v : E → n → ℝ) (D w : E → ℝ)
    (A : Matrix n n ℝ) (rho : ℝ)
    (hA : A.det ≠ 0) (hrho : 0 < rho)
    (hw : ∀ e, 0 ≤ w e) (hK : (precision v w).PosDef)
    (hcert : ∀ e, factorEnergy A (v e) ≤ rho * D e) :
    score v D w ≤ -2 * Real.log A.det - Fintype.card n +
      (Fintype.card n : ℝ) * Real.log rho := by
  let M := Aᵀ * precision v w * A
  have hM : M.PosDef := conjugate_posDef A _ hA hK
  have hscaled : (rho⁻¹ • M).PosDef := hM.smul (inv_pos.2 hrho)
  have htrace : M.trace ≤ rho * linearCost D w := by
    rw [trace_precision]
    calc
      (∑ e, w e * factorEnergy A (v e)) ≤ ∑ e, w e * (rho * D e) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hcert e) (hw e)
      _ = rho * linearCost D w := by
        simp only [linearCost, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
  have hscaledtrace : (rho⁻¹ • M).trace ≤ linearCost D w := by
    rw [Matrix.trace_smul, smul_eq_mul]
    calc
      rho⁻¹ * M.trace ≤ rho⁻¹ * (rho * linearCost D w) :=
        mul_le_mul_of_nonneg_left htrace (inv_nonneg.2 hrho.le)
      _ = linearCost D w := by field_simp
  have hlog : Real.log (rho⁻¹ • M).det =
      -(Fintype.card n : ℝ) * Real.log rho +
        (2 * Real.log A.det + Real.log (precision v w).det) := by
    rw [Matrix.det_smul, Real.log_mul (pow_ne_zero _ (inv_ne_zero hrho.ne')) hM.det_pos.ne',
      Real.log_pow, Real.log_inv]
    dsimp [M]
    rw [logdet_conjugate A _ hA hK.det_pos.ne']
    ring
  have h := logdet_le_trace_sub_card (rho⁻¹ • M) hscaled
  rw [hlog] at h
  unfold score
  linarith

theorem global_factor_bound (v : E → n → ℝ) (D w : E → ℝ)
    (A : Matrix n n ℝ) (hA : A.det ≠ 0)
    (hw : ∀ e, 0 ≤ w e) (hK : (precision v w).PosDef)
    (hcert : ∀ e, factorEnergy A (v e) ≤ D e) :
    score v D w ≤ -2 * Real.log A.det - Fintype.card n := by
  simpa using scaled_global_factor_bound v D w A 1 hA zero_lt_one hw hK
    (by simpa using hcert)

/-- A supplied covariance factor whitens the candidate; this is a matrix identity, not optimality. -/
theorem candidate_gap (v : E → n → ℝ) (D w w0 : E → ℝ)
    (A : Matrix n n ℝ) (rho : ℝ)
    (hA : A.det ≠ 0) (hrho : 0 < rho)
    (hw : ∀ e, 0 ≤ w e) (hK : (precision v w).PosDef)
    (hK0 : (precision v w0).PosDef)
    (hfactor : Aᵀ * precision v w0 * A = 1)
    (hcert : ∀ e, factorEnergy A (v e) ≤ rho * D e) :
    score v D w - score v D w0 ≤ linearCost D w0 - Fintype.card n +
      (Fintype.card n : ℝ) * Real.log rho := by
  have hb := scaled_global_factor_bound v D w A rho hA hrho hw hK hcert
  have hf := logdet_conjugate A (precision v w0) hA hK0.det_pos.ne'
  rw [hfactor, Matrix.det_one, Real.log_one] at hf
  unfold score at *
  linarith

/-- The scale producing cost equal to dimension is the optimal scale of any candidate ray. -/
theorem optimal_scale (v : E → n → ℝ) (D w : E → ℝ)
    (hK : (precision v w).PosDef) (hc : 0 < linearCost D w)
    (hd : 0 < (Fintype.card n : ℝ)) (t : ℝ) (ht : 0 < t) :
    score v D (scaleWeights t w) ≤
      score v D (scaleWeights ((Fintype.card n : ℝ) / linearCost D w) w) := by
  let d : ℝ := Fintype.card n
  let c := linearCost D w
  have hd' : 0 < d := hd
  have hc' : 0 < c := hc
  have hr : 0 < t * c / d := div_pos (mul_pos ht hc') hd'
  have h := Real.log_le_sub_one_of_pos hr
  have hlog : Real.log (t * c / d) = Real.log t - Real.log (d / c) := by
    rw [Real.log_div (mul_ne_zero ht.ne' hc'.ne') hd'.ne',
      Real.log_mul ht.ne' hc'.ne', Real.log_div hd'.ne' hc'.ne']
    ring
  rw [hlog] at h
  have hm := mul_le_mul_of_nonneg_left h hd'.le
  have hdc : d / c * c = d := div_mul_cancel₀ d hc'.ne'
  have hratio : d * (t * c / d) = t * c := by field_simp
  rw [score_scale v D w hK t ht,
    score_scale v D w hK (d / c) (div_pos hd' hc')]
  change _ + d * _ + _ * c ≤ _ + d * _ + _ * c
  nlinarith

/-- Global bound after optimizing one scalar, valid for arbitrary candidate topologies. -/
theorem normalized_candidate_gap (v : E → n → ℝ) (D w w0 : E → ℝ)
    (A : Matrix n n ℝ) (rho : ℝ)
    (hA : A.det ≠ 0) (hrho : 0 < rho)
    (hw : ∀ e, 0 ≤ w e) (hK : (precision v w).PosDef)
    (hK0 : (precision v w0).PosDef)
    (hfactor : Aᵀ * precision v w0 * A = 1)
    (hc : 0 < linearCost D w0) (hd : 0 < (Fintype.card n : ℝ))
    (hcert : ∀ e, factorEnergy A (v e) ≤ rho * D e) :
    score v D w -
        score v D (scaleWeights ((Fintype.card n : ℝ) / linearCost D w0) w0) ≤
      (Fintype.card n : ℝ) *
        Real.log (linearCost D w0 * rho / Fintype.card n) := by
  let d : ℝ := Fintype.card n
  let c := linearCost D w0
  have hd' : 0 < d := hd
  have hc' : 0 < c := hc
  have hb := candidate_gap v D w w0 A rho hA hrho hw hK hK0 hfactor hcert
  have hs := score_scale v D w0 hK0 (d / c) (div_pos hd' hc')
  have hlog : Real.log (d / c) + Real.log (c * rho / d) = Real.log rho := by
    rw [Real.log_div hd'.ne' hc'.ne',
      Real.log_div (mul_ne_zero hc'.ne' hrho.ne') hd'.ne',
      Real.log_mul hc'.ne' hrho.ne']
    ring
  have hdc : d / c * c = d := div_mul_cancel₀ d hc'.ne'
  change score v D w - score v D (scaleWeights (d / c) w0) ≤ d * Real.log (c * rho / d)
  change score v D w - score v D w0 ≤ c - d + d * Real.log rho at hb
  change score v D (scaleWeights (d / c) w0) =
      score v D w0 + d * Real.log (d / c) + (1 - d / c) * c at hs
  nlinarith

/-- The normalized certificate ratio is at least one for a feasible candidate. -/
theorem normalized_ratio_ge_one (v : E → n → ℝ) (D w0 : E → ℝ)
    (A : Matrix n n ℝ) (rho : ℝ) (hw0 : ∀ e, 0 ≤ w0 e)
    (hd : 0 < (Fintype.card n : ℝ))
    (hfactor : Aᵀ * precision v w0 * A = 1)
    (hcert : ∀ e, factorEnergy A (v e) ≤ rho * D e) :
    1 ≤ linearCost D w0 * rho / Fintype.card n := by
  have htrace : (Fintype.card n : ℝ) = ∑ e, w0 e * factorEnergy A (v e) := by
    rw [← trace_precision, hfactor, Matrix.trace_one]
  have hsum : (Fintype.card n : ℝ) ≤ rho * linearCost D w0 := by
    rw [htrace]
    calc
      (∑ e, w0 e * factorEnergy A (v e)) ≤ ∑ e, w0 e * (rho * D e) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hcert e) (hw0 e)
      _ = rho * linearCost D w0 := by
        simp only [linearCost, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
  rw [le_div_iff₀ hd]
  linarith

/-- A positive tree-coordinate packing gives an anisotropic global upper bound. -/
theorem weighted_factor_bound (v : E → n → ℝ) (D w : E → ℝ)
    (P : Matrix n n ℝ) (y : n → ℝ) (hP : P.det ≠ 0)
    (hy : ∀ i, 0 < y i) (hw : ∀ e, 0 ≤ w e)
    (hK : (precision v w).PosDef)
    (hcert : ∀ e, pathEnergy P y (v e) ≤ D e) :
    score v D w ≤ -2 * Real.log P.det - (∑ i, Real.log (y i)) - Fintype.card n := by
  have h := global_factor_bound v D w (weightedFactor P y)
    (weightedFactor_det_ne P y hP hy) hw hK
    (by simpa only [energy_weightedFactor P y (fun i => (hy i).le)] using hcert)
  rw [logdet_weightedFactor P y hP hy] at h
  linarith

/-- Exactness is the feasible-packing case y=d. -/
theorem exact_basis_bound (v : E → n → ℝ) (D w : E → ℝ)
    (P : Matrix n n ℝ) (d : n → ℝ) (hP : P.det ≠ 0)
    (hd : ∀ i, 0 < d i) (hw : ∀ e, 0 ≤ w e)
    (hK : (precision v w).PosDef)
    (hcert : ∀ e, pathEnergy P d (v e) ≤ D e) :
    score v D w ≤ basisScore P d := by
  exact weighted_factor_bound v D w P d hP hd hw hK hcert

theorem anisotropic_gap (v : E → n → ℝ) (D w : E → ℝ)
    (P : Matrix n n ℝ) (d y : n → ℝ) (hP : P.det ≠ 0)
    (hd : ∀ i, 0 < d i) (hy : ∀ i, 0 < y i)
    (hw : ∀ e, 0 ≤ w e) (hK : (precision v w).PosDef)
    (hcert : ∀ e, pathEnergy P y (v e) ≤ D e) :
    score v D w - basisScore P d ≤ ∑ i, Real.log (d i / y i) := by
  have h := weighted_factor_bound v D w P y hP hy hw hK hcert
  have heq : (∑ i, Real.log (d i / y i)) =
      (∑ i, Real.log (d i)) - ∑ i, Real.log (y i) := by
    simp_rw [Real.log_div (hd _).ne' (hy _).ne']
    rw [Finset.sum_sub_distrib]
  rw [heq]
  unfold basisScore at h ⊢
  linarith

end BrownianCertificates
