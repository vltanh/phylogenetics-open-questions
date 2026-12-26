module

public import CalibratedAges.Population

public section

open scoped BigOperators

namespace CalibratedAges

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem det_direction (J H : Matrix n n ℝ) (hd : J.det ≠ 0) :
    HasDerivAt (fun t : ℝ => (J + t • H).det) (J.det * (J⁻¹ * H).trace) 0 := by
  have fact (t : ℝ) : J + t • H = J * (1 + t • (J⁻¹ * H)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_nonsing_inv_cancel_left J H (isUnit_iff_ne_zero.mpr hd)]
  simp_rw [fact, Matrix.det_mul]
  exact (det_linear_derivative (J⁻¹ * H)).const_mul J.det

omit [DecidableEq n] in
private theorem row_linear (J H : Matrix n n ℝ) (i : n) (t : ℝ) :
    rowMass (J + t • H) i = rowMass J i + t * rowMass H i := by
  simp [rowMass, Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib, Finset.mul_sum]

omit [DecidableEq n] in
private theorem col_linear (J H : Matrix n n ℝ) (j : n) (t : ℝ) :
    colMass (J + t • H) j = colMass J j + t * colMass H j := by
  simp [colMass, Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib, Finset.mul_sum]

theorem directional_log_distance (J H : Matrix n n ℝ)
    (hd : 0 < J.det) (hr : ∀ i, 0 < rowMass J i) (hc : ∀ j, 0 < colMass J j) :
    HasDerivAt (fun t : ℝ => pairDistance (J + t • H))
      (-(J⁻¹ * H).trace / 4 + ((∑ i, rowMass H i / rowMass J i) +
        ∑ j, colMass H j / colMass J j) / 8) 0 := by
  have hdet : HasDerivAt (fun t : ℝ => Real.log (J + t • H).det) (J⁻¹ * H).trace 0 := by
    have h := (det_direction J H hd.ne').log (by simpa using hd.ne')
    simpa [mul_div_cancel_left₀, hd.ne', mul_comm] using h
  have hrow (i : n) : HasDerivAt (fun t : ℝ => Real.log (rowMass (J + t • H) i))
      (rowMass H i / rowMass J i) 0 := by
    simp_rw [row_linear]
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (rowMass H i)).const_add (rowMass J i)
    simpa using h.log (by simpa using (hr i).ne')
  have hcol (j : n) : HasDerivAt (fun t : ℝ => Real.log (colMass (J + t • H) j))
      (colMass H j / colMass J j) 0 := by
    simp_rw [col_linear]
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (colMass H j)).const_add (colMass J j)
    simpa using h.log (by simpa using (hc j).ne')
  exact (hdet.neg.div_const 4).add
    (((HasDerivAt.fun_sum fun i _ => hrow i).add
      (HasDerivAt.fun_sum fun j _ => hcol j)).div_const 8)

theorem cell_log_distance (J : Matrix n n ℝ) (a b : n)
    (hd : 0 < J.det) (hr : ∀ i, 0 < rowMass J i) (hc : ∀ j, 0 < colMass J j) :
    HasDerivAt (fun t : ℝ => pairDistance (J + t • Matrix.single a b 1))
      (-(J⁻¹ b a) / 4 + (1 / rowMass J a + 1 / colMass J b) / 8) 0 := by
  have hrow (i : n) : rowMass (Matrix.single a b (1 : ℝ)) i = (if a = i then 1 else 0) := by
    by_cases hi : a = i <;> simp [rowMass, Matrix.single_apply, hi]
  have hcol (j : n) : colMass (Matrix.single a b (1 : ℝ)) j = (if b = j then 1 else 0) := by
    by_cases hj : b = j <;> simp [colMass, Matrix.single_apply, hj]
  have h := directional_log_distance J (Matrix.single a b 1) hd hr hc
  simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul, hrow, hcol, ite_div, zero_div,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h

theorem date_ratio_derivative (referenceAge : ℝ) {f g : ℝ → ℝ} {df dg x : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) (h : g x ≠ 0) :
    HasDerivAt (fun t : ℝ => datedAge referenceAge (f t) (g t))
      (referenceAge * ((df - f x / g x * dg) / g x)) x := by
  have he : referenceAge * ((df - f x / g x * dg) / g x) =
      referenceAge * ((df * g x - f x * dg) / g x ^ 2) := by
    field_simp
  rw [he]
  exact (hf.div hg h).const_mul referenceAge

end

end CalibratedAges
