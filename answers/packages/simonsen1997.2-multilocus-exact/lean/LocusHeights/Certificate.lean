module

public import LocusHeights.Matrix
public import LocusHeights.Models

@[expose] public section

namespace LocusHeights

open scoped BigOperators

private def rowNumerator {n : ℕ} (A : Fin n → Fin n → Poly) (v : Fin n → Poly) (i : Fin n) : Poly :=
  (List.finRange n).flatMap fun j => (A i j).mul (v j)

private def certificate {n : ℕ} (A : Fin n → Fin n → Poly) (rhs : Fin n → ℤ)
    (v : Fin n → Poly) (d : Poly) : Prop :=
  (∀ i, (rowNumerator A v i).normalize = (Poly.mul [(0,0,rhs i)] d).normalize) ∧
  (∀ i j, i ≠ j → (Poly.allNonnegative ((A i j).map fun t => (t.1,t.2.1,-t.2.2))) = true) ∧
  (∀ i, let mass := Poly.normalize ((List.finRange n).flatMap (A i))
        mass.allNonnegative = true ∧ mass.positiveConstant = true) ∧
  d.allNonnegative = true ∧ d.positiveConstant = true

private instance {n : ℕ} (A : Fin n → Fin n → Poly) (rhs : Fin n → ℤ)
    (v : Fin n → Poly) (d : Poly) : Decidable (certificate A rhs v d) := by
  unfold certificate
  infer_instance

private theorem read_certificate {n : ℕ} {A : Fin n → Fin n → Poly}
    {rhs : Fin n → ℤ} {v : Fin n → Poly} {d : Poly}
    (h : certificate A rhs v d) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Fin n) :
    diagonal A rhs i a b = (v i).eval a b / d.eval a b := by
  obtain ⟨hRows,hOff,hTotal,hD,hDpos⟩ := h
  have hPD : 0 < d.eval a b := eval_pos ha hb hD hDpos
  have hMat : IsUnit (matrixEval A a b) := by
    apply positive_row_matrix_isUnit
    · intro x y hxy
      have h := eval_nonneg ha hb (hOff x y hxy)
      rw [eval_negated_term] at h
      exact neg_nonneg.mp h
    · intro x
      have h := eval_pos ha hb (hTotal x).1 (hTotal x).2
      rwa [eval_normalize,eval_row_sum] at h
  have hEval (j : Fin n) : (∑ k, (A j k).eval a b * (v k).eval a b) =
      (rhs j : ℝ) * d.eval a b := by
    have h := congrArg (fun p : Poly => p.eval a b) (hRows j)
    rw [eval_normalize,eval_normalize,rowNumerator,eval_row,eval_mul] at h
    simpa [Poly.eval] using h
  have hInv : (matrixEval A a b) * (matrixEval A a b)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMat)
  have hFirst : (matrixEval A a b).mulVec
        ((matrixEval A a b)⁻¹.mulVec fun j => (rhs j : ℝ)) = fun j => (rhs j : ℝ) := by
    rw [Matrix.mulVec_mulVec,hInv,Matrix.one_mulVec]
  have hSecond : (matrixEval A a b).mulVec (fun j => (v j).eval a b / d.eval a b) =
      fun j => (rhs j : ℝ) := by
    funext j
    change (∑ k, (A j k).eval a b * ((v k).eval a b / d.eval a b)) = _
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div,hEval,mul_div_cancel_right₀ _ hPD.ne']
  exact congrFun (Matrix.mulVec_injective_of_isUnit hMat (hFirst.trans hSecond.symm)) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pair_certificate : certificate pairMatrix pairRhs pairNumerators pairDenominator := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joint_certificate : certificate jointMatrix jointRhs jointNumerators jointDenominator := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem spatial_certificate :
    certificate spatialMatrix spatialRhs spatialNumerators spatialDenominator := by
  decide +kernel

/-- The exact two-locus diagonal mass in the finite before-resolution system. -/
theorem pair_diagonal_formula (r : ℝ) (hr : 0 ≤ r) :
    pairDiagonal r = (r + 9) / (2 * r^2 + 13 * r + 9) := by
  rw [pairDiagonal,read_certificate pair_certificate r 0 hr le_rfl 0]
  have hp : (pairNumerators 0).eval r 0 = r + 9 := by
    norm_num [pairNumerators,Poly.eval,Matrix.cons_val_zero]
    ring
  have hq : pairDenominator.eval r 0 = 2 * r^2 + 13 * r + 9 := by
    norm_num [pairDenominator,Poly.eval]
    ring
  rw [hp,hq]

/-- The full three-locus before-resolution matrix gives the stated diagonal ratio. -/
theorem triple_diagonal_formula (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tripleDiagonal a b = (jointNumerators 0).eval a b / jointDenominator.eval a b :=
  read_certificate joint_certificate a b ha hb 0

/-- The spatial Markov diagonal is given by the exact Kronecker-sum matrix ratio. -/
theorem spatial_diagonal_formula (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    spatialDiagonal a b = (spatialNumerators 0).eval a b / spatialDenominator.eval a b :=
  read_certificate spatial_certificate a b ha hb 0

private def gapLeft : Poly :=
  (jointNumerators 0).mul spatialDenominator ++
    ((spatialNumerators 0).mul jointDenominator).map fun t => (t.1,t.2.1,-t.2.2)

private def gapRight : Poly := Poly.mul [(1,1,1)] gapPolynomial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_identity : gapLeft.normalize = gapRight.normalize := by decide +kernel

/-- The exact finite matrices agree on a zero-rate boundary, and the
    spatial Markov chain has less simultaneous mass in the interior. -/
theorem strict_diagonal_deficit (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    spatialDiagonal a b ≤ tripleDiagonal a b ∧
      (spatialDiagonal a b = tripleDiagonal a b ↔ a * b = 0) := by
  have hQ := eval_pos ha hb joint_certificate.2.2.2.1 joint_certificate.2.2.2.2
  have hV := eval_pos ha hb spatial_certificate.2.2.2.1 spatial_certificate.2.2.2.2
  have hW : 0 < gapPolynomial.eval a b := eval_pos ha hb (by decide +kernel) (by decide +kernel)
  have gap := congrArg (fun p : Poly => p.eval a b) gap_identity
  rw [eval_normalize,eval_normalize,gapLeft,gapRight,eval_append,eval_negated_term,eval_mul,
    eval_mul,eval_mul] at gap
  have hMonomial : Poly.eval [(1,1,1)] a b = a * b := by simp [Poly.eval]
  rw [hMonomial] at gap
  rw [spatial_diagonal_formula a b ha hb,triple_diagonal_formula a b ha hb]
  constructor
  · apply (div_le_div_iff₀ hV hQ).mpr
    have hm : 0 ≤ a * b * gapPolynomial.eval a b := mul_nonneg (mul_nonneg ha hb) hW.le
    linarith
  · rw [div_eq_div_iff hV.ne' hQ.ne']
    constructor
    · intro eq
      have hz : a * b * gapPolynomial.eval a b = 0 := by linarith
      exact (mul_eq_zero.mp hz).resolve_right hW.ne'
    · intro h
      rw [h,zero_mul] at gap
      linarith

end LocusHeights
