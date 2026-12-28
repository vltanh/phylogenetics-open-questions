import CoherentLogDet.Defs

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder

namespace CoherentLogDetChallenge

open CoherentLogDet

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Covariance of a categorical draw under each row of a stochastic transition. -/
theorem conditional_variance (π : ι → ℝ) (p : Freq ι)
    (hp : stochastic p) (hπ : ∀ i, 0 ≤ π i) :
    (Matrix.diagonal (compose π p) - pairTable π p p).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have ht : p.conjTranspose = p.transpose := by
      ext i j
      simp [Matrix.conjTranspose]
    exact (Matrix.isHermitian_diagonal _).sub
      (by simpa only [ht, pairTable] using
        Matrix.isHermitian_conjTranspose_mul_mul p (Matrix.isHermitian_diagonal π))
  intro x
  let m := p *ᵥ x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  have hdiag :
      x ⬝ᵥ (Matrix.diagonal (compose π p)) *ᵥ x =
        ∑ i, π i * ∑ j, p i j * x j ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, compose, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hpair : x ⬝ᵥ pairTable π p p *ᵥ x = ∑ i, π i * m i ^ 2 := by
    unfold pairTable
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp only [m, dotProduct, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcenter (i : ι) :
      (∑ j, p i j * x j ^ 2) - m i ^ 2 = ∑ j, p i j * (x j - m i) ^ 2 := by
    have hm : ∑ j, p i j * x j = m i := rfl
    calc
      _ = ((∑ j, p i j * x j ^ 2) - (∑ j, p i j * x j) * (2 * m i)) +
          (∑ j, p i j) * m i ^ 2 := by rw [hm, hp.2 i]; ring
      _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [hdiag, hpair, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro i _
  rw [← mul_sub, hcenter]
  exact mul_nonneg (hπ i) (Finset.sum_nonneg fun j _ => mul_nonneg (hp.1 i j) (sq_nonneg _))

private lemma det_one_add (A : Freq ι) (hA : A.PosSemidef) :
    (1 + A).det = ∏ i, (1 + hA.isHermitian.eigenvalues i) := by
  let φ := Unitary.conjStarAlgAut ℝ (Freq ι) hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  have hspec : A = φ (Matrix.diagonal d) := hA.isHermitian.spectral_theorem
  have hdecomp : 1 + A = φ (1 + Matrix.diagonal d) := by
    rw [map_add, map_one, ← hspec]
  rw [hdecomp]
  change ((↑hA.isHermitian.eigenvectorUnitary : Freq ι) * (1 + Matrix.diagonal d) *
    (↑(star hA.isHermitian.eigenvectorUnitary) : Freq ι)).det = _
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (↑hA.isHermitian.eigenvectorUnitary : Freq ι).det,
    mul_assoc, ← Matrix.det_mul]
  simp only [Unitary.coe_mul_star_self,
    Matrix.det_one, mul_one]
  rw [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]

private lemma det_update (A B : Freq ι) (hA : A.PosDef) (hAB : (B - A).PosSemidef) :
    A.det ≤ B.det ∧ (B ≠ A → A.det < B.det) := by
  let S := CFC.sqrt A
  let T := S⁻¹
  let C := T.conjTranspose * (B - A) * T
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSdet : S.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hS
    rw [Matrix.det_mul, h0, zero_mul] at h
    exact hA.det_pos.ne' h.symm
  have hTS : T * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSdet)
  have hSh : S.conjTranspose = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hC : C.PosSemidef := hAB.conjTranspose_mul_mul_same T
  have hopen : S.conjTranspose * C * S = B - A := by
    calc
      _ = (T * S).conjTranspose * (B - A) * (T * S) := by
        simp only [C, Matrix.conjTranspose_mul, mul_assoc]
      _ = _ := by simp [hTS]
  have hB : S.conjTranspose * (1 + C) * S = B := by
    rw [mul_add, add_mul, mul_one, hopen, hSh, hS, add_sub_cancel]
  have hdet : B.det = A.det * (1 + C).det := by
    rw [← hB, hSh, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hS]
  have hprod : 1 ≤ (1 + C).det := by
    rw [det_one_add C hC]
    simpa using (Finset.prod_le_prod₀
      (s := Finset.univ) (f := fun _ : ι => (1 : ℝ))
      (g := fun i => 1 + hC.isHermitian.eigenvalues i)
      (fun _ _ => zero_le_one) (fun i _ => le_add_of_nonneg_right (hC.eigenvalues_nonneg i)))
  refine ⟨?_, ?_⟩
  · simpa [hdet] using mul_le_mul_of_nonneg_left hprod hA.det_pos.le
  intro hBA
  have hne : C ≠ 0 := by
    intro hz
    exact hBA (sub_eq_zero.mp (by simpa [hz] using hopen.symm))
  have hpos : ∃ i, 0 < hC.isHermitian.eigenvalues i := by
    by_contra! h
    apply hne (hC.isHermitian.eigenvalues_eq_zero_iff.mp ?_)
    funext i
    exact le_antisymm (h i) (hC.eigenvalues_nonneg i)
  obtain ⟨i, hi⟩ := hpos
  have hprod' : 1 < (1 + C).det := by
    rw [det_one_add C hC]
    simpa using (Finset.prod_lt_prod₀
      (s := Finset.univ) (f := fun _ : ι => (1 : ℝ))
      (g := fun j => 1 + hC.isHermitian.eigenvalues j)
      (fun _ _ => zero_lt_one) (fun j _ => le_add_of_nonneg_right (hC.eigenvalues_nonneg j))
      ⟨i, Finset.mem_univ i, lt_add_of_pos_right _ hi⟩)
  simpa [hdet] using mul_lt_mul_of_pos_left hprod' hA.det_pos

private lemma desc_posDef (f p : Freq ι) (hf : f.PosDef) (hp : p.det ≠ 0) :
    (descendants f p p).PosDef := by
  have ht : p.conjTranspose = p.transpose := by
    ext i j
    simp [Matrix.conjTranspose]
  simpa only [descendants, ht] using hf.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_det_ne_zero hp)

private lemma desc_det (f p : Freq ι) : (descendants f p p).det = p.det ^ 2 * f.det := by
  simp only [descendants, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- Nonnegative effective edge weight from the parent-child Gram comparison. -/
theorem nonnegative_edge (fParent fChild trans : Freq ι)
    (parentPositive : fParent.PosDef) (_childPositive : fChild.PosDef)
    (transitionInvertible : trans.det ≠ 0)
    (comparison : (fChild - descendants fParent trans trans).PosSemidef) :
    0 ≤ edgeWeight fParent fChild trans := by
  have hP := desc_posDef fParent trans parentPositive transitionInvertible
  have hle := (det_update _ _ hP comparison).1
  have hratio : 1 ≤ fChild.det / (trans.det ^ 2 * fParent.det) := by
    rw [← desc_det]
    exact (le_div_iff₀ hP.det_pos).2 (by simpa using hle)
  exact div_nonneg (Real.log_nonneg hratio) (by positivity)

/-- A nonzero Gram comparison gives a positive effective edge. -/
theorem positive_edge [Nonempty ι] (fParent fChild trans : Freq ι)
    (parentPositive : fParent.PosDef) (_childPositive : fChild.PosDef)
    (transitionInvertible : trans.det ≠ 0)
    (comparison : (fChild - descendants fParent trans trans).PosSemidef)
    (different : fChild ≠ descendants fParent trans trans) :
    0 < edgeWeight fParent fChild trans := by
  have hP := desc_posDef fParent trans parentPositive transitionInvertible
  have hlt := (det_update _ _ hP comparison).2 different
  have hratio : 1 < fChild.det / (trans.det ^ 2 * fParent.det) := by
    rw [← desc_det]
    exact (lt_div_iff₀ hP.det_pos).2 (by simpa using hlt)
  exact div_pos (Real.log_pos hratio) (by positivity)

private lemma compose_pos (π : ι → ℝ) (p : Freq ι) (hp : stochastic p)
    (hπ : ∀ i, 0 < π i) (hdet : p.det ≠ 0) (j : ι) : 0 < compose π p j := by
  have hex : ∃ i, p i j ≠ 0 := by
    by_contra! h
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero j h)
  obtain ⟨i, hi⟩ := hex
  refine lt_of_lt_of_le (mul_pos (hπ i) (lt_of_le_of_ne (hp.1 i j) (Ne.symm hi))) ?_
  exact Finset.single_le_sum (f := fun k => π k * p k j)
    (fun k _ => mul_nonneg (hπ k).le (hp.1 k j)) (Finset.mem_univ i)

omit [DecidableEq ι] in
private lemma rowMargin_descendants (f p q : Freq ι) (π : ι → ℝ)
    (hq : stochastic q) (hf : rowMargin f = π) :
    rowMargin (descendants f p q) = compose π p := by
  have hq' : q *ᵥ (fun _ => 1) = (fun _ => 1) := by
    funext i
    simpa [Matrix.mulVec, dotProduct] using hq.2 i
  have hf' : f *ᵥ (fun _ => 1) = π := by
    funext i
    simpa [Matrix.mulVec, dotProduct, rowMargin] using congrFun hf i
  have hrow (A : Freq ι) : rowMargin A = A *ᵥ (fun _ => 1) := by
    funext i
    simp [Matrix.mulVec, dotProduct, rowMargin]
  rw [hrow]
  change (p.transpose * f * q) *ᵥ (fun _ => 1) = _
  rw [← Matrix.mulVec_mulVec, hq', ← Matrix.mulVec_mulVec, hf']
  funext j
  simp [Matrix.mulVec, dotProduct, compose, mul_comm]

omit [DecidableEq ι] in
private lemma colMargin_descendants (f p q : Freq ι) (π : ι → ℝ)
    (hp : stochastic p) (hf : colMargin f = π) :
    colMargin (descendants f p q) = compose π q := by
  have heq : (descendants f p q).transpose = descendants f.transpose q p := by
    simp [descendants, Matrix.transpose_mul, mul_assoc]
  change rowMargin (descendants f p q).transpose = _
  rw [heq]
  exact rowMargin_descendants f.transpose q p π hp hf

private lemma edgeWeight_expanded (f g p : Freq ι)
    (hf : 0 < f.det) (hg : 0 < g.det) (hp : 0 < p.det) :
    edgeWeight f g p =
      (Real.log g.det - Real.log f.det - 2 * Real.log p.det) / (2 * Fintype.card ι) := by
  unfold edgeWeight
  rw [Real.log_div hg.ne' (mul_pos (pow_pos hp 2) hf).ne',
      Real.log_mul (pow_pos hp 2).ne' hf.ne', Real.log_pow]
  push_cast
  ring

/-- The two endpoint path weights yield the marginal-normalized logDet. -/
theorem pair_logDet (f p q : Freq ι) (π : ι → ℝ)
    (positive : f.PosDef) (hp : stochastic p) (hq : stochastic q)
    (pDet : 0 < p.det) (qDet : 0 < q.det)
    (margins : rowMargin f = π ∧ colMargin f = π)
    (πPositive : ∀ i, 0 < π i) :
    logDet (descendants f p q) =
      edgeWeight f (Matrix.diagonal (compose π p)) p +
      edgeWeight f (Matrix.diagonal (compose π q)) q := by
  have hf := positive.det_pos
  have hp' := compose_pos π p hp πPositive pDet.ne'
  have hq' := compose_pos π q hq πPositive qDet.ne'
  have hp'' : 0 < (Matrix.diagonal (compose π p)).det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos (fun i _ => hp' i)
  have hq'' : 0 < (Matrix.diagonal (compose π q)).det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos (fun i _ => hq' i)
  rw [edgeWeight_expanded _ _ _ hf hp'' pDet, edgeWeight_expanded _ _ _ hf hq'' qDet]
  unfold logDet
  rw [rowMargin_descendants _ _ _ π hq margins.1, colMargin_descendants _ _ _ π hp margins.2]
  rw [descendants, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Real.log_mul (mul_pos pDet hf).ne' qDet.ne', Real.log_mul pDet.ne' hf.ne']
  rw [Matrix.det_diagonal, Matrix.det_diagonal,
    Real.log_prod (fun i _ => (hp' i).ne'), Real.log_prod (fun i _ => (hq' i).ne')]
  ring

/-- Subdivision of a lineage path preserves its sum of effective logDet lengths. -/
theorem edge_telescopes (f g h p q : Freq ι)
    (hf : 0 < f.det) (hg : 0 < g.det) (hh : 0 < h.det)
    (hp : 0 < p.det) (hq : 0 < q.det) :
    edgeWeight f h (p * q) = edgeWeight f g p + edgeWeight g h q := by
  have hpq : 0 < (p * q).det := by
    rw [Matrix.det_mul]
    exact mul_pos hp hq
  rw [edgeWeight_expanded _ _ _ hf hh hpq, edgeWeight_expanded _ _ _ hf hg hp,
    edgeWeight_expanded _ _ _ hg hh hq, Matrix.det_mul, Real.log_mul hp.ne' hq.ne']
  ring

/-- Matching probabilities and distance comparisons for the quartet formula. -/
theorem quartet_bias :
    matchProbability false false = (47 / 128 : ℝ) ∧
    matchProbability true true = (97 / 256 : ℝ) ∧
    matchProbability false true = (93 / 256 : ℝ) ∧
    (1 / 4 : ℝ) < matchProbability false true ∧
    jcFromMatch (matchProbability true true) <
      jcFromMatch (matchProbability false false) ∧
    jcFromMatch (matchProbability true true) <
      jcFromMatch (matchProbability false true) := by
  norm_num [matchProbability, jcFromMatch]
  constructor
  · exact Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  · exact Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)

end CoherentLogDetChallenge
