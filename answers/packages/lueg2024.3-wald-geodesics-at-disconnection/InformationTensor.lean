import InformationGeometry

noncomputable section
namespace WaldCorner
open Matrix

private theorem rotate_mul (U : Matrix.unitaryGroup (Fin 3) ℝ) (H K : Mat) :
    rotate U (H*K)=rotate U H*rotate U K := by
  have cancel : (U:Mat)*star (U:Mat)=1 := unitary.coe_mul_star_self U
  unfold rotate
  calc
    _ = star (U:Mat)*H*((U:Mat)*star (U:Mat))*K*(U:Mat) := by rw [cancel,mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

private theorem trace_rotate (U : Matrix.unitaryGroup (Fin 3) ℝ) (H : Mat) :
    (rotate U H).trace=H.trace := by
  have cancel : (U:Mat)*star (U:Mat)=1 := unitary.coe_mul_star_self U
  unfold rotate
  rw [Matrix.trace_mul_cycle,cancel,one_mul]

private theorem diagonalized_inv (x : Tri) (nz : ∀i,eig x i≠0) :
    rotate (basisU x) (covariance x)⁻¹=Matrix.diagonal (fun i => (eig x i)⁻¹) := by
  have det : IsUnit (covariance x).det := by
    rw [(cov_symm x).det_eq_prod_eigenvalues]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => nz i))
  have diag : rotate (basisU x) (covariance x)=Matrix.diagonal (eig x) := by
    simpa [rotate,basisU,eig,Function.comp_def] using (cov_symm x).star_mul_self_mul_eq_diagonal
  apply Matrix.left_inv_eq_left_inv (A:=Matrix.diagonal (eig x))
  · rw [←diag,←rotate_mul,Matrix.nonsing_inv_mul _ det]
    simp [rotate,unitary.coe_star_mul_self]
  · rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases eq : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,eq,nz]

/-- Evaluation of the published affine-invariant metric tensor in the
orthonormal eigenbasis of the actual three-taxon covariance. -/
theorem tensor_formula (x h : Tri) (nz : ∀i,eig x i≠0) :
    ((covariance x)⁻¹ * displacement h * (covariance x)⁻¹ * displacement h).trace =
    ∑i,∑j, (rotate (basisU x) (displacement h) i j)^2/(eig x i*eig x j) := by
  let R := rotate (basisU x) (displacement h)
  have herm : (displacement h).IsHermitian := (cov_symm h).sub Matrix.isHermitian_one
  have rstar : star R=R := by
    change star (star _ * displacement h * _)=_
    simp only [Matrix.star_mul,star_star,herm.eq]
    unfold R rotate
    noncomm_ring
  have sym (i j : Fin 3) : R j i=R i j := by
    have t := congrArg (fun M : Mat => M i j) rstar
    simpa [Matrix.star_apply] using t
  rw [←trace_rotate (basisU x)]
  simp only [rotate_mul,diagonalized_inv x nz]
  change (Matrix.diagonal (fun i => (eig x i)⁻¹)*R*Matrix.diagonal (fun i => (eig x i)⁻¹)*R).trace=_
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  let D : Mat := Matrix.diagonal (fun k => (eig x k)⁻¹)
  change (D*R*D) i j *R j i = R i j^2/(eig x i*eig x j)
  dsimp only [D]
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,sym i j]
  ring_nf

end WaldCorner
