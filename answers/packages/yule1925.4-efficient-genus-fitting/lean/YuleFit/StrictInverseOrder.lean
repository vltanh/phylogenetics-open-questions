module
public import YuleFit.Defs
@[expose] public noncomputable section
namespace YuleFit
open Matrix Unitary

lemma unitary_conjugate_posDef (U : unitary Mat) (M : Mat) :
    (conjStarAlgAut ℝ Mat U M).PosDef ↔ M.PosDef := by
  simpa only [conjStarAlgAut_apply,coe_star] using
    (isUnit_coe (U := U)).posDef_star_right_conjugate_iff (x := M)

/-- Diagonalization of the whitened information, exactly as in the manuscript. -/
lemma one_sub_inverse_posDef (M : Mat) (hM : M.IsHermitian) (h : (M-1).PosDef) :
    (1-M⁻¹).PosDef := by
  let E := conjStarAlgAut ℝ Mat (star hM.eigenvectorUnitary)
  have eM : E M=diagonal hM.eigenvalues := by
    simpa only [E,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hM.conjStarAlgAut_star_eigenvectorUnitary
  have hd : (diagonal (fun i => hM.eigenvalues i-1)).PosDef := by
    have ep := (unitary_conjugate_posDef (star hM.eigenvectorUnitary) (M-1)).2 h
    change (E (M-1)).PosDef at ep
    rw [map_sub,map_one,eM,← diagonal_one,diagonal_sub] at ep
    exact ep
  have hp : ∀ i,1<hM.eigenvalues i := by
    intro i
    have := (posDef_diagonal_iff.mp hd) i
    linarith
  have di : (diagonal hM.eigenvalues)⁻¹=diagonal (fun i => (hM.eigenvalues i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases ij : i=j
    · subst j
      simp only [diagonal_apply_eq,Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (by linarith [hp i])
    · simp only [diagonal_apply_ne _ ij,Matrix.one_apply_ne ij]
  have eInv : E M⁻¹=(E M)⁻¹ := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using map_ringInverse E M
  apply (unitary_conjugate_posDef (star hM.eigenvectorUnitary) (1-M⁻¹)).1
  change (E (1-M⁻¹)).PosDef
  rw [map_sub,map_one,eInv,eM,di,← diagonal_one,diagonal_sub]
  apply Matrix.PosDef.diagonal
  intro i
  have pos : 0<hM.eigenvalues i := by linarith [hp i]
  exact sub_pos.mpr ((inv_lt_one₀ pos).mpr (hp i))

open scoped MatrixOrder in
/-- Whiten by the positive square root, diagonalize, then transform back by congruence. -/
lemma strict_inverse_order (A B : Mat) (hB : B.PosDef) (hAB : (A-B).PosDef) :
    (B⁻¹-A⁻¹).PosDef := by
  let S := CFC.sqrt B
  have hS : S.PosDef := (CFC.sqrt_nonneg B).posSemidef.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff B hB.posSemidef.nonneg).mpr hB.isUnit)
  have ss : S*S=B := by simpa only [pow_two,S] using CFC.sq_sqrt B hB.posSemidef.nonneg
  have symm : S.transpose=S := hS.1.isSymm
  have wsymm : S⁻¹.transpose=S⁻¹ := by rw [transpose_nonsing_inv,symm]
  have sw : S*S⁻¹=1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have ws : S⁻¹*S=1 := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  let D := S⁻¹*A*S⁻¹
  have unitW : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS.isUnit
  have whiten : S⁻¹*B*S⁻¹=1 := by
    rw [← ss,← Matrix.mul_assoc,ws,Matrix.one_mul,sw]
  have hd : (D-1).PosDef := by
    have hc := (unitW.posDef_star_right_conjugate_iff (x := A-B)).2 hAB
    have starW : star S⁻¹=S⁻¹ := by rw [Matrix.star_eq_conjTranspose]; exact hS.inv.1
    rw [starW,Matrix.mul_sub,Matrix.sub_mul,whiten] at hc
    exact hc
  have hA : A.PosDef := by
    have := hAB.add hB
    simpa only [sub_add_cancel] using this
  have hD : D.PosDef := by
    have starW : star S⁻¹=S⁻¹ := by rw [Matrix.star_eq_conjTranspose]; exact hS.inv.1
    simpa only [starW,D] using (unitW.posDef_star_right_conjugate_iff (x := A)).2 hA
  have dinv : D⁻¹=S*A⁻¹*S := by
    apply Matrix.inv_eq_right_inv
    have ai : A*A⁻¹=1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
    change (S⁻¹*A*S⁻¹)*(S*A⁻¹*S)=1
    calc
      _ = S⁻¹*A*(S⁻¹*S)*A⁻¹*S := by noncomm_ring
      _ = 1 := by
        rw [ws,Matrix.mul_one]
        calc _ = S⁻¹*(A*A⁻¹)*S := by noncomm_ring
             _ = 1 := by rw [ai,Matrix.mul_one,ws]
  have positive := one_sub_inverse_posDef D hD.1 hd
  have hc := (unitW.posDef_star_right_conjugate_iff (x := 1-D⁻¹)).2 positive
  have starW : star S⁻¹=S⁻¹ := by rw [Matrix.star_eq_conjTranspose]; exact hS.inv.1
  rw [starW,Matrix.mul_sub,Matrix.sub_mul,dinv] at hc
  have binv : B⁻¹=S⁻¹*S⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← ss]
    calc _ = S*(S*S⁻¹)*S⁻¹ := by noncomm_ring
         _ = 1 := by rw [sw,Matrix.mul_one,sw]
  have cancel : S⁻¹*(S*A⁻¹*S)*S⁻¹=A⁻¹ := by
    calc
      _ = (S⁻¹*S)*A⁻¹*(S*S⁻¹) := by noncomm_ring
      _ = _ := by rw [ws,sw,Matrix.one_mul,Matrix.mul_one]
  simpa only [Matrix.mul_one,cancel,← binv] using hc

end YuleFit
