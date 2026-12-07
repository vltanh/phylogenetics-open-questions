import MixtureGapMAP.Defs

open scoped BigOperators

namespace MixtureGapMAP

theorem component_hankel_det {K : Type*} [Fintype K] [DecidableEq K]
    (a r : K → ℝ) (order : K ≃ Fin (Fintype.card K))
    (ha : ∀ k, 0 < a k) (hr : ∀ k, 0 ≤ r k ∧ r k < 1)
    (distinct : Function.Injective r) :
    (gapScoreHankel a r (fun k => (order k).val)).det ≠ 0 := by
  classical
  let rates := r ∘ order.symm
  let d := fun k => a (order.symm k) * (1 - rates k)
  let V := Matrix.vandermonde rates
  have hV : V.det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (distinct.comp order.symm.injective)
  have hD : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro k _
    exact (mul_pos (ha _) (sub_pos.mpr (hr _).2)).ne'
  have factor :
      Matrix.reindex order order (gapScoreHankel a r (fun k => (order k).val)) =
        V.transpose * Matrix.diagonal d * V := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, gapScoreHankel, Equiv.apply_symm_apply,
      completed, tail]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [← order.symm.sum_comp (fun k => (a k * (1 - r k)) * r k ^ (i.val + j.val))]
    apply Finset.sum_congr rfl
    intro k _
    unfold V d rates
    simp only [Matrix.vandermonde_apply, Function.comp_apply, pow_add]
    ring
  rw [← Matrix.det_reindex_self order, factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hV hD) hV

end MixtureGapMAP
