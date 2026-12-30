module

public import Mathlib

@[expose] public section

namespace LogDetInterval

open scoped BigOperators Matrix.Norms.Operator

variable {m : Type*} [Fintype m] [DecidableEq m]

private noncomputable def entry (i j : m) : Matrix m m ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun A => by
      change ‖A i j‖ ≤ 1 * ‖A‖
      simpa using Matrix.norm_apply_le_linfty_opNorm A i j)

set_option backward.isDefEq.respectTransparency false in
private theorem entry_deriv_zero (A : Matrix m m ℝ) (i j : m) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A)) i j) (A i j) 0 := by
  have h := hasDerivAt_exp_smul_const A (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at h
  exact (entry i j).hasFDerivAt.comp_hasDerivAt (x := 0) h

private theorem der_coeff (A : Matrix m m ℝ) (σ : Equiv.Perm m) :
    ∑ i : m, (∏ j ∈ Finset.univ.erase i, (1 : Matrix m m ℝ) (σ j) j) • A (σ i) i =
      if σ = 1 then Matrix.trace A else 0 := by
  classical
  by_cases he : σ = 1
  · subst σ
    simp [Matrix.trace, Matrix.one_apply]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro i _
    have moved : ∃ j, σ j ≠ j := by
      by_contra! h
      apply he
      ext j
      exact h j
    have other : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_cases hi : σ i = i
      · obtain ⟨j, hj⟩ := moved
        exact ⟨j, fun e => hj (by rwa [e]), hj⟩
      · use σ i, hi
        intro e
        exact hi (σ.injective e)
    obtain ⟨j, hji, hj⟩ := other
    have hprod := Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      (f := fun j => (1 : Matrix m m ℝ) (σ j) j) (by simp [Matrix.one_apply, hj])
    rw [hprod, zero_smul]

private theorem det_deriv_zero (A : Matrix m m ℝ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A)).det) (Matrix.trace A) 0 := by
  classical
  have h (σ : Equiv.Perm m) : HasDerivAt
      (fun t : ℝ => ∏ i : m, (NormedSpace.exp (t • A)) (σ i) i)
      (if σ = 1 then Matrix.trace A else 0) 0 := by
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i t => (NormedSpace.exp (t • A)) (σ i) i)
      (fun i _ => entry_deriv_zero A (σ i) i)
    simpa only [zero_smul, NormedSpace.exp_zero, der_coeff] using hprod
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun σ : Equiv.Perm m => fun _ =>
    (h σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
  convert hs using 1
  · funext t
    rw [Matrix.det_apply']
  · simp [mul_ite]

theorem det_exp_trace (A : Matrix m m ℝ) :
    (NormedSpace.exp A).det = Real.exp (Matrix.trace A) := by
  let f : ℝ → ℝ := fun t => (NormedSpace.exp (t • A)).det
  let a : ℝ := Matrix.trace A
  have fadd (x y : ℝ) : f (x + y) = f x * f y := by
    have hcomm : Commute (x • A) (y • A) := by
      rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm x y]
    dsimp [f]
    rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm, Matrix.det_mul]
  have df (t : ℝ) : HasDerivAt f (a * f t) t := by
    have h := (det_deriv_zero A).mul_const (f t)
    have h' : HasDerivAt (fun u => f (u - t) * f t) (a * f t) t := by
      have hh : HasDerivAt (fun u => f u * f t) (a * f t) (t - t) := by
        simpa [f, a] using h
      exact HasDerivAt.comp_sub_const t t hh
    convert h' using 1
    funext u
    rw [← fadd, sub_add_cancel]
  let g : ℝ → ℝ := fun t => Real.exp (-a * t) * f t
  have dg (t : ℝ) : HasDerivAt g 0 t := by
    have hlin : HasDerivAt (fun t : ℝ => -a * t) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h := hlin.exp.mul (df t)
    convert h using 1 <;> ring
  have he := is_const_of_deriv_eq_zero
    (f := g) (fun t => (dg t).differentiableAt) (fun t => (dg t).deriv) 1 0
  change Real.exp (-a * 1) * f 1 = Real.exp (-a * 0) * f 0 at he
  have fzero : f 0 = 1 := by simp [f]
  rw [fzero, mul_zero, Real.exp_zero, mul_one, mul_one, Real.exp_neg, inv_mul_eq_iff_eq_mul₀
    (Real.exp_ne_zero a), mul_one] at he
  simpa [f, a] using he

end LogDetInterval
