import Mathlib

set_option autoImplicit false

namespace PatternPruning

noncomputable section

open scoped BigOperators

/-- Multiplying a Lagrange basis polynomial by its missing linear factor
recovers a scalar multiple of the nodal polynomial. -/
theorem linear_mul_lagrange_basis {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) (i : ι) (hi : i ∈ s) :
    (Polynomial.X - Polynomial.C (v i)) * Lagrange.basis s v i =
      Polynomial.C (Lagrange.nodalWeight s v i) * Lagrange.nodal s v := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    ← Lagrange.nodal_erase_eq_nodal_div hi,
    Lagrange.nodal_eq_mul_nodal_erase hi]
  ring

section Algebra

variable {A ι : Type*} [Ring A] [Algebra ℝ A]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem sum_lagrange_evaluations (Q : A) (v : ι → ℝ)
    (hv : Function.Injective v) :
    (∑ i, Polynomial.aeval Q (Lagrange.basis Finset.univ v i)) = 1 := by
  have h := congrArg (Polynomial.aeval Q)
    (Lagrange.sum_basis (s := Finset.univ) (v := v)
      hv.injOn Finset.univ_nonempty)
  simpa only [map_sum, map_one] using h

/-- The evaluated Lagrange factors are right eigenvectors for multiplication
by Q. No choice of eigenbasis or diagonalization is assumed. -/
theorem lagrange_evaluation_eigen (Q : A) (v : ι → ℝ)
    (hzero : Polynomial.aeval Q (Lagrange.nodal Finset.univ v) = 0) (i : ι) :
    Q * Polynomial.aeval Q (Lagrange.basis Finset.univ v i) =
      v i • Polynomial.aeval Q (Lagrange.basis Finset.univ v i) := by
  have h := congrArg (Polynomial.aeval Q)
    (linear_mul_lagrange_basis Finset.univ v i (Finset.mem_univ i))
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    hzero, mul_zero] at h
  rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, sub_eq_zero] at h
  exact h

end Algebra

section Exponential

variable {A ι : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAlgebra ℚ A] [CompleteSpace A]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Exponentiation preserves the scalar intertwining relation. -/
theorem exp_mul_of_eigen (Q P : A) (x t : ℝ) (hQP : Q * P = x • P) :
    NormedSpace.exp (t • Q) * P = Real.exp (t * x) • P := by
  have h : SemiconjBy P (algebraMap ℝ A (t * x)) (t • Q) := by
    change P * algebraMap ℝ A (t * x) = (t • Q) * P
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_mul_assoc, hQP, smul_smul]
  have he := h.exp_right
  change P * NormedSpace.exp (algebraMap ℝ A (t * x)) =
    NormedSpace.exp (t • Q) * P at he
  rw [← NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := A),
    ← Real.exp_eq_exp_ℝ] at he
  simpa only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] using he.symm

/-- A square-free annihilating polynomial yields an exact finite exponential
formula. This proves equality to the actual analytic exponential. -/
theorem exp_eq_lagrange_sum (Q : A) (v : ι → ℝ)
    (hv : Function.Injective v)
    (hzero : Polynomial.aeval Q (Lagrange.nodal Finset.univ v) = 0) (t : ℝ) :
    NormedSpace.exp (t • Q) =
      ∑ i, Real.exp (t * v i) •
        Polynomial.aeval Q (Lagrange.basis Finset.univ v i) := by
  calc
    NormedSpace.exp (t • Q) = NormedSpace.exp (t • Q) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (t • Q) *
        ∑ i, Polynomial.aeval Q (Lagrange.basis Finset.univ v i) := by
      rw [sum_lagrange_evaluations Q v hv]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact exp_mul_of_eigen Q _ (v i) t (lagrange_evaluation_eigen Q v hzero i)

end Exponential

/-- The degree-n polynomial used to propagate a population edge. -/
def spectralPolynomial (n : ℕ) («λ» : Fin (n+1) → ℝ) (t : ℝ) : Polynomial ℝ :=
  ∑ i, Polynomial.C (Real.exp (-«λ» i * t)) *
    Lagrange.basis Finset.univ (fun j => -«λ» j) i

theorem spectralPolynomial_natDegree_le (n : ℕ) («λ» : Fin (n+1) → ℝ)
    («hλ» : Function.Injective «λ») (t : ℝ) :
    (spectralPolynomial n «λ» t).natDegree ≤ n := by
  have hv : Function.Injective (fun j => -«λ» j) := by
    intro i j h
    exact «hλ» (neg_injective h)
  unfold spectralPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  calc
    _ ≤ (Lagrange.basis Finset.univ (fun j => -«λ» j) i).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ = n := by
      rw [Lagrange.natDegree_basis hv.injOn (Finset.mem_univ i)]
      simp

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
theorem matrix_exp_eq_lagrange_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (n : ℕ) («λ» : Fin (n+1) → ℝ)
    («hλ» : Function.Injective «λ»)
    (hzero : Polynomial.aeval Q
      (∏ k : Fin (n+1), (Polynomial.X + Polynomial.C («λ» k))) = 0) (t : ℝ) :
    NormedSpace.exp (t • Q) =
      ∑ i, Real.exp (-«λ» i * t) • Polynomial.aeval Q
        (Lagrange.basis Finset.univ (fun j => -«λ» j) i) := by
  have hv : Function.Injective (fun j => -«λ» j) := by
    intro i j h
    exact «hλ» (neg_injective h)
  have hz : Polynomial.aeval Q
      (Lagrange.nodal Finset.univ (fun j => -«λ» j)) = 0 := by
    simpa only [Lagrange.nodal, map_neg, sub_neg_eq_add] using hzero
  have h := exp_eq_lagrange_sum Q (fun j => -«λ» j) hv hz t
  have hscalar (i : Fin (n+1)) : t * -«λ» i = -«λ» i * t := mul_comm _ _
  simpa only [hscalar] using h

/-- The exact edge operator is polynomial evaluation, with n+1 scalar
exponentials. Sparse Horner application need not form a dense matrix. -/
theorem spectralPolynomial_evaluates_to_exp {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (n : ℕ) («λ» : Fin (n+1) → ℝ)
    («hλ» : Function.Injective «λ»)
    (hzero : Polynomial.aeval Q
      (∏ k : Fin (n+1), (Polynomial.X + Polynomial.C («λ» k))) = 0) (t : ℝ) :
    Polynomial.aeval Q (spectralPolynomial n «λ» t) = NormedSpace.exp (t • Q) := by
  rw [matrix_exp_eq_lagrange_sum Q n «λ» «hλ» hzero t]
  simp only [spectralPolynomial, map_sum, map_mul, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

end

end PatternPruning
