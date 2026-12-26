import PatternPruning.Generator

set_option autoImplicit false

namespace PatternPruning

open scoped Matrix

noncomputable def degreeProduct («λ» : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.X + Polynomial.C («λ» 0)
  | k+1 => (Polynomial.X + Polynomial.C («λ» (k+1))) * degreeProduct «λ» k

theorem degreeProduct_eq_range («λ» : ℕ → ℝ) (n : ℕ) :
    degreeProduct «λ» n = ∏ k ∈ Finset.range (n+1),
      (Polynomial.X + Polynomial.C («λ» k)) := by
  induction n with
  | zero => simp [degreeProduct]
  | succ n ih =>
      simp only [degreeProduct, ih, Finset.prod_range_succ, mul_comm]

theorem degreeProduct_eq_fin («λ» : ℕ → ℝ) (n : ℕ) :
    degreeProduct «λ» n = ∏ k : Fin (n+1),
      (Polynomial.X + Polynomial.C («λ» k)) := by
  rw [degreeProduct_eq_range, Finset.prod_range]

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Killing the top diagonal grade lowers the support by one entire level. -/
theorem shifted_support_lowers (Q : Matrix ι ι ℝ) (d : ι → ℕ) («λ» : ℕ → ℝ)
    (hdiag : ∀ i, Q i i = -«λ» (d i))
    (hupper : ∀ i j, i ≠ j → d i ≤ d j → Q i j = 0)
    (k : ℕ) (v : ι → ℝ) (hv : ∀ i, k < d i → v i = 0) :
    ∀ i, k ≤ d i → (v ᵥ* (Q + «λ» k • (1 : Matrix ι ι ℝ))) i = 0 := by
  intro i hi
  have hsum : (∑ j, v j * Q j i) = v i * Q i i := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      by_cases hj : k < d j
      · rw [hv j hj, zero_mul]
      · rw [hupper j i hji (by omega), mul_zero]
    · simp
  rw [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one]
  change (∑ j, v j * Q j i) + «λ» k * v i = 0
  rw [hsum, hdiag]
  by_cases hik : d i = k
  · rw [hik]
    ring
  · rw [hv i (by omega)]
    ring

/-- Degree n+1, rather than the cubic state-space dimension, suffices. -/
theorem vecMul_degreeProduct_zero (Q : Matrix ι ι ℝ) (d : ι → ℕ) («λ» : ℕ → ℝ)
    (hdiag : ∀ i, Q i i = -«λ» (d i))
    (hupper : ∀ i j, i ≠ j → d i ≤ d j → Q i j = 0)
    (n : ℕ) (v : ι → ℝ) (hv : ∀ i, n < d i → v i = 0) :
    v ᵥ* Polynomial.aeval Q (degreeProduct «λ» n) = 0 := by
  induction n generalizing v with
  | zero =>
      have hlower := shifted_support_lowers Q d «λ» hdiag hupper 0 v hv
      have hshift : Polynomial.aeval Q (degreeProduct «λ» 0) =
          Q + «λ» 0 • (1 : Matrix ι ι ℝ) := by
        simp [degreeProduct, Algebra.algebraMap_eq_smul_one]
      rw [hshift]
      funext i
      exact hlower i (Nat.zero_le _)
  | succ n ih =>
      have hlower := shifted_support_lowers Q d «λ» hdiag hupper (n+1) v hv
      have hshift : Polynomial.aeval Q
          (Polynomial.X + Polynomial.C («λ» (n+1))) =
          Q + «λ» (n+1) • (1 : Matrix ι ι ℝ) := by
        simp [Algebra.algebraMap_eq_smul_one]
      simp only [degreeProduct, map_mul, hshift]
      rw [← Matrix.vecMul_vecMul]
      apply ih
      intro i hi
      exact hlower i (by omega)

theorem graded_annihilator (Q : Matrix ι ι ℝ) (d : ι → ℕ) («λ» : ℕ → ℝ)
    (hdiag : ∀ i, Q i i = -«λ» (d i))
    (hupper : ∀ i j, i ≠ j → d i ≤ d j → Q i j = 0)
    (n : ℕ) (hd : ∀ i, d i ≤ n) :
    Polynomial.aeval Q (∏ k : Fin (n+1),
      (Polynomial.X + Polynomial.C («λ» k))) = 0 := by
  rw [← degreeProduct_eq_fin]
  apply Matrix.ext_of_single_vecMul
  intro i
  rw [Matrix.vecMul_zero]
  apply vecMul_degreeProduct_zero Q d «λ» hdiag hupper n
  intro j hj
  exact (not_lt_of_ge (hd j) hj).elim

end General

/-- The actual six-transition JC charged-coalescent generator satisfies the
small annihilating polynomial used by the exact edge algorithm. -/
theorem generator_annihilator (n : ℕ) (c r : ℝ) :
    Polynomial.aeval (generator n c r)
      (∏ k : Fin (n+1), (Polynomial.X + Polynomial.C (lambda c r k))) = 0 := by
  exact graded_annihilator (generator n c r) grade (lambda c r)
    (generator_diagonal n c r) (generator_upper_zero n c r) n grade_le

end PatternPruning
