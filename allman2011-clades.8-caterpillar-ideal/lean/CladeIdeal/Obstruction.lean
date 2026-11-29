module
public import CladeIdeal.Normal

/-! A point satisfying every quadratic invariant but failing a cubic. -/
@[expose] public section

namespace CladeIdeal
open MvPolynomial
noncomputable section

def badPoint : Fin 12 → ℚ := ![0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]
def badEval : P12 →ₐ[ℚ] ℚ := aeval badPoint

/-- The span of constant, linear and quadratic monomials. -/
def quadraticSpace (n : ℕ) : Submodule ℚ (MvPolynomial (Fin n) ℚ) :=
  Submodule.span ℚ ({1} ∪ Set.range X ∪
    Set.range (fun ij : Fin n × Fin n => X ij.1 * X ij.2))

/-- Sum the coefficients in the 3 by 3 rectangle with z-exponent zero. -/
def rectangle : P3 →ₗ[ℚ] ℚ :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    lcoeff ℚ (Finsupp.single 0 a.val + Finsupp.single 1 b.val)

private theorem rectangle_one : rectangle (1 : P3) = 1 := by
  norm_num [rectangle, Fin.sum_univ_succ, lcoeff_apply, one_def,
    coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ]

private theorem rectangle_variable (i : Fin 12) :
    rectangle (monomials i) = badPoint i := by
  fin_cases i <;>
    norm_num [rectangle, monomials, badPoint, Fin.sum_univ_succ, lcoeff_apply,
      X_pow_eq_monomial, X, monomial_mul_monomial, coeff_monomial,
      Finsupp.ext_iff, Fin.forall_fin_succ]

private theorem rectangle_product (i j : Fin 12) :
    rectangle (monomials i * monomials j) = badPoint i * badPoint j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rectangle, monomials, badPoint, Fin.sum_univ_succ, lcoeff_apply,
      X_pow_eq_monomial, X, monomial_mul_monomial, coeff_monomial,
      Finsupp.ext_iff, Fin.forall_fin_succ]

theorem quadratic_functional (p : P12) (hp : p ∈ quadraticSpace 12) :
    rectangle (normalParam p) = badEval p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hp
      rcases hp with ((rfl | ⟨i, rfl⟩) | ⟨⟨i,j⟩, rfl⟩)
      · simpa using rectangle_one
      · simpa [normalParam, badEval] using rectangle_variable i
      · simpa [normalParam, badEval] using rectangle_product i j
  | zero => simp
  | add p q hp hq ihp ihq => simp [map_add, ihp, ihq]
  | smul r p hp ih => simp [map_smul, ih]

def quadraticInvariants : Set P12 :=
  {p | p ∈ quadraticSpace 12 ∧ normalParam p = 0}

theorem quadratic_invariants_vanish_at_bad_point (p : P12)
    (hp : p ∈ quadraticInvariants) : badEval p = 0 := by
  have h := quadratic_functional p hp.1
  simpa [hp.2] using h.symm

theorem cubic_separates : badEval (graphGenerators 5) = -1 := by
  norm_num [badEval, badPoint, graphGenerators]

theorem cubic_not_in_quadratic_ideal :
    graphGenerators 5 ∉ Ideal.span quadraticInvariants := by
  intro h
  have hs : Ideal.span quadraticInvariants ≤ RingHom.ker badEval.toRingHom := by
    rw [Ideal.span_le]
    intro p hp
    exact quadratic_invariants_vanish_at_bad_point p hp
  have hz : badEval (graphGenerators 5) = 0 := hs h
  rw [cubic_separates] at hz
  norm_num at hz

theorem normal_kernel_not_generated_by_quadratics :
    RingHom.ker normalParam.toRingHom ≠ Ideal.span quadraticInvariants := by
  intro h
  have hg : graphGenerators 5 ∈ RingHom.ker normalParam.toRingHom :=
    graph_generator_vanishes 5
  rw [h] at hg
  exact cubic_not_in_quadratic_ideal hg

end
end CladeIdeal
