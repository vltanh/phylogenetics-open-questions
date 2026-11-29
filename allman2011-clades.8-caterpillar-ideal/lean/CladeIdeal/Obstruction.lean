module
public import CladeIdeal.Normal
public import Mathlib.Algebra.BigOperators.Fin

/-! A point satisfying every quadratic invariant but failing a cubic. -/
@[expose] public section

namespace CladeIdeal
open MvPolynomial
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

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
      X_pow_eq_monomial, X, monomial_pow, monomial_mul_monomial, coeff_monomial,
      Finsupp.ext_iff, Fin.forall_fin_succ]

private theorem rectangle_product (i j : Fin 12) :
    rectangle (monomials i * monomials j) = badPoint i * badPoint j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rectangle, monomials, badPoint, Fin.sum_univ_succ, lcoeff_apply,
      X_pow_eq_monomial, X, monomial_pow, monomial_mul_monomial, coeff_monomial,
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

/-- Affine polynomials, including a constant term. -/
def affineSpace (n : ℕ) : Submodule ℚ (MvPolynomial (Fin n) ℚ) :=
  Submodule.span ℚ ({1} ∪ Set.range X)

private theorem affine_one (n : ℕ) : (1 : MvPolynomial (Fin n) ℚ) ∈ affineSpace n :=
  Submodule.subset_span (Or.inl rfl)

private theorem affine_X (n : ℕ) (i : Fin n) :
    (X i : MvPolynomial (Fin n) ℚ) ∈ affineSpace n :=
  Submodule.subset_span (Or.inr ⟨i, rfl⟩)

private theorem affine_C_mul_X (n : ℕ) (a : ℚ) (i : Fin n) :
    C a * X i ∈ affineSpace n := by
  simpa [Algebra.smul_def] using (affineSpace n).smul_mem a (affine_X n i)

private theorem affine_le_quadratic (n : ℕ) : affineSpace n ≤ quadraticSpace n := by
  apply Submodule.span_mono
  intro p hp
  exact Or.inl hp

private theorem quadratic_product_X (n : ℕ) (i j : Fin n) :
    (X i * X j : MvPolynomial (Fin n) ℚ) ∈ quadraticSpace n :=
  Submodule.subset_span (Or.inr ⟨(i,j), rfl⟩)

theorem affine_product_quadratic (n : ℕ) (p q : MvPolynomial (Fin n) ℚ)
    (hp : p ∈ affineSpace n) (hq : q ∈ affineSpace n) :
    p * q ∈ quadraticSpace n := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
      rcases hp with (hp | ⟨i, rfl⟩)
      · have he : p = 1 := hp
        simpa [he] using affine_le_quadratic n hq
      · induction hq using Submodule.span_induction with
        | mem q hq =>
            rcases hq with (hq | ⟨j, rfl⟩)
            · have he : q = 1 := hq
              simpa [he] using affine_le_quadratic n (affine_X n i)
            · exact quadratic_product_X n i j
        | zero => simp
        | add a b ha hb iha ihb =>
            simpa [mul_add] using (quadraticSpace n).add_mem iha ihb
        | smul a b hb ih =>
            simpa [mul_smul_comm] using (quadraticSpace n).smul_mem a ih
  | zero => simp
  | add a b ha hb iha ihb =>
      simpa [add_mul] using (quadraticSpace n).add_mem iha ihb
  | smul a b hb ih =>
      simpa [smul_mul_assoc] using (quadraticSpace n).smul_mem a ih

theorem quadratic_map_of_affine {n k : ℕ}
    (φ : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin k) ℚ)
    (hφ : ∀ i, φ (X i) ∈ affineSpace k)
    (p : MvPolynomial (Fin n) ℚ) (hp : p ∈ quadraticSpace n) :
    φ p ∈ quadraticSpace k := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hp
      rcases hp with ((rfl | ⟨i, rfl⟩) | ⟨⟨i,j⟩, rfl⟩)
      · simpa using affine_le_quadratic k (affine_one k)
      · exact affine_le_quadratic k (hφ i)
      · simpa using affine_product_quadratic k _ _ (hφ i) (hφ j)
  | zero => simp
  | add a b ha hb iha ihb => simpa using (quadraticSpace k).add_mem iha ihb
  | smul a b hb ih => simpa using (quadraticSpace k).smul_mem a ih

theorem linear_clades_affine (i : Fin 25) : linearClades i ∈ affineSpace 12 := by
  fin_cases i <;> simp only [linearClades, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.empty_val, Fin.reduceFinMk]
  all_goals repeat' first
    | apply Submodule.add_mem
    | exact affine_one 12
    | apply affine_C_mul_X

def cladeQuadraticInvariants : Set P25 :=
  {p | p ∈ quadraticSpace 25 ∧ cladeParam p = 0}

theorem clade_quadratics_vanish (p : P25) (hp : p ∈ cladeQuadraticInvariants) :
    badEval (linearMap p) = 0 := by
  apply quadratic_invariants_vanish_at_bad_point
  constructor
  · apply quadratic_map_of_affine linearMap _ p hp.1
    intro i
    simpa [linearMap] using linear_clades_affine i
  · have h := hp.2
    rwa [cladeParam_factor] at h

theorem clade_cubic_not_in_quadratic_ideal :
    coordinateMap (graphGenerators 5) ∉ Ideal.span cladeQuadraticInvariants := by
  intro h
  have hs : Ideal.span cladeQuadraticInvariants ≤
      RingHom.ker (badEval.comp linearMap).toRingHom := by
    rw [Ideal.span_le]
    intro p hp
    exact clade_quadratics_vanish p hp
  have hz : badEval (linearMap (coordinateMap (graphGenerators 5))) = 0 := hs h
  have hsec := DFunLike.congr_fun coordinate_section (graphGenerators 5)
  change linearMap (coordinateMap (graphGenerators 5)) = graphGenerators 5 at hsec
  rw [hsec, cubic_separates] at hz
  norm_num at hz

theorem clade_kernel_not_generated_by_quadratics :
    RingHom.ker cladeParam.toRingHom ≠ Ideal.span cladeQuadraticInvariants := by
  intro h
  have hg : coordinateMap (graphGenerators 5) ∈ RingHom.ker cladeParam.toRingHom := by
    change cladeParam (coordinateMap (graphGenerators 5)) = 0
    rw [cladeParam_factor]
    have hsec := DFunLike.congr_fun coordinate_section (graphGenerators 5)
    change linearMap (coordinateMap (graphGenerators 5)) = graphGenerators 5 at hsec
    change normalParam (linearMap (coordinateMap (graphGenerators 5))) = 0
    rw [hsec]
    exact graph_generator_vanishes 5
  rw [h] at hg
  exact clade_cubic_not_in_quadratic_ideal hg

end
end CladeIdeal
