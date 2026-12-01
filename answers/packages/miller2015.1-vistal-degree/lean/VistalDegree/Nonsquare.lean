import Mathlib

/-!
The fresh-variable quadratic step used in the degree induction.
-/

noncomputable section
open Polynomial

namespace VistalDegree

variable {K : Type*} [Field K] [CharZero K]

/-- A polynomial square cannot equal `X²+a²` when `a` is nonzero. -/
theorem polynomial_sq_ne_X_sq_add {a : K} (ha : a ≠ 0) (p : K[X]) :
    p ^ 2 ≠ X ^ 2 + C (a ^ 2) := by
  intro h
  have hdeg : 2 * p.natDegree = 2 := by
    have hd := congrArg Polynomial.natDegree h
    simpa only [natDegree_pow, natDegree_X_pow_add_C] using hd
  have hpdeg : p.natDegree ≤ 1 := by omega
  obtain ⟨u, v, hp⟩ := exists_eq_X_add_C_of_natDegree_le_one hpdeg
  rw [hp] at h
  have hexpand : (C u * X + C v : K[X]) ^ 2 =
      C (u ^ 2) * X ^ 2 + C (2 * u * v) * X + C (v ^ 2) := by
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rw [hexpand] at h
  have h2 : u ^ 2 = 1 := by
    have hc := congrArg (fun q : K[X] => q.coeff 2) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    simpa using hc
  have h1 : 2 * u * v = 0 := by
    have hc := congrArg (fun q : K[X] => q.coeff 1) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    simpa using hc
  have h0 : v ^ 2 = a ^ 2 := by
    have hc := congrArg (fun q : K[X] => q.coeff 0) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    simpa using hc
  have hu : u ≠ 0 := by
    intro hu0
    simp [hu0] at h2
  have hv : v = 0 :=
    (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hu)
  have ha2 : a ^ 2 = 0 := by simpa [hv] using h0.symm
  exact ha (sq_eq_zero_iff.mp ha2)

/-- The same nonsquare statement in the actual rational-function field. -/
theorem ratFunc_sq_ne_X_sq_add {a : K} (ha : a ≠ 0) (r : RatFunc K) :
    r ^ 2 ≠ algebraMap K[X] (RatFunc K) (X ^ 2 + C (a ^ 2)) := by
  intro hr
  have hint : IsIntegral K[X] (r ^ 2) := by
    rw [hr]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (R := K[X]) (K := RatFunc K) (n := 2) (by norm_num) hint
  have hpoly : p ^ 2 = X ^ 2 + C (a ^ 2) := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa only [map_pow, hp] using hr
  exact polynomial_sq_ne_X_sq_add ha p hpoly

/-- The quadratic whose root performs one fresh radial fold is irreducible. -/
theorem fresh_quadratic_irreducible {a : K} (ha : a ≠ 0) :
    Irreducible (X ^ 2 - C
      (algebraMap K[X] (RatFunc K) (X ^ 2 + C (a ^ 2))) : (RatFunc K)[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp only [natDegree_X_pow_sub_C, Finset.mem_Icc]
    omega
  · intro r hr
    have heq : r ^ 2 =
        algebraMap K[X] (RatFunc K) (X ^ 2 + C (a ^ 2)) := by
      simpa only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hr
    exact ratFunc_sq_ne_X_sq_add ha r heq

end VistalDegree
end
