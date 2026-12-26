module
public import LinkedNeutrality.Models
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I]

theorem complete_counts (m : X → I → ℕ) (n : ℕ) (c f : X → ℝ) (α : ℝ) (l h : I → ℝ)
    (inj : Function.Injective m) (degree : ∀ x, ∑ i, m x i = n)
    (hc : ∀ x, 0 < c x) (box : ∀ i, 0 ≤ l i ∧ l i < h i)
    (exactSize : ∀ z : I → ℝ, (∀ i, z i ∈ Set.Ioo (l i) (h i)) →
      mean (countsLaw m c (normalized z)) f = α * total (countsLaw m c (normalized z))) :
    ∀ x, f x = α := by
  let d : X → (I →₀ ℕ) := fun x => Finsupp.equivFunOnFinite.symm (m x)
  have di : Function.Injective d := Finsupp.equivFunOnFinite.symm.injective.comp inj
  let a := fun x => c x * (f x - α)
  have poly : (∑ x, MvPolynomial.monomial (d x) (a x) : MvPolynomial I ℝ) = 0 := by
    apply MvPolynomial.funext_set (fun i => Set.Ioo (l i) (h i))
      (fun i => Set.Ioo_infinite (box i).2)
    intro z hz
    have mem : ∀ i, z i ∈ Set.Ioo (l i) (h i) := fun i => hz i (Set.mem_univ _)
    have pos : 0 < total z := sum_pos (fun i _ => (box i).1.trans_lt (mem i).1) univ_nonempty
    have v := exactSize z mem
    unfold mean total at v
    rw [mul_sum, ← sub_eq_zero, ← sum_sub_distrib] at v
    rw [map_zero, MvPolynomial.eval_sum]
    calc
      _ = ∑ x, (countsLaw m c (normalized z) x * f x -
          α * countsLaw m c (normalized z) x) * total z ^ n := by
        apply sum_congr rfl
        intro x _
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        change c x * (f x - α) * (∏ i, z i ^ (m x i)) = _
        have scale : countsLaw m c (normalized z) x =
            c x * ((∏ i, z i ^ (m x i)) / total z ^ n) := by
          simp only [countsLaw, normalized, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, degree]
        rw [scale]
        field_simp
      _ = 0 := by rw [← sum_mul, v, zero_mul]
  intro x
  have v := congrArg (fun p : MvPolynomial I ℝ => p.coeff (d x)) poly
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, di.eq_iff,
    sum_ite_eq', mem_univ, ite_true, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at v
  exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (hc x).ne')

end LinkedNeutrality
