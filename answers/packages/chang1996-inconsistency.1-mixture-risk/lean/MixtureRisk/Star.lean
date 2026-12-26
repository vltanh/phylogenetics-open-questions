module
public import MixtureRisk.Kernel
public import MixtureRisk.Moments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]

theorem star_law (X : Type) [Fintype X] [Nonempty X] (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    law (star (X := X) w t u) := by
  constructor
  · intro x
    exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw.1 i)
      (mul_nonneg ((row_law _ (ht i) x.1).1 x.2.1) ((row_law _ (hu i) x.1).1 x.2.2)))
      (alphabet_pos X).le
  · have norm (a : X) (i : I) : ∑ b : X, ∑ d : X, base (t i) (u i) a b d = 1 := by
      simp only [base, ← mul_sum, (row_law _ (hu i) a).2, mul_one, (row_law _ (ht i) a).2]
    have mass := expand_star w t u (fun _ : X × X × X => 1)
    simp only [mul_one, norm, mean, hw.2, sum_const, card_univ, nsmul_eq_mul] at mass
    exact mass.trans (div_self (alphabet_pos X).ne')

omit [Nonempty X] in
private theorem average (w t : I → ℝ) (hw : law w) (a b : X) :
    (∑ i, w i * K (t i) a b) = K (mean w t) a b := by
  by_cases e : a = b <;>
    simp [K,e,mean,mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div, mul_sub,
      sum_sub_distrib, hw.2]

omit [Nonempty X] in
private theorem first (p : X × X × X → ℝ) (a b : X) :
    marginal p (fun x => (x.1,x.2.1)) (a,b) = ∑ d, p (a,b,d) := by
  simp only [marginal,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · rw [sum_eq_single_of_mem b (mem_univ _)]
    · simp
    · intro y _ hy
      simp [hy]
  · intro y _ hy
    simp [hy]

omit [Nonempty X] in
private theorem second (p : X × X × X → ℝ) (a d : X) :
    marginal p (fun x => (x.1,x.2.2)) (a,d) = ∑ b, p (a,b,d) := by
  simp only [marginal,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp
  · intro y _ hy
    simp [hy]

theorem star_marginals (X : Type) [Fintype X] [Nonempty X] (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    marginal (star (X := X) w t u) (fun x => (x.1,x.2.1)) = joint (mean w t) ∧
    marginal (star (X := X) w t u) (fun x => (x.1,x.2.2)) = joint (mean w u) := by
  constructor
  · funext ⟨a,b⟩
    rw [first]
    have row (i : I) := (row_law _ (hu i) a).2
    simp only [star,mean,base,← sum_div]
    rw [sum_comm]
    simp only [← mul_sum,row,mul_one,average w t hw,joint,mean]
  · funext ⟨a,d⟩
    rw [second]
    have row (i : I) := (row_law _ (ht i) a).2
    simp only [star,mean,base,← sum_div]
    rw [sum_comm]
    simp only [← mul_sum,← sum_mul,row,one_mul,average w u hw,joint,mean]

end MixtureRisk
