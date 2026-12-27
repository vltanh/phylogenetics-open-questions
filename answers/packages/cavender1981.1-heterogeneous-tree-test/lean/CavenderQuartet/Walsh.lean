module
public import CavenderQuartet.Sign
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical


lemma diagonal (x y : Pattern) :
    (∏ i, (1+sign (x i)*sign (y i))) = if x = y then 16 else 0 := by
  by_cases h : x = y
  · subst y
    have g (i : Fin 4) : 1+sign (x i)*sign (x i) = 2 := by
      cases x i <;> norm_num [sign]
    norm_num [g]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (mem_univ i)
    cases e : x i <;> cases f : y i <;> simp [e,f,sign] at hi ⊢

lemma walsh (x y : Pattern) :
    1 + ∑ k, signProducts x k * signProducts y k =
      (if x = y then 8 else 0) + if (fun i => !(x i)) = y then 8 else 0 := by
  have e (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
  calc
    _ = ((∏ i, (1+sign (x i)*sign (y i))) +
          (∏ i, (1+sign (!(x i))*sign (y i)))) / 2 := by
      simp [e,Fin.sum_univ_succ,signProducts,Fin.prod_univ_four]
      ring
    _ = _ := by
      rw [diagonal,diagonal (fun i => !(x i)) y]
      split_ifs <;> norm_num

lemma inversion (L : Law) (h : isComplementSymmetric L) (x : Pattern) :
    (∑ y, L y) + ∑ k, signProducts x k * moments L k = 16 * L x := by
  calc
    _ = ∑ y, (1 + ∑ k, signProducts x k * signProducts y k) * L y := by
      simp only [moments,add_mul,one_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := univ (α := Fin 7))]
      simp only [mul_left_comm,mul_comm]
    _ = _ := by
      simp [walsh,add_mul,ite_mul,Finset.sum_add_distrib,h _]
      ring

lemma unique_law (L R : Law) (tot : ∑ x, L x = ∑ x, R x)
    (a : isComplementSymmetric L) (b : isComplementSymmetric R)
    (hm : moments L = moments R) : L = R := by
  funext x
  have e := inversion L a x
  rw [tot,hm,inversion R b] at e
  linarith

theorem law_eq_of_moments_eq (L R : Law) (hL : isLaw L) (hR : isLaw R)
    (hLSymm : isComplementSymmetric L) (hRSymm : isComplementSymmetric R)
    (hm : moments L = moments R) : L = R := by
  exact unique_law L R (hL.2.trans hR.2.symm) hLSymm hRSymm hm

end CavenderQuartet
