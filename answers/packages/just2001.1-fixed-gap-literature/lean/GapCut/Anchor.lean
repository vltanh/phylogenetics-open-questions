module
public import GapCut.Supports
@[expose] public noncomputable section
namespace GapCut
open Finset
open scoped Classical

variable {V E A : Type} [Fintype V] [Fintype E] (x y : V → A) (u v : E → V)

theorem rowSum (f : E → A → ℝ) :
    rows x y (fun a => ∑ e, f e a) = ∑ e, rows x y (f e) := by
  unfold rows
  simp_rw [← sum_add_distrib]
  rw [sum_comm]

theorem edge (i j : V) :
    rows x y (fun a => eqv (side x a i) (side x a j)) ≤
      2*(Fintype.card V : ℝ)*eqv (x i) (x j) +
      (((Fintype.card V : ℝ) - size x y (x i) + collide x y) +
       ((Fintype.card V : ℝ) - size x y (x j) + collide x y)) := by
  by_cases h : x i = x j
  · have t : ∀ a, eqv (side x a i) (side x a j) = 1 := by simp [side,eqv,h]
    simp only [t]
    simp only [h,eqv,ite_true,rows,sum_const,card_univ,nsmul_eq_mul]
    linarith [cap x y (x j)]
  have t : ∀ a, eqv (side x a i) (side x a j) =
      1 - eqv (x i) a - eqv (x j) a := by
    intro a
    by_cases hi : a = x i
    · subst a; simp [side,eqv,h,Ne.symm h]
    by_cases hj : a = x j
    · subst a; simp [side,eqv,h,Ne.symm h]
    simp [side,eqv,hi,hj,Ne.symm hi,Ne.symm hj]
  have q : 0 ≤ collide x y := sum_nonneg fun i _ => by unfold eqv; split <;> norm_num
  simp only [t,show eqv (x i) (x j) = 0 by simp [eqv,h]]
  simp only [size, rows, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith

theorem average (hc : cubic u v) :
    rows x y (fun a => uncut u v (side x a)) ≤
      2*(Fintype.card V : ℝ)*uncut u v x + 3*spread x y := by
  let f := fun i => (Fintype.card V : ℝ) - size x y (x i) + collide x y
  unfold uncut
  rw [rowSum]
  refine (sum_le_sum (s := univ) (fun e _ => edge x y (u e) (v e))).trans ?_
  rw [sum_add_distrib, ← mul_sum, hc f]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (budget x y) (by norm_num))

end GapCut
