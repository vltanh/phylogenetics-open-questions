module
public import MixtureRisk.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I]

theorem cov_sum (w t u : I → ℝ) (hw : law w) :
    2*cov w t u = ∑ i, ∑ j, w i*w j*(t i-t j)*(u i-u j) := by
  calc
    _ = ∑ i, ∑ j, (w i*(t i*u i)*w j - w i*t i*(w j*u j)
        - w i*u i*(w j*t j) + w i*(w j*(t j*u j))) := by
      simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hw.2,
        mul_one,one_mul]
      unfold cov mean
      ring
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem positive_cov (w t u : I → ℝ) (hw : law w)
    (order : ∀ i j, 0 ≤ (t i-t j)*(u i-u j))
    (i j : I) (wi : 0 < w i) (wj : 0 < w j)
    (strict : 0 < (t i-t j)*(u i-u j)) : 0 < cov w t u := by
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 2)
  rw [cov_sum w t u hw]
  have nn (a b : I) : 0 ≤ w a*w b*(t a-t b)*(u a-u b) := by
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (hw.1 a) (hw.1 b)) (order a b)
  apply sum_pos' (fun a _ => sum_nonneg fun b _ => nn a b)
  refine ⟨i,mem_univ _,sum_pos' (fun b _ => nn i b) ⟨j,mem_univ _,?_⟩⟩
  rw [mul_assoc]
  exact mul_pos (mul_pos wi wj) strict

theorem centered (w t u : I → ℝ) (A B : ℝ) (hw : law w) :
    mean w (fun i => (1-A*(t i-mean w t)) * (1-B*(u i-mean w u))) =
      1 + A*B*cov w t u := by
  calc
    _ = ∑ i, (w i*((1+A*mean w t)*(1+B*mean w u))
        - w i*t i*(A*(1+B*mean w u)) - w i*u i*(B*(1+A*mean w t))
        + w i*(t i*u i)*(A*B)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,hw.2]
      unfold cov mean
      ring

theorem expand_star (w t u : I → ℝ) (f : X × X × X → ℝ) :
    mean (star w t u) f =
      (∑ a : X, mean w (fun i => ∑ b : X, ∑ d : X, base (t i) (u i) a b d*f (a,b,d))) / q X := by
  simp only [mean,star,Fintype.sum_prod_type,div_mul_eq_mul_div,← sum_div,sum_mul,mul_sum,
    mul_assoc]
  apply congrArg (· / q X)
  apply sum_congr rfl
  intro a _
  rw [sum_comm (γ := I)]
  apply sum_congr rfl
  intro b _
  exact sum_comm

end MixtureRisk
