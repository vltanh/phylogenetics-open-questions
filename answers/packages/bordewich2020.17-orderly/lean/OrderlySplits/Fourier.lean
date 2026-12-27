module
public import OrderlySplits.Characters
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset
variable {h : ℕ} {s t x y : Cube h}

def transform (f : Cube h → ℝ) (s : Cube h) : ℝ := ∑ x, chi s x * f x

theorem invert (f : Cube h → ℝ) (x : Cube h) :
    ∑ s, chi s x * transform f s = Fintype.card (Cube h) * f x := by
  simp only [transform,mul_sum,← mul_assoc]
  rw [sum_comm]
  have w (y : Cube h) : ∑ s, chi s x * chi s y * f y =
      if x = y then (Fintype.card (Cube h) : ℝ) * f y else 0 := by
    simp only [← sum_mul,chi_symm _ x,chi_symm _ y,chi_inner]
    split <;> simp
  simp only [w,sum_ite_eq,mem_univ,ite_true]

theorem from_transform (f : Cube h → ℝ) (z : f 0 = 0) (x y : Cube h) :
    ∑ s, ((-2 * transform f s) / Fintype.card (Cube h)) * cut (fiber s) x y = f (x+y) := by
  have eq (s : Cube h) :
      ((-2 * transform f s) / Fintype.card (Cube h)) * cut (fiber s) x y =
      (chi s (x+y) * transform f s - chi s 0 * transform f s) / Fintype.card (Cube h) := by
    rw [cut_fiber,chi_zero];ring
  simp only [eq,← sum_div,sum_sub_distrib,invert,z,mul_zero,sub_zero]
  have : (Fintype.card (Cube h) : ℝ) ≠ 0 := by positivity
  field_simp

theorem transform_cut (n : s ≠ 0) (t : Cube h) :
    transform (cut (fiber t) 0) s =
      if s = t then -(Fintype.card (Cube h) : ℝ) / 2 else 0 := by
  simp only [transform,cut_fiber,zero_add,← mul_div_assoc,mul_sub,mul_one,
    ← sum_div,sum_sub_distrib,orthogonal,ite_eq_right n,chi_inner]
  split <;> simp

theorem walsh_independent (h : ℕ) : independent (characterCuts h) := by
  rw [independent,Fintype.linearIndependent_iff]
  intro w e j
  obtain ⟨s,n,m⟩ := character_elim j.property
  have k : (∑ i : characterCuts h, w i * transform (cut i.val 0) s) = 0 := by
    unfold transform
    simp only [mul_sum,mul_left_comm (w _) (chi _ _)]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [← mul_sum]
    have g := congrFun (congrFun e 0) x
    simp only [point,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at g
    rw [g,mul_zero]
  rw [sum_eq_single j] at k
  · rw [← m,transform_cut n,ite_eq_left rfl] at k
    exact (mul_eq_zero.mp k).resolve_right (by simp)
  · intro i _ d
    obtain ⟨t,_,g⟩ := character_elim i.property
    have p : s ≠ t := by
      intro l;subst t
      exact d (Subtype.ext (g.symm.trans m))
    rw [← g,transform_cut n,ite_eq_right p,mul_zero]
  exact fun v => (v (mem_univ _)).elim

end OrderlySplits
