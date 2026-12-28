module

public import TriangleRegions.Rectangle

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

variable {ρ A B l g t : ℝ}

theorem q_edge (ρ l : ℝ) : q ρ l l = l*(1-l)*(ρ*(1+2*l)-2) := by
  unfold q
  ring

def W (ρ A l : ℝ) := (1-l)*(2-l)-A*(1-ρ*l)

theorem V_identity (ρ A l : ℝ) :
    n ρ l*W ρ A l-A*(ρ-1)*l*(1-ρ*l) = (2-l)*V ρ A l := by
  unfold n W V
  unfold n
  ring

theorem W_identity (ρ A l : ℝ) :
    l*W ρ A l-A*(ρ-1)*l = l*(1-l)*(2-l-ρ*A) := by
  unfold W
  ring

theorem approach (p : 0 < t) (y : t ≤ l) (b : l < 1) (w : ρ*l < 1)
    (u : t*(1-ρ*l) ≤ n ρ l) (z : 0 < q ρ l t)
    (f : A*(1-ρ*l) < 1-l) (h : A*(ρ-1)*l < t*W ρ A l) (left : B < l) :
    cut ρ A B := by
  have n₁ : ∀ᶠ g in 𝓝 t, 0 < g := positive_near p continuousAt_id
  have n₂ : ∀ᶠ g in 𝓝 t, 0 < q ρ l g := positive_near z (by unfold q; fun_prop)
  have n₃ : ∀ᶠ g in 𝓝 t, A*(ρ-1)*l < g*W ρ A l := lt_near h (by fun_prop) (by fun_prop)
  obtain ⟨g,a,i,j,k⟩ := left_choice (n₁.and (n₂.and n₃))
  have m := (mul_lt_mul_of_pos_right a (sub_pos.mpr w)).trans_le u
  apply rect.to_cut (g:=g) _ left
  refine ⟨i,a.trans_le y,b,w,j,mul_pos i (sub_pos.mpr m),f,?_⟩
  unfold W at k
  unfold D
  linarith

theorem slide (p : 0 < l) (b : l < 1) (w : ρ*l < 1) (k : 2 < ρ*(1+2*l))
    (f : A*(1-ρ*l) < 1-l) (a : ρ*A < 2-l) (v : 0 < V ρ A l) (left : B < l)
    (A₀ : 0 < A) : cut ρ A B := by
  have x := sub_pos.mpr b
  have u := sub_pos.mpr w
  have z : 0 < n ρ l := pos_of_mul_pos_right
    (show 0 < (1-l)*n ρ l from (mul_nonneg A₀.le (sq_nonneg _)).trans_lt (sub_pos.mp v)) x.le
  rcases le_total (l*(1-ρ*l)) (n ρ l) with i|i
  · apply approach p le_rfl b w i _ f _ left
    · rw [q_edge]
      exact mul_pos (mul_pos p x) (sub_pos.mpr k)
    rw [← sub_pos,W_identity]
    exact mul_pos (mul_pos p x) (sub_pos.mpr a)
  let t := n ρ l/(1-ρ*l)
  have y : 0 < t := div_pos z u
  have e : t ≤ l := (div_le_iff₀ u).mpr i
  have eq : t*(1-ρ*l) = n ρ l := div_mul_cancel₀ _ u.ne'
  have q₀ : 0 < q ρ l t := by
    have top₀ : top ρ l t = 0 := by unfold top; rw [eq,sub_self,mul_zero]
    have s : 0 ≤ D ρ l t := by
      unfold D
      rw [eq]
      unfold n
      linarith [mul_pos u (show 0 < 2-l by linarith)]
    have a₁ : 0 < coH ρ l t := mul_pos (sq_pos_of_pos y) u
    have b₁ : 0 ≤ coK ρ l t := mul_nonneg (sub_nonneg.mpr (e.trans b.le)) s
    linarith [corner_sum ρ l t]
  apply approach y e b w eq.le q₀ f _ left
  rw [← sub_pos,← mul_pos_iff_of_pos_right u,sub_mul,mul_right_comm t,eq,V_identity]
  exact mul_pos (by linarith) v

theorem rect.lower_bound (s : rect ρ A l g) (h : ρ ≤ 1) : 2 < ρ*(1+2*l) := by
  obtain ⟨p,a,b,w,z,_⟩ := s
  have u := sub_pos.mpr w
  have v := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (p.trans a).le
  have t : 0 < g-1+l :=
    pos_of_mul_pos_right (show 0 < (1-ρ*l)*g*(g-1+l) by unfold q at z; linarith)
      (mul_pos u p).le
  have e : q ρ l l-q ρ l g = (1-ρ*l)*(l-g)*(g-1+l+l) := by unfold q; ring
  have y := p.trans a
  have n := mul_pos (mul_pos u (sub_pos.mpr a)) (add_pos t y)
  have j := z.trans (sub_pos.mp (e.symm ▸ n))
  rw [q_edge] at j
  exact sub_pos.mp (pos_of_mul_pos_right j (mul_pos y (sub_pos.mpr b)).le)

theorem rect.weak_upper (s : rect ρ B l g) (h : 1 < ρ) (a : 0 < A)
    (f : A*D ρ l g ≤ g*(1-l)*(2-l)) :
    ρ*A < 2-l ∧ 0 < V ρ A l := by
  obtain ⟨p,y,b,w,_,z,_⟩ := s
  have o := p.trans y
  have u := sub_pos.mpr w
  have j : A*(ρ-1)*l ≤ g*W ρ A l := by unfold W; unfold D at f; linarith
  have t : 0 < W ρ A l := pos_of_mul_pos_right
    ((mul_pos (mul_pos a (sub_pos.mpr h)) o).trans_le j) p.le
  constructor
  · have k := sub_pos.mpr (j.trans_lt (mul_lt_mul_of_pos_right y t))
    rw [W_identity] at k
    exact sub_pos.mp (pos_of_mul_pos_right k (mul_pos o (sub_pos.mpr b)).le)
  have k := sub_pos.mp (pos_of_mul_pos_right z p.le)
  have n := mul_lt_mul_of_pos_right k t
  have e := mul_le_mul_of_nonneg_right j u.le
  have v : 0 < (2-l)*V ρ A l := by rw [← V_identity]; linarith
  exact pos_of_mul_pos_right v (by linarith)

theorem rect.upper_bound (s : rect ρ A l g) (h : 1 < ρ) (a : 0 < A) :
    ρ*A < 2-l ∧ 0 < V ρ A l :=
  s.weak_upper h a s.2.2.2.2.2.2.2.le

end Small

end TriangleRegions
