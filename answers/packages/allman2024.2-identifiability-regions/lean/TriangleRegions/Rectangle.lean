module

public import TriangleRegions.Singleton

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

variable {ρ l g h k A B : ℝ} {c : Cycle}

def K (l g h k : ℝ) := g^2*h+(1-g)^2*k+g*(3-2*g-l)
def M (l g h k : ℝ) := g^2*h+(1-g)*(l-g)*k+2*g*(1-g)
def G (ρ l g h k : ℝ) := M l g h k-ρ*l*K l g h k
def top (ρ l g : ℝ) := g*(n ρ l-g*(1-ρ*l))
def coH (ρ l g : ℝ) := g^2*(1-ρ*l)
def coK (ρ l g : ℝ) := (1-g)*D ρ l g

theorem affine_cycle (c : Cycle) :
    c.K = K c.P c.g c.h c.k ∧ c.M = M c.P c.g c.h c.k := by
  unfold Cycle.K Cycle.M Cycle.U Cycle.V Cycle.mix Cycle.P K M
  constructor <;> ring

theorem affines (ρ l g h k : ℝ) :
    G ρ l g h k = coH ρ l g*(h-1)-coK ρ l g*k+top ρ l g ∧
    G ρ l g h k = coH ρ l g*h-q ρ l g+coK ρ l g*(1-k) ∧
    K l g h k*(1-ρ*l) = (1-l)*(g+(1-g)*k)+G ρ l g h k ∧
    K l g h k*D ρ l g = g*(1-l)*(2-l-g*(1-h))-(1-g)*G ρ l g h k := by
  unfold G M K coH coK top n q D
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem corner_sum (ρ l g : ℝ) : top ρ l g+q ρ l g = coH ρ l g+coK ρ l g := by
  unfold top q coH coK n D
  ring

def rect (ρ A l g : ℝ) :=
  0 < g ∧ g < l ∧ l < 1 ∧ ρ*l < 1 ∧ 0 < q ρ l g ∧ 0 < top ρ l g ∧
  A*(1-ρ*l) < 1-l ∧ A*D ρ l g < g*(1-l)*(2-l)

theorem to_rect (s : c.valid .allowed) (e : c.M = ρ*c.P*c.K) (a : A < c.K) :
    rect ρ A c.P c.g := by
  have p := s.1.P_lt
  have l := sub_pos.mpr p
  have g := s.1.1
  have j := sub_pos.mpr s.1.2.1
  have u : c.g < c.P := lt_add_of_pos_right _ (mul_pos j s.1.2.2.1)
  have h : 0 < c.h := s.2.1
  have y : 0 < c.k := s.2.2.2.1
  have H := Mode.upper_nonneg s.2.2.1
  have Y := Mode.upper_nonneg s.2.2.2.2
  obtain ⟨i,m⟩ := affine_cycle c
  have z : G ρ c.P c.g c.h c.k = 0 := by unfold G; rw [←m,←i,e,sub_self]
  obtain ⟨f,b,t,w⟩ := affines ρ c.P c.g c.h c.k
  rw [z] at f b t w
  rw [← i,add_zero] at t
  rw [← i,mul_zero,sub_zero] at w
  have d : 0 < D ρ c.P c.g :=
    pos_of_mul_pos_right (w.symm ▸ mul_pos (mul_pos g l)
      (show 0 < 2-c.P-c.g*(1-c.h) by nlinarith)) s.K_pos.le
  have o : 0 < 1-ρ*c.P :=
    pos_of_mul_pos_right (t.symm ▸ mul_pos l (add_pos g (mul_pos j y))) s.K_pos.le
  have x : 0 < coH ρ c.P c.g := mul_pos (sq_pos_of_pos g) o
  have v : 0 < coK ρ c.P c.g := mul_pos j d
  refine ⟨g,u,p,sub_pos.mp o,?_,?_,?_,?_⟩
  · linarith [mul_pos x h,mul_nonneg v.le Y]
  · linarith [mul_pos v y,mul_nonneg x.le H]
  · apply (mul_lt_mul_of_pos_right a o).trans_le
    rw [t]
    linarith [mul_nonneg (mul_nonneg l.le j.le) Y]
  apply (mul_lt_mul_of_pos_right a d).trans_le
  rw [w]
  linarith [mul_nonneg (mul_pos g l).le (mul_nonneg g.le H)]

theorem rect.positive (s : rect ρ A l g) : 0 < D ρ l g := by
  obtain ⟨p,a,b,t,h,_⟩ := s
  have e : D ρ l g = q ρ l g + (1-ρ*l)*g*(2-g-l) := by unfold D q; ring
  rw [e]
  exact add_pos h (mul_pos (mul_pos (sub_pos.mpr t) p) (by linarith))

theorem rect.crossing (s : rect ρ A l g) :
    ∃ h k, 0 < h ∧ h ≤ 1 ∧ 0 < k ∧ k ≤ 1 ∧ (h = 1 ∨ k = 1) ∧ G ρ l g h k = 0 := by
  have d := s.positive
  obtain ⟨p,a,b,t,z,v,_⟩ := s
  have x : 0 < coH ρ l g := mul_pos (sq_pos_of_pos p) (sub_pos.mpr t)
  have y : 0 < coK ρ l g := mul_pos (sub_pos.mpr (a.trans b)) d
  rcases le_total (top ρ l g) (coK ρ l g) with i|i
  · refine ⟨1,top ρ l g/coK ρ l g,one_pos,le_rfl,div_pos v y,
      (div_le_one y).mpr i,.inl rfl,?_⟩
    rw [(affines _ _ _ _ _).1,sub_self,mul_zero,mul_div_cancel₀ _ y.ne']
    ring
  refine ⟨q ρ l g/coH ρ l g,1,div_pos z x,(div_le_one x).mpr
    (by linarith [corner_sum ρ l g]),one_pos,le_rfl,.inr rfl,?_⟩
  rw [(affines _ _ _ _ _).2.1,sub_self,mul_zero,mul_div_cancel₀ _ x.ne']
  ring

theorem at_edge (s : rect ρ A l g) (edge : h = 1 ∨ k = 1) (z : G ρ l g h k = 0) :
    A < K l g h k := by
  have d := s.positive
  obtain ⟨_,_,_,w,_,_,b,a⟩ := s
  obtain ⟨_,_,u,v⟩ := affines ρ l g h k
  rcases edge with rfl|rfl
  · rw [z,mul_zero,sub_zero,sub_self,mul_zero,sub_zero] at v
    exact (mul_lt_mul_iff_left₀ d).mp (v ▸ a)
  rw [z,add_zero,mul_one,add_sub_cancel,mul_one] at u
  exact (mul_lt_mul_iff_left₀ (sub_pos.mpr w)).mp (u ▸ b)

theorem rect.to_cut (s : rect ρ A l g) (p : B < l) : cut ρ A B := by
  obtain ⟨h,k,h₀,h₁,k₀,k₁,e,z⟩ := s.crossing
  have g₁ := s.2.1.trans s.2.2.1
  have y := sub_pos.mpr g₁
  let c : Cycle := (g,(l-g)/(1-g),h,k)
  have v : c.valid .allowed :=
    ⟨⟨s.1,g₁,div_pos (sub_pos.mpr s.2.1) y,(div_lt_one y).mpr (by linarith [s.2.2.1])⟩,
      h₀,sub_nonneg.mpr h₁,k₀,sub_nonneg.mpr k₁⟩
  have i : c.P = l := by
    change g+(1-g)*((l-g)/(1-g)) = l
    rw [mul_div_cancel₀ _ y.ne']
    ring
  obtain ⟨j,t⟩ := affine_cycle c
  refine ⟨c,v,?_⟩
  rw [j,t,i]
  exact ⟨sub_eq_zero.mp z,at_edge s e z,p⟩

theorem rect_iff (ρ A B : ℝ) : cut ρ A B ↔ ∃ l g, B < l ∧ rect ρ A l g := by
  constructor
  · rintro ⟨c,s,e,a,b⟩
    exact ⟨_,_,b,to_rect s e a⟩
  rintro ⟨_,_,b,v⟩
  exact v.to_cut b

end Small

end TriangleRegions
