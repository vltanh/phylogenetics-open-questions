module

public import TriangleRegions.Faces

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Ratio

variable {v : Ratio} {r : ℝ} {m : Mode}

theorem chart (v : Ratio) (m : Mode) : v.attainable m ↔ ∃ r, v.feasible r m := by
  constructor
  · rintro ⟨c,h,rfl⟩
    exact ⟨_,h.forward.1⟩
  rintro ⟨r,h⟩
  exact ⟨_,h.valid_cycle,h.inverse.1⟩

theorem regular.exclusive (s : v.regular r) :
    (v.N₁ r = 0 → v.E₁ r ≠ 0) ∧ (v.N₂ r = 0 → v.E₂ r ≠ 0) := by
  have o := s.2.1
  have u := s.1.1
  have d := s.2.2
  have a := s.1.A_pos o
  constructor
  · intro n e
    have p : 0 < v.u*r*(1+r)*v.D r := by positivity
    rw [← first_identity,n,e,mul_zero,add_zero] at p
    exact lt_irrefl _ p
  intro n e
  have p := mul_pos a d
  rw [← second_identity,n,e,mul_zero,mul_zero,add_zero] at p
  exact lt_irrefl _ p

theorem regular.corners (s : v.regular r) (h : collision v.edge r) :
    v.corner r ∨ (v.E₁ r = 0 ∧ v.E₂ r = 0) := by
  obtain ⟨i,j,n,a,b⟩ := h
  obtain ⟨u,w⟩ := s.exclusive
  cases i <;> cases j <;> simp only [edge,corner] at * <;> solve
    | exact (n rfl).elim
    | exact (u a b).elim
    | exact (u b a).elim
    | exact (w a b).elim
    | exact (w b a).elim
    | tauto

theorem exclusive_upper (s : v.feasible r .allowed) (o : v.E₁ r ≠ 0 ∨ v.E₂ r ≠ 0) :
    v.attainable .strict := by
  have sep : ¬ collision v.edge r := by
    intro h
    have n := ne_of_gt (show 0 < v.N₁ r from s.2.1)
    have m := ne_of_gt (show 0 < v.N₂ r from s.2.2.2.1)
    have e := s.1.corners h
    unfold corner at e
    tauto
  exact (chart _ _).mpr (s.perturb sep).exists

def T (v : Ratio) (r : ℝ) := 1+3*v.u*r+v.u*r^2

theorem upper_corner (s : v.regular r) (h : v.E₁ r = 0) (k : v.E₂ r = 0) :
    v.a*v.T r = v.u ∧ v.b*v.T r = v.u^2*r^2 := by
  have e : v.b = v.a*v.u*r^2 := by
    unfold E₁ at h
    unfold E₂ at k
    linear_combination h-k
  have j : v.a*v.T r = v.u := by
    apply mul_left_cancel₀ s.2.1.ne'
    unfold T
    unfold E₁ D A at h
    linear_combination h-(2+r)*e
  exact ⟨j,by rw [e]; linear_combination v.u*r^2*j⟩

theorem regular.spread (s : v.regular r) (a : v.a*v.T r = v.u) (b : v.b*v.T r = v.u^2*r^2)
    {t : ℝ} (p : 0 < t) : v.regular t := by
  have h := s.1.1
  have r₀ := s.2.1
  have w : 0 < v.T r := by unfold T; positivity
  have u := pos_of_mul_pos_left (a.symm ▸ h : 0 < v.a*v.T r) w.le
  have y : 0 < v.b := pos_of_mul_pos_left (by rw [b]; positivity) w.le
  have f := s.1.A_pos p
  exact ⟨s.1,p,by unfold D; positivity⟩

theorem upper_factor (a : v.a*v.T r = v.u) (b : v.b*v.T r = v.u^2*r^2) (t : ℝ) :
    v.E₁ t*v.T r = v.u^2*(t-r)*(t-2*r) ∧ v.E₂ t*v.T r = v.u^2*(t-r)*(2*t-r) := by
  unfold E₁ E₂ D A T
  unfold T at a b
  constructor
  · linear_combination t*(1+v.u*t)*a+(2+t)*b
  linear_combination t*(1+2*v.u*t)*a+(1+t)*b

theorem double_witness (s : v.regular r) (a : v.a*v.T r = v.u) (b : v.b*v.T r = v.u^2*r^2)
    (h : v.u*r^2 ≤ 1) : v.feasible (2*r) .allowed ∧ 0 < v.E₂ (2*r) := by
  have u := s.1.1
  have o := s.2.1
  have t : 0 < v.T r := by unfold T; positivity
  have w := s.spread a b (show 0 < 2*r by positivity)
  have d := w.2.2
  obtain ⟨e,f⟩ := upper_factor a b (2*r)
  have l : v.E₁ (2*r) = 0 := by
    rw [sub_self,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right t.ne'
  have j : 0 < v.E₂ (2*r) := by
    apply pos_of_mul_pos_left (b:=v.T r) _ t.le
    rw [f]
    exact mul_pos (mul_pos (sq_pos_of_pos u) (by linarith)) (by linarith)
  refine ⟨⟨w,?_,l.ge,?_,j.le⟩,j⟩
  · change 0 < v.N₁ (2*r)
    have g := v.first_identity (2*r)
    rw [l,mul_zero,add_zero] at g
    rw [g]
    positivity
  change 0 < v.N₂ (2*r)
  apply pos_of_mul_pos_left (b:=v.T r) _ t.le
  have cert : v.N₂ (2*r)*v.T r =
      (1-v.u*r)+v.u*r^2*(1-v.u)+4*v.u*r*(1-v.u*r^2) := by
    unfold N₂ F D A T
    unfold T at a b
    linear_combination -2*r*((1+4*v.u*r+v.u*(2*r)^2)+(1+2*r)*(1+2*r*v.u))*a-(1+2*r)^2*b
  have z : 0 < 1-v.u*r := by
    linarith [s.1.2,mul_nonneg u.le (sq_nonneg (r-1))]
  have k := sub_nonneg.mpr h
  have y := sub_pos.mpr s.1.2
  rw [cert]
  positivity

theorem double_odds (s : v.regular r) (a : v.a*v.T r = v.u) (b : v.b*v.T r = v.u^2*r^2)
    (h : v.u*r^2 ≤ 1) : v.attainable .strict := by
  obtain ⟨w,t⟩ := double_witness s a b h
  exact exclusive_upper w (.inr t.ne')

theorem half_odds (s : v.regular r) (a : v.a*v.T r = v.u) (b : v.b*v.T r = v.u^2*r^2)
    (h : 1 ≤ v.u*r^2) : v.attainable .strict := by
  have u := s.1.1
  have o := s.2.1
  have t : 0 < v.T r := by unfold T; positivity
  have w := s.spread a b (show 0 < r/2 by positivity)
  have d := w.2.2
  obtain ⟨e,f⟩ := upper_factor a b (r/2)
  have l : v.E₂ (r/2) = 0 := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sub_self,mul_zero] at f
    exact (mul_eq_zero.mp f).resolve_right t.ne'
  have j : 0 < v.E₁ (r/2) := by
    apply pos_of_mul_pos_left (b:=v.T r) _ t.le
    rw [e,mul_assoc]
    exact mul_pos (sq_pos_of_pos u) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  apply exclusive_upper (r:=r/2) _ (.inl j.ne')
  refine ⟨w,?_,j.le,?_,l.ge⟩
  · change 0 < v.N₁ (r/2)
    apply pos_of_mul_pos_left (b:=v.T r) _ t.le
    have cert : v.N₁ (r/2)*v.T r =
        r^2*v.u^2*((r+3)*(v.u*r^2-1)+r*(1-v.u)+(r-1))/8 := by
      unfold N₁ F D A T
      unfold T at a b
      linear_combination -(r/2)*(1+v.u*(r/2))^2*a -
        ((1+2*v.u*(r/2)+v.u*(r/2)^2)+(1+v.u*(r/2))*(1+r/2))*b
    have k := sub_nonneg.mpr h
    have y := sub_pos.mpr s.1.2
    have z : 0 < r-1 := by
      by_contra! hz
      nlinarith [mul_pos y (sq_pos_of_pos o)]
    rw [cert]
    positivity
  change 0 < v.N₂ (r/2)
  have g := v.second_identity (r/2)
  rw [l,mul_zero,add_zero] at g
  exact pos_of_mul_pos_right (g.symm ▸ mul_pos (s.1.A_pos (by positivity)) d) (by positivity)

theorem strict_image (h : v.attainable .allowed) : v.attainable .strict := by
  obtain ⟨r,s⟩ := (chart _ _).mp h
  by_cases e : v.E₁ r ≠ 0 ∨ v.E₂ r ≠ 0
  · exact exclusive_upper s e
  push Not at e
  obtain ⟨a,b⟩ := upper_corner s.1 e.1 e.2
  rcases le_total (v.u*r^2) 1 with k|k
  · exact double_odds s.1 a b k
  exact half_odds s.1 a b k

theorem open_image : IsOpen {v : Ratio | v.attainable .allowed} := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  obtain ⟨r,s⟩ := (chart _ _).mp (strict_image hv)
  exact s.near.mono fun w t => (chart w _).mpr ⟨r,t.1,t.2.1,le_of_lt t.2.2.1,
    t.2.2.2.1,le_of_lt t.2.2.2.2⟩

end Ratio

end TriangleRegions
