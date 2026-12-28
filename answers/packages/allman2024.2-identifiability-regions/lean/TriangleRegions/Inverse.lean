module

public import TriangleRegions.Scales

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

namespace Ratio

variable {v w : Ratio} {r : ℝ} {m : Mode}

theorem first_identity (v : Ratio) (r : ℝ) :
    v.N₁ r + v.F r * v.E₁ r = v.u*r*(1+r)*v.D r := by
  unfold N₁ E₁ F A
  ring

theorem second_identity (v : Ratio) (r : ℝ) :
    v.u*r*v.N₂ r + v.F r * v.E₂ r = v.A r * v.D r := by
  unfold N₂ E₂ D F A
  ring

theorem regular.hybrids (s : v.regular r) :
    v.N₁ r = v.u*r*(1+r)*v.D r*(v.cycle r).h ∧
    v.u*r*v.N₂ r = v.A r*v.D r*(v.cycle r).k := by
  have o := s.2.1
  have d := s.2.2
  have u := s.1.1
  have a := s.1.A_pos o
  exact ⟨(mul_div_cancel₀ _ (by positivity)).symm,(mul_div_cancel₀ _ (by positivity)).symm⟩

theorem regular.criteria (s : v.regular r) {c : Cycle} (hp : c.proper)
    (hy : v.N₁ r = v.u*r*(1+r)*v.D r*c.h)
    (hz : v.u*r*v.N₂ r = v.A r*v.D r*c.k) :
    v.feasible r m ↔ c.valid m := by
  have o := s.2.1
  have d := s.2.2
  have u := s.1.1
  have a := s.1.A_pos o
  have f := s.1.F_pos o
  have t : 0 < v.u*r := by positivity
  have b : 0 < v.u*r*(1+r)*v.D r := by positivity
  have e : 0 < v.A r*v.D r := by positivity
  have ey : v.F r*v.E₁ r = v.u*r*(1+r)*v.D r * (1-c.h) := by
    linear_combination v.first_identity r - hy
  have ez : v.F r*v.E₂ r = v.A r*v.D r * (1-c.k) := by
    linear_combination v.second_identity r - hz
  unfold feasible Cycle.valid
  rw [hy,← Mode.lower_mul m t (x:=v.N₂ r),hz,← Mode.upper_mul m f (x:=v.E₁ r),ey,
    ← Mode.upper_mul m f (x:=v.E₂ r),ez,Mode.lower_mul m b,Mode.upper_mul m b,
    Mode.lower_mul m e,Mode.upper_mul m e]
  exact and_congr_left' (iff_of_true s hp)

theorem feasible.valid_cycle (h : v.feasible r m) : (v.cycle r).valid m :=
  (h.1.criteria (h.1.1.proper h.1.2.1) h.1.hybrids.1 h.1.hybrids.2).mp h

theorem regular.factor (s : v.regular r) : (v.cycle r).K * v.D r = v.u*r := by
  have o := s.2.1
  have p := s.1.F_pos o
  obtain ⟨a,b,x⟩ := s.1.projections o
  obtain ⟨_,g,h⟩ := Cycle.geometry a b x
  obtain ⟨k,l⟩ := s.hybrids
  let c := v.cycle r
  have eq : (v.F r)^2*c.K =
      (v.u*r*(1+r))^2*c.h + (v.A r)^2*c.k + v.u*r*(3*v.A r*(1+r)-(1-v.u)*r) := by
    rw [← x]
    calc
      _ = (c.g*v.F r)^2*c.h+((1-c.g)*v.F r)^2*c.k+
          (c.g*v.F r)*((1-c.g)*v.F r)*(3-c.x) := by unfold Cycle.K Cycle.U Cycle.V Cycle.mix; ring
      _ = _ := by rw [g,h]; dsimp only [c]; ring
  have id : (1+r)*v.N₁ r + v.A r*v.N₂ r + v.D r*(3*v.A r*(1+r)-(1-v.u)*r) =
      (v.F r)^2 := by unfold N₁ N₂ D A F; ring
  apply mul_left_cancel₀ (sq_pos_of_pos p).ne'
  linear_combination v.D r*eq + v.u*r*id - v.u*r*(1+r)*k - v.A r*l

theorem regular.unique (s : v.regular r) (h : w.u = v.u) (d : w.D r = v.D r)
    (n : w.N₁ r = v.N₁ r) : w = v := by
  have e : w.A r = v.A r := by simp [A,h]
  have f : w.F r = v.F r := by simp [F,h]
  have a := s.1.A_pos s.2.1
  have b : w.b = v.b := by
    unfold N₁ at n
    rw [e,f,d,h] at n
    apply mul_left_cancel₀ (s.1.F_pos s.2.1).ne'
    linear_combination -n
  have c : w.a = v.a := by
    unfold D at d
    rw [e,b] at d
    exact mul_right_cancel₀ s.2.1.ne' (mul_right_cancel₀ a.ne' (add_right_cancel d))
  exact Prod.ext c (Prod.ext b h)

theorem feasible.inverse (h : v.feasible r m) :
    (v.cycle r).ratios = v ∧ (v.cycle r).odds = r := by
  have t := h.valid_cycle
  obtain ⟨p,q,_⟩ := h.1.1.projections h.1.2.1
  obtain ⟨o,u⟩ := Cycle.recover t.1 p q
  obtain ⟨d,n,_⟩ := Cycle.chart_factors t rfl o
  rw [u] at d n
  have eq := mul_left_cancel₀ t.K_pos.ne' (d.trans h.1.factor.symm)
  rw [eq] at n
  exact ⟨h.1.unique u eq (n.trans h.1.hybrids.1.symm),o⟩

end Ratio

end TriangleRegions
