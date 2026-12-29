module

public import TriangleRegions.Geometry

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

namespace Cycle

variable {v : Ratio} {r : ℝ} {c : Cycle}

theorem ratio_equations (h : c.valid Mode.closed) :
    (c.ratios.a+1)*(c.K*c.P)=c.M ∧ (c.ratios.b+1)*(c.K*c.Q)=c.N := by
  simp only [ratios,Ratio.a,Ratio.b,sub_add_cancel]
  exact ⟨div_mul_cancel₀ _ (mul_pos h.K_pos h.1.P_pos).ne',
    div_mul_cancel₀ _ (mul_pos h.K_pos h.1.Q_pos).ne'⟩

theorem valid.weaken {m : Mode} (h : c.valid m) : c.valid .closed :=
  ⟨h.1,Mode.lower_nonneg h.2.1,Mode.upper_nonneg h.2.2.1,
    Mode.lower_nonneg h.2.2.2.1,Mode.upper_nonneg h.2.2.2.2⟩

theorem scaling (pr : c.P * (1+r) = r) (qr : c.Q*v.A r = 1)
    (hM : (v.a+1)*(c.K*c.P) = c.M) (hN : (v.b+1)*(c.K*c.Q) = c.N) :
    c.K*(1-v.a*r) = (1+r)*(c.K-c.M) ∧
    c.K*(v.u*r-v.b) = v.A r*(c.K-c.N) := by
  constructor
  · linear_combination (v.a+1)*c.K*pr - (1+r)*hM
  · unfold Ratio.A at qr ⊢
    linear_combination (v.b+1)*c.K*qr - (1+v.u*r)*hN

theorem scaled_sum (pr : c.P * (1+r) = r) (qr : c.Q*v.A r = 1)
    (xr : c.x*(v.A r*(1+r)) = (1-v.u)*r)
    (hM : (v.a+1)*(c.K*c.P) = c.M) (hN : (v.b+1)*(c.K*c.Q) = c.N) :
    c.K*v.D r = v.u*r := by
  have id : c.M+c.N-c.K*(c.P+c.Q) = c.P*c.Q-c.x := by
    unfold M N K P Q mix
    ring
  have mix : c.P*c.Q*(v.A r*(1+r)) = r :=
    by linear_combination c.Q*v.A r*pr + r*qr
  unfold Ratio.D
  linear_combination
    (v.A r*(1+r))*(hM+hN+id) + mix - xr -
    c.K*v.a*v.A r*pr - c.K*v.b*(1+r)*qr

theorem scaled_hybrids (ha : 0 < v.A r) (hr : 0 < r)
    (pr : c.P * (1+r) = r) (qr : c.Q*v.A r = 1)
    (xr : c.x*(v.A r*(1+r)) = (1-v.u)*r)
    (hM : (v.a+1)*(c.K*c.P) = c.M) (hN : (v.b+1)*(c.K*c.Q) = c.N) :
    c.K*v.F r*(v.u*r-v.b) = v.u*r*(v.A r+v.u*r*(1+r)*c.h) ∧
    c.K*v.F r*(1-v.a*r) = v.A r*c.k+v.u*r*(1+r) := by
  obtain ⟨ex,eg,ef⟩ := geometry pr qr xr
  obtain ⟨ea,eb⟩ := scaling pr qr hM hN
  have l : c.K-c.N = (1-c.x)*(c.U+c.mix) := by unfold K N; ring
  have t : c.K-c.M = (1-c.x)*(c.V+c.mix) := by unfold K M; ring
  constructor
  · rw [mul_right_comm,eb,l]
    apply mul_left_cancel₀ (by positivity : 1+r ≠ 0)
    calc
      _ = (c.g*v.F r)^2*c.h + (c.g*v.F r)*((1-c.g)*v.F r) := by
        unfold U mix
        linear_combination v.F r*(c.g^2*c.h+c.g*(1-c.g))*ex
      _ = _ := by rw [eg,ef]; ring
  rw [mul_right_comm,ea,t]
  apply mul_left_cancel₀ ha.ne'
  calc
    _ = ((1-c.g)*v.F r)^2*c.k + (c.g*v.F r)*((1-c.g)*v.F r) := by
      unfold V mix
      linear_combination v.F r*((1-c.g)^2*c.k+c.g*(1-c.g))*ex
    _ = _ := by rw [eg,ef]; ring

theorem chart_factors {m : Mode} (h : c.valid m) (hv : c.ratios = v) (ho : c.odds = r) :
    c.K*v.D r = v.u*r ∧ v.N₁ r = v.u*r*(1+r)*v.D r*c.h ∧
      v.u*r*v.N₂ r = v.A r*v.D r*c.k := by
  subst v r
  obtain ⟨p,q,x⟩ := h.1.coordinates
  obtain ⟨e,f⟩ := ratio_equations h.weaken
  have s := scaled_sum p q x e f
  have o := h.1.odds_pos
  have u := h.1.ratio.1
  obtain ⟨l,r⟩ := scaled_hybrids (h.1.ratio.A_pos o) o p q x e f
  let v := c.ratios
  let t := c.odds
  refine ⟨s,?_,?_⟩
  · apply mul_left_cancel₀ (mul_pos u o).ne'
    unfold Ratio.N₁
    linear_combination v.D t*l - v.F t*(v.u*t-v.b)*s
  unfold Ratio.N₂
  linear_combination v.D t*r - v.F t*(1-v.a*t)*s

end Cycle

end TriangleRegions
