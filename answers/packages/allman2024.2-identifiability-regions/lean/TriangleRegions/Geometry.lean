module

public import TriangleRegions.ChartDefs
public import TriangleRegions.CycleFacts

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

namespace Ratio
variable {v : Ratio} {r : ℝ}

theorem valid.A_pos (h : v.valid) (hr : 0 < r) : 0 < v.A r :=
  add_pos one_pos (mul_pos h.1 hr)

theorem valid.F_pos (h : v.valid) (hr : 0 < r) : 0 < v.F r := by
  have := h.1
  unfold F
  positivity

theorem complement (v : Ratio) (r : ℝ) : v.F r - v.u*r*(1+r) = v.A r := by
  unfold F A
  ring

theorem product (v : Ratio) (r : ℝ) : v.A r * (1+r) - (1-v.u)*r = v.F r := by
  unfold A F
  ring

theorem valid.proper (h : v.valid) (hr : 0 < r) : (v.cycle r).proper := by
  have hp := h.1
  have ha := h.A_pos hr
  have hf := h.F_pos hr
  unfold Cycle.proper Cycle.g Cycle.x cycle
  dsimp only
  exact ⟨by positivity,(div_lt_one hf).mpr (by linarith [v.complement r]),
    div_pos (mul_pos (sub_pos.mpr h.2) hr) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith [v.product r])⟩

theorem valid.projections (h : v.valid) (hr : 0 < r) :
    (v.cycle r).P * (1+r) = r ∧ (v.cycle r).Q * v.A r = 1 ∧
    (v.cycle r).x * (v.A r * (1+r)) = (1-v.u)*r := by
  have ha := h.A_pos hr
  have hf := h.F_pos hr
  simp only [Cycle.P,Cycle.Q,Cycle.g,Cycle.x,cycle]
  refine ⟨?_,?_,div_mul_cancel₀ _ (by positivity)⟩ <;> field_simp <;> unfold A F <;> ring

end Ratio

namespace Cycle
variable {c : Cycle}

theorem proper.odds_pos (h : c.proper) : 0 < c.odds := div_pos h.P_pos (sub_pos.mpr h.P_lt)

theorem proper.coordinates (h : c.proper) :
    c.P * (1+c.odds) = c.odds ∧ c.Q * c.ratios.A c.odds = 1 ∧
    c.x * (c.ratios.A c.odds * (1+c.odds)) = (1-c.ratios.u)*c.odds := by
  have s := sub_pos.mpr h.P_lt
  have p := h.P_pos
  have q := h.Q_pos
  have l : c.P * (1+c.odds) = c.odds := by unfold odds; field_simp; ring
  have e : c.Q * c.ratios.A c.odds = 1 := by
    unfold Ratio.A odds
    change c.Q * (1+(1-c.x/(c.P*c.Q))*(c.P/(1-c.P))) = 1
    field_simp
    unfold P Q
    ring
  refine ⟨l,e,?_⟩
  apply mul_left_cancel₀ (mul_pos p q).ne'
  change _ = c.P*c.Q * ((1-(1-c.x/(c.P*c.Q))) * c.odds)
  rw [sub_sub_cancel,← mul_assoc (c.P*c.Q) _ c.odds,mul_div_cancel₀ _ (mul_pos p q).ne']
  linear_combination c.x * c.Q * c.ratios.A c.odds * l + c.x * c.odds * e

theorem geometry {v : Ratio} {r : ℝ} (pr : c.P * (1+r) = r)
    (qr : c.Q * v.A r = 1) (xr : c.x * (v.A r * (1+r)) = (1-v.u)*r) :
    (1-c.x) * (v.A r * (1+r)) = v.F r ∧
    c.g * v.F r = v.u*r*(1+r) ∧ (1-c.g)*v.F r = v.A r := by
  have t : (1-c.x) * (v.A r * (1+r)) = v.F r := by
    rw [sub_mul,one_mul,xr,v.product]
  refine ⟨t,?_,?_⟩
  · rw [←t]
    unfold Q at qr
    unfold Ratio.A at qr ⊢
    linear_combination -(1+r) * qr
  · rw [←t]
    unfold P at pr
    linear_combination -v.A r * pr

theorem recover {v : Ratio} {r : ℝ} (hp : c.proper)
    (pr : c.P * (1+r) = r) (qr : c.Q * v.A r = 1) :
    c.odds = r ∧ c.ratios.u = v.u := by
  have l : c.odds = r := (div_eq_iff (sub_pos.mpr hp.P_lt).ne').mpr (by linarith)
  have j := hp.coordinates.2.1
  rw [l] at j
  have e := mul_left_cancel₀ hp.Q_pos.ne' (j.trans qr.symm)
  unfold Ratio.A at e
  exact ⟨l,mul_right_cancel₀ (l ▸ hp.odds_pos).ne' (add_left_cancel e)⟩

end Cycle

end TriangleRegions
