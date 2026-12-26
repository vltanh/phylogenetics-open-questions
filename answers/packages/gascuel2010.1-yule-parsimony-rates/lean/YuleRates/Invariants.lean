module
public import YuleRates.Energy
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

lemma subcritical_cone (r : ℝ) (hr : 0 < r) (hc : r < 1/6)
    (x e : ℝ → ℝ) (h : Trajectory r x e) (u : ℝ) (hu : 0 ≤ u) :
    0 < zShift r e u ∧ zShift r e u < yShift r x u := by
  have hp := base_parameters r hr hc
  have H := positive_pair (zShift r e) (fun t => yShift r x t-zShift r e t)
    (fun t => zField r (yShift r x t) (zShift r e t))
    (fun t => yField r (yShift r x t) (zShift r e t)-zField r (yShift r x t) (zShift r e t))
    (fun t ht => (shifted_derivatives r hr hc x e h t ht).2)
    (fun t ht => (shifted_derivatives r hr hc x e h t ht).1.sub
      (shifted_derivatives r hr hc x e h t ht).2)
    (by simp only [zShift,h.e0,sub_zero]; linarith)
    (by simp only [yShift,zShift,h.x0,h.e0,sub_zero]; linarith [hp.2.2.1])
    (fun t ht hv => ?_) (fun t ht hz hy => ?_) (fun t ht hy hz => ?_) u hu
  exact ⟨H.1,by linarith [H.2]⟩
  · have he := shifted_energy_positive r hr hc x e h t ht
    have hy : yShift r x t = 0 := by linarith [hv.1,hv.2]
    simpa only [hv.1,hy,zero_pow (by decide : 2 ≠ 0),zero_add,lt_self_iff_false] using he
  · have hypos : 0 < yShift r x t := by linarith
    dsimp only [zField]
    rw [hz]
    nlinarith [mul_pos hp.1 hypos]
  · have heq : yShift r x t = zShift r e t := sub_eq_zero.mp hy
    have hcoef : 0 < damping r-2*base r := by linarith [hp.2.2.2]
    dsimp only [yField,zField]
    rw [heq]
    nlinarith [mul_pos hcoef hz]

lemma trajectory_invariant (r : ℝ) (hr : 0 < r) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) :
    0 < x u ∧ e u < 1/3 ∧ e u < 2*r ∧
    (r < 1/6 → 0 < 2*r-e u ∧ 2*r-e u < x u-base r) := by
  have hx := bias_positive r x e h u hu
  have he := tie_lt_third r x e h u hu
  have hs : r < 1/6 → 0 < 2*r-e u ∧ 2*r-e u < x u-base r := by
    intro hc
    exact subcritical_cone r hr hc x e h u hu
  refine ⟨hx,he,?_,hs⟩
  by_cases hc : r < 1/6
  · linarith [(hs hc).1]
  · linarith

end YuleRates
