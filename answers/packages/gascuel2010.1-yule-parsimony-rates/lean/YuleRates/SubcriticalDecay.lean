module
public import YuleRates.Ratio
public import YuleRates.Tails
@[expose] public noncomputable section
namespace YuleRates
open Filter Set MeasureTheory

lemma y_ratio_derivative (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (yShift r x) (-(ratio r x e t*(base r+yShift r x t))*yShift r x t) t := by
  have hh := subcritical_cone r hr hc x e h t ht
  have hy : yShift r x t ≠ 0 := (hh.1.trans hh.2).ne'
  convert (shifted_derivatives r hr hc x e h t ht).1 using 1 <;>
    first | rfl | (dsimp only [ratio,yField]; field_simp [hy] <;> ring)

lemma y_exponential_bound (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) :
    ∃ T M d : ℝ, 0 ≤ T ∧ 0 < M ∧ 0 < d ∧
      ∀ u ≥ T, |yShift r x u| ≤ M*Real.exp (-d*(u-T)) := by
  have hp := base_parameters r hr hc
  obtain ⟨hs,_,_,hq,_,_,_⟩ := slow_parameters r hr hc
  have hsbound := (ratio_limit r hr hc x e h).eventually (lt_mem_nhds (half_lt_self hq))
  obtain ⟨T,hT⟩ := eventually_atTop.1 hsbound
  let T0 := max T 0
  have hT0 : 0 ≤ T0 := le_max_right _ _
  have hy0 := subcritical_cone r hr hc x e h T0 hT0
  have hMy : 0 < |yShift r x T0| := abs_pos.2 (hy0.1.trans hy0.2).ne'
  have hqs : base r*qSlow r = slow r := by unfold qSlow; field_simp [hp.1.ne']
  refine ⟨T0,|yShift r x T0|,slow r/2,hT0,hMy,half_pos hs,?_⟩
  intro u hu
  apply homogeneous_bound (fun t => ratio r x e t*(base r+yShift r x t)) (yShift r x)
    (slow r/2) T0 u (half_pos hs) hu
    (fun t ht => y_ratio_derivative r hr hc x e h t (hT0.trans ht))
  intro t ht
  have ht0 := hT0.trans ht
  have hqt := hT t ((le_max_left _ _).trans ht)
  have hy := subcritical_cone r hr hc x e h t ht0
  have hqp := (ratio_bounds r hr hc x e h t ht0).1
  have h1 := mul_nonneg (sub_nonneg.mpr hqt.le) hp.1.le
  have h2 := mul_nonneg hqp.le (hy.1.trans hy.2).le
  nlinarith

lemma subcritical_decay (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) :
    ∃ T My dy Mq dq : ℝ, 0 ≤ T ∧ 0 < My ∧ 0 < dy ∧ 0 < Mq ∧ 0 < dq ∧
      (∀ u ≥ T, |yShift r x u| ≤ My*Real.exp (-dy*(u-T))) ∧
      (∀ u ≥ T, |ratio r x e u-qSlow r| ≤ Mq*Real.exp (-dq*(u-T))) := by
  obtain ⟨T,My,dy,hT,hMy,hdy,hY⟩ := y_exponential_bound r hr hc x e h
  have hp := base_parameters r hr hc
  have hpar := slow_parameters r hr hc
  have hforce : ∀ t ≥ T, |yShift r x t/2*(1-(ratio r x e t)^2)| ≤
      (My/2)*Real.exp (-dy*(t-T)) := by
    intro t ht
    have hb := ratio_forcing_bounds r hr hc x e h t (hT.trans ht)
    rw [abs_of_nonneg hb.1]
    have hh := hY t ht
    have hy := subcritical_cone r hr hc x e h t (hT.trans ht)
    rw [abs_of_pos (hy.1.trans hy.2)] at hh
    nlinarith
  obtain ⟨Mq,dq,hMq,hdq,hQ⟩ := exponential_forcing_bound
    (fun t => base r*(qFast r-ratio r x e t))
    (fun t => yShift r x t/2*(1-(ratio r x e t)^2))
    (fun t => ratio r x e t-qSlow r) (base r*(qFast r-1)) dy (My/2) T
    hpar.2.2.2.2.2.2 hdy (by positivity)
    (fun t ht => ratio_error_derivative r hr hc x e h t (hT.trans ht))
    (fun t ht => mul_le_mul_of_nonneg_left (by linarith [(ratio_bounds r hr hc x e h t (hT.trans ht)).2]) hp.1.le)
    hforce
  exact ⟨T,My,dy,Mq,dq,hT,hMy,hdy,hMq,hdq,hY,hQ⟩

end YuleRates
