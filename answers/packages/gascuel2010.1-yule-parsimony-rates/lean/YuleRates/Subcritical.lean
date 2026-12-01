module
public import YuleRates.SubcriticalDecay
@[expose] public noncomputable section
namespace YuleRates
open Filter Set MeasureTheory

def subLog (r : ℝ) (x : ℝ → ℝ) (t : ℝ) := Real.log (yShift r x t)+slow r*t
def subLogField (r : ℝ) (x e : ℝ → ℝ) (t : ℝ) :=
  -base r*(ratio r x e t-qSlow r)-yShift r x t*ratio r x e t

lemma subLog_derivative (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (subLog r x) (subLogField r x e t) t := by
  have hp := base_parameters r hr hc
  have hy := subcritical_cone r hr hc x e h t ht
  have hyn : yShift r x t ≠ 0 := (hy.1.trans hy.2).ne'
  have hqs : base r*qSlow r = slow r := by unfold qSlow; field_simp [hp.1.ne']
  have hlin : HasDerivAt (fun s : ℝ => slow r*s) (slow r) t := by
    convert (hasDerivAt_id t).const_smul (slow r) using 1 <;> first | rfl | simp [smul_eq_mul]
  convert ((y_ratio_derivative r hr hc x e h t ht).log hyn).add hlin using 1 <;>
    first | rfl | (dsimp only [subLogField]; rw [← hqs]; field_simp [hyn] <;> ring)

lemma subLog_integrable_derivative (r : ℝ) (hr : 0 < r) (hc : r < 1/6)
    (x e : ℝ → ℝ) (h : Trajectory r x e) :
    ∃ T : ℝ, 0 ≤ T ∧ IntegrableOn (subLogField r x e) (Ioi T) := by
  obtain ⟨T,My,dy,Mq,dq,hT,hMy,hdy,hMq,hdq,hY,hQ⟩ := subcritical_decay r hr hc x e h
  have hp := base_parameters r hr hc
  let δ := min dy dq
  have hδ : 0 < δ := lt_min hdy hdq
  have hcont : ContinuousOn (subLogField r x e) (Ioi T) := by
    intro t ht
    have hq := (ratio_derivative r hr hc x e h t (hT.trans ht.le)).continuousAt
    have hy := (shifted_derivatives r hr hc x e h t (hT.trans ht.le)).1.continuousAt
    unfold subLogField
    fun_prop
  refine ⟨T,hT,integrable_exp_bound (subLogField r x e) T δ (base r*Mq+My) hδ hcont ?_⟩
  intro t ht
  have hty : Real.exp (-dy*(t-T)) ≤ Real.exp (-δ*(t-T)) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left dy dq)) (sub_nonneg.mpr ht.le)]
  have htq : Real.exp (-dq*(t-T)) ≤ Real.exp (-δ*(t-T)) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right dy dq)) (sub_nonneg.mpr ht.le)]
  have hY' : |yShift r x t| ≤ My*Real.exp (-δ*(t-T)) :=
    (hY t ht.le).trans (mul_le_mul_of_nonneg_left hty hMy.le)
  have hQ' : |ratio r x e t-qSlow r| ≤ Mq*Real.exp (-δ*(t-T)) :=
    (hQ t ht.le).trans (mul_le_mul_of_nonneg_left htq hMq.le)
  have hq := ratio_bounds r hr hc x e h t (hT.trans ht.le)
  have hqab : |ratio r x e t| ≤ 1 := by rw [abs_of_pos hq.1]; exact hq.2.le
  have hYq : |yShift r x t*ratio r x e t| ≤ My*Real.exp (-δ*(t-T)) := by
    rw [abs_mul]
    calc
      _ ≤ |yShift r x t| * 1 := mul_le_mul_of_nonneg_left hqab (abs_nonneg _)
      _ ≤ _ := by simpa only [mul_one] using hY'
  have hbQ : |base r*(ratio r x e t-qSlow r)| ≤ base r*Mq*Real.exp (-δ*(t-T)) := by
    rw [abs_mul,abs_of_pos hp.1]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hQ' hp.1.le
  have hab := abs_add_le (-(base r*(ratio r x e t-qSlow r))) (-(yShift r x t*ratio r x e t))
  simp only [abs_neg] at hab
  have heq : subLogField r x e t = -(base r*(ratio r x e t-qSlow r)) + -(yShift r x t*ratio r x e t) := by
    unfold subLogField
    ring
  rw [heq]
  nlinarith

lemma subcritical_prefactors (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) :
    ∃ C : ℝ, 0 < C ∧ converges (fun u => (x u-base r)*Real.exp (slow r*u)) C ∧
      converges (fun u => (2*r-e u)*Real.exp (slow r*u)) (slow r/base r*C) := by
  obtain ⟨T,hT,hint⟩ := subLog_integrable_derivative r hr hc x e h
  obtain ⟨L,hL⟩ := integrable_derivative_limit (subLog r x) (subLogField r x e) T
    (fun t ht => subLog_derivative r hr hc x e h t (hT.trans ht.le)) hint
  have hExp : Tendsto (fun t => Real.exp (subLog r x t)) atTop (nhds (Real.exp L)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hL
  have hY : Tendsto (fun t => (x t-base r)*Real.exp (slow r*t)) atTop (nhds (Real.exp L)) := by
    apply hExp.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hy := subcritical_cone r hr hc x e h t ht
    unfold subLog
    rw [Real.exp_add,Real.exp_log (hy.1.trans hy.2)]
    rfl
  have hZ : Tendsto (fun t => (2*r-e t)*Real.exp (slow r*t)) atTop
      (nhds (slow r/base r*Real.exp L)) := by
    have H := (ratio_limit r hr hc x e h).mul hY
    change Tendsto _ atTop (nhds (qSlow r*Real.exp L))
    apply H.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hy := subcritical_cone r hr hc x e h t ht
    have hyn : yShift r x t ≠ 0 := (hy.1.trans hy.2).ne'
    have hqy : ratio r x e t*yShift r x t = zShift r e t := by
      unfold ratio
      field_simp [hyn]
    change ratio r x e t*(yShift r x t*Real.exp (slow r*t)) = zShift r e t*Real.exp (slow r*t)
    rw [← mul_assoc,hqy]
  exact ⟨Real.exp L,Real.exp_pos L,hY,hZ⟩

end YuleRates
