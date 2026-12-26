module
public import YuleRates.Damped
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

lemma derivative_zero_sublinear (f f' : ℝ → ℝ)
    (hf : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hd : Tendsto f' atTop (nhds 0)) :
    Tendsto (fun t : ℝ => f t/t) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hs : ∀ᶠ t in atTop, |f' t| < ε/2 := by
    have hh := hd.norm.eventually (gt_mem_nhds (show ‖(0:ℝ)‖ < ε/2 by simpa using half_pos hε))
    simpa only [Real.norm_eq_abs] using hh
  obtain ⟨T,hT⟩ := eventually_atTop.1 hs
  let T0 := max T 0
  have hT0 : 0 ≤ T0 := le_max_right _ _
  refine ⟨max (T0+1) (2*|f T0|/ε+1),?_⟩
  intro u hu
  have hTu : T0 < u := by have hh := (le_max_left _ _).trans hu; linarith
  have hup : 0 < u := hT0.trans_lt hTu
  obtain ⟨c,hc,heq⟩ := exists_hasDerivAt_eq_slope f f' hTu
    (fun t ht => (hf t (hT0.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hf t (hT0.trans ht.1.le))
  have hcp := hT c ((le_max_left _ _).trans hc.1.le)
  rw [heq,abs_div,abs_of_pos (sub_pos.mpr hTu)] at hcp
  have hdiff : |f u-f T0| < ε/2*(u-T0) := (div_lt_iff₀ (sub_pos.mpr hTu)).1 hcp
  have hconst : |f T0| < ε/2*u := by
    have hh := (le_max_right _ _).trans hu
    have hdiv : 2*|f T0|/ε < u := by linarith
    have hmul := (div_lt_iff₀ hε).1 hdiv
    nlinarith
  have habs : |f u| ≤ |f u-f T0|+|f T0| := by
    simpa only [sub_add_cancel] using abs_add_le (f u-f T0) (f T0)
  have htail : ε/2*(u-T0) ≤ ε/2*u :=
    mul_le_mul_of_nonneg_left (by linarith) (half_pos hε).le
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hup]
  apply (div_lt_iff₀ hup).2
  linarith

lemma derivative_linear_growth (f f' : ℝ → ℝ) (D : ℝ)
    (hf : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hd : Tendsto f' atTop (nhds D)) :
    Tendsto (fun t : ℝ => f t/t) atTop (nhds D) := by
  have hg : ∀ t ≥ 0, HasDerivAt (fun t => f t-D*t) (f' t-D) t := by
    intro t ht
    convert (hf t ht).sub ((hasDerivAt_id t).const_smul D) using 1 <;>
      first | rfl | simp [smul_eq_mul]
  have hz := derivative_zero_sublinear (fun t => f t-D*t) (fun t => f' t-D) hg
    (by simpa only [sub_self] using hd.sub_const D)
  have H : Tendsto (fun t : ℝ => (f t-D*t)/t+D) atTop (nhds D) := by
    simpa only [zero_add] using hz.add_const D
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have hn : t ≠ 0 := by linarith
  field_simp
  ring

end YuleRates
