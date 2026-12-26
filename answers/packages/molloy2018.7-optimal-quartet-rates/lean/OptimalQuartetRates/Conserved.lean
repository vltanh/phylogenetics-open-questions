module

public import OptimalQuartetRates.Moments

@[expose] public noncomputable section

open Filter
open scoped Topology
namespace OptimalQuartetRates

private lemma masses_zero (τ f : ℝ) :
    rival 0 τ f = 0 ∧ matching 0 τ f = 0 := by
  rw [rival, matching, fourth_simple _ _ _ le_rfl]
  norm_num [nonsister, sister]

private lemma masses_analytic (τ f : ℝ) :
    AnalyticAt ℝ (fun r => rival r τ f) 0 ∧ AnalyticAt ℝ (fun r => matching r τ f) 0 := by
  unfold matching rival fourth merge stay nonsister sister
  constructor <;> fun_prop (disch := norm_num)

private lemma analytic_sqrt {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hp : 0 < g 0) :
    AnalyticAt ℝ (fun x => Real.sqrt (g x)) 0 := by
  have h : AnalyticAt ℝ (fun x => Real.exp (Real.log (g x) * (1/2))) 0 :=
    ((hg.log hp).fun_mul analyticAt_const).rexp
  apply h.congr
  filter_upwards [continuousAt_const.eventually_lt hg.continuousAt hp] with x hx
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]

private lemma quadratic_remainder (P : ℝ → ℝ) (c : ℝ) (hp : AnalyticAt ℝ P 0)
    (hz : P 0 = 0) (hd : HasDerivAt P c 0) :
    ∃ A : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ ∀ r, P r = c*r + r^2 * A r := by
  refine ⟨dslope (dslope P 0) 0, (hp.dslope 0).dslope 0, ?_⟩
  intro r
  by_cases h : r = 0
  · simp [h, hz]
  rw [dslope_of_ne _ h, slope_def_field, dslope_same, hd.deriv, dslope_of_ne _ h,
    slope_def_field, hz, sub_zero, sub_zero]
  field_simp
  ring

theorem conserved_expansion (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ∃ A B : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧ ∀ r,
      rival r τ f = Real.exp (-2*f) / 12 * r + r^2 * A r ∧
      matching r τ f = rival r τ f + (f/2)*r + r^2 * B r := by
  obtain ⟨aq, ap⟩ := masses_analytic τ f
  obtain ⟨zq, zp⟩ := masses_zero τ f
  obtain ⟨dq, dp⟩ := conserved_slopes τ f hτ hf
  obtain ⟨A, hA, eqA⟩ := quadratic_remainder _ _ aq zq dq
  obtain ⟨B, hB, eqB⟩ := quadratic_remainder _ _ ap zp dp
  refine ⟨A, fun r => B r - A r, hA, hB.fun_sub hA, fun r => ⟨eqA r, ?_⟩⟩
  rw [eqA r, eqB r]
  ring

private lemma sqrt_from_slope (P : ℝ → ℝ) (hz : P 0 = 0) (r : ℝ) (hr : 0 < r) :
    Real.sqrt (P r) = Real.sqrt r * Real.sqrt (dslope P 0 r) := by
  rw [← Real.sqrt_mul hr.le, dslope_of_ne P hr.ne', slope_def_field,
    hz, sub_zero, sub_zero, mul_div_cancel₀ _ hr.ne']

private lemma exponent_extension (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G 0 ∧ G 0 = 0 ∧
      HasDerivAt G ((Real.sqrt (Real.exp (-2*f) / 12 + f/2) -
        Real.sqrt (Real.exp (-2*f) / 12)) ^ 2) 0 ∧
      ∀ r, 0 < r → exponent r τ f = G r := by
  let P := fun r => matching r τ f
  let Q := fun r => rival r τ f
  have hq : AnalyticAt ℝ Q 0 := (masses_analytic τ f).1
  have hp : AnalyticAt ℝ P 0 := (masses_analytic τ f).2
  have dq : dslope Q 0 0 = Real.exp (-2*f) / 12 :=
    (dslope_same Q 0).trans (conserved_slopes τ f hτ hf).1.deriv
  have dp : dslope P 0 0 = Real.exp (-2*f) / 12 + f/2 :=
    (dslope_same P 0).trans (conserved_slopes τ f hτ hf).2.deriv
  let D := fun r => (Real.sqrt (dslope P 0 r) - Real.sqrt (dslope Q 0 r)) ^ 2
  have hD : AnalyticAt ℝ D 0 :=
    ((analytic_sqrt (hp.dslope 0) (by rw [dp]; positivity)).fun_sub
      (analytic_sqrt (hq.dslope 0) (by rw [dq]; positivity))).fun_pow 2
  let G := fun r => -Real.log (1 - r * D r)
  refine ⟨G, ?_, by simp [G], ?_, ?_⟩
  · exact ((analyticAt_const.fun_sub (analyticAt_id.fun_mul hD)).log (by simp)).fun_neg
  · have hh := (hasDerivAt_id' (0 : ℝ)).fun_mul hD.differentiableAt.hasDerivAt
    apply (((hh.const_sub 1).log (by simp)).fun_neg).congr_deriv
    simp only [D, dp, dq]
    ring
  · intro r hr
    obtain ⟨zq, zp⟩ := masses_zero τ f
    change -Real.log (1 - (Real.sqrt (P r) - Real.sqrt (Q r))^2) = G r
    rw [sqrt_from_slope P zp r hr, sqrt_from_slope Q zq r hr, ← mul_sub,
      mul_pow, Real.sq_sqrt hr.le]

theorem conserved_extension (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ∃ a : ℝ → ℝ, AnalyticAt ℝ a 0 ∧
      a 0 = (Real.sqrt (Real.exp (-2*f) / 12 + f/2) -
        Real.sqrt (Real.exp (-2*f) / 12)) ^ 2 ∧
      ∀ r, 0 < r → exponent r τ f / r = a r := by
  obtain ⟨G, hG, z, hd, eq⟩ := exponent_extension τ f hτ hf
  refine ⟨dslope G 0, hG.dslope 0, (dslope_same G 0).trans hd.deriv, ?_⟩
  intro r hr
  rw [eq r hr, dslope_of_ne G hr.ne', slope_def_field, z, sub_zero, sub_zero]

theorem conserved_limit (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    Tendsto (fun r => exponent r τ f / r) (𝓝[>] 0)
      (𝓝 ((Real.sqrt (Real.exp (-2*f) / 12 + f/2) -
        Real.sqrt (Real.exp (-2*f) / 12)) ^ 2)) ∧
    0 < (Real.sqrt (Real.exp (-2*f) / 12 + f/2) -
      Real.sqrt (Real.exp (-2*f) / 12)) ^ 2 := by
  obtain ⟨a, ha, hz, eq⟩ := conserved_extension τ f hτ hf
  constructor
  · rw [← hz]
    apply (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (eq r hr).symm
  · apply sq_pos_of_ne_zero
    exact (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith))).ne'

theorem conserved_increasing (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ∃ ε : ℝ, 0 < ε ∧ StrictMonoOn (fun r => exponent r τ f) (Set.Ioo 0 ε) := by
  obtain ⟨G, hG, _, hd, eq⟩ := exponent_extension τ f hτ hf
  have pos : 0 < deriv G 0 := by rw [hd.deriv]; exact (conserved_limit τ f hτ hf).2
  have good : ∀ᶠ r in 𝓝 (0 : ℝ), AnalyticAt ℝ G r ∧ 0 < deriv G r :=
    hG.eventually_analyticAt.and (continuousAt_const.eventually_lt hG.deriv.continuousAt pos)
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp good
  have inball {r : ℝ} (hr : r ∈ Set.Ioo 0 ε) : r ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact hr.2
  have mono : StrictMonoOn G (Set.Ioo 0 ε) := strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ hx => (sub (inball hx)).1.continuousAt.continuousWithinAt)
    (fun _ hx => (sub (inball (interior_subset hx))).2)
  exact ⟨ε, hε, mono.congr fun x hx => (eq x hx.1).symm⟩

end OptimalQuartetRates
