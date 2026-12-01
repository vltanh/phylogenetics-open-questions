import RatioCrossings.Curvature
import RatioCrossings.Shape

noncomputable section
open Set Filter
open scoped Topology
namespace RatioCrossings

def tail (x : ℝ) : ℝ := Real.log (1 + Real.exp (-2*x))
def asymptoticSlope (a b : ℝ) : ℝ := (1+a)/(1+b)

lemma curve_decomposition (a x : ℝ) :
    logCoshCurve a x = (1+a)*x - Real.log 2 + tail (a*x) := by
  have he : Real.exp (a*x)*Real.exp (-2*(a*x)) = Real.exp (-(a*x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hc : Real.cosh (a*x) = Real.exp (a*x)*(1+Real.exp (-2*(a*x)))/2 := by
    rw [Real.cosh_eq]
    rw [mul_add, mul_one, he]
  have hp : 0 < 1+Real.exp (-2*(a*x)) := by positivity
  rw [logCoshCurve, hc, Real.log_div (by positivity) (by norm_num),
    Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hp), Real.log_exp]
  dsimp [tail]
  ring

lemma tail_strictAnti : StrictAnti tail := by
  intro x y hxy
  apply Real.log_lt_log (by positivity)
  have hh : -2*y < -2*x := by linarith
  exact add_lt_add_right (Real.exp_lt_exp.mpr hh) 1

private lemma exp_neg_two_limit : Tendsto (fun x : ℝ => Real.exp (-2*x)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))

lemma tail_limit : Tendsto tail atTop (𝓝 0) := by
  have hsum : Tendsto (fun x : ℝ => 1+Real.exp (-2*x)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds.add exp_neg_two_limit)
  have hh := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hsum
  change Tendsto (fun x : ℝ => Real.log (1 + Real.exp (-2*x))) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.log_one] using hh

lemma transport_moment {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    moment b (transport a b x) = moment a x := by
  have hh := congrArg Real.exp (transport_equation h x)
  simpa [logCoshCurve, moment, Real.exp_add, Real.exp_log (Real.cosh_pos _)] using hh

lemma transport_affine_error {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    transport a b x - asymptoticSlope a b*x =
      (tail (a*x)-tail (b*transport a b x))/(1+b) := by
  have hh := transport_equation h x
  rw [curve_decomposition, curve_decomposition] at hh
  have hd : 1+b ≠ 0 := ne_of_gt (admissible_bounds h).2.2.2
  dsimp [asymptoticSlope]
  apply (eq_div_iff hd).mpr
  calc
    _ = (1+b)*transport a b x - (1+a)*x := by field_simp [hd]
    _ = _ := by linarith only [hh]

lemma transport_lt_asymptote {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0 < x) :
    transport a b x < asymptoticSlope a b*x := by
  have harg : b*transport a b x < a*x := by
    have hh := mul_lt_mul_of_pos_left (transport_bounds h hx).2 h.1
    have hc : b*((a/b)*x) = a*x := by field_simp [ne_of_gt h.1]
    simpa [hc] using hh
  have htail := tail_strictAnti harg
  have herr := transport_affine_error h x
  have hd := (admissible_bounds h).2.2.2
  have hneg : (tail (a*x)-tail (b*transport a b x))/(1+b) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr htail) hd
  linarith

lemma transport_atTop {a b : ℝ} (h : Admissible a b) :
    Tendsto (transport a b) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact le_of_lt (transport_bounds h hx).1

lemma transport_error_limit {a b : ℝ} (h : Admissible a b) :
    Tendsto (fun x => transport a b x - asymptoticSlope a b*x) atTop (𝓝 0) := by
  have ha := (admissible_bounds h).1
  have h1 := tail_limit.comp (tendsto_id.const_mul_atTop ha)
  have h2 := tail_limit.comp ((transport_atTop h).const_mul_atTop h.1)
  have ht := (h1.sub h2).div_const (1+b)
  simpa only [Function.comp_def, id_eq, sub_self, zero_div, ← transport_affine_error h] using ht

lemma transport_div_limit {a b : ℝ} (h : Admissible a b) :
    Tendsto (fun x => transport a b x/x) atTop (𝓝 (asymptoticSlope a b)) := by
  have ht : Tendsto (fun x => (transport a b x-asymptoticSlope a b*x)/x +
      asymptoticSlope a b) atTop (𝓝 (asymptoticSlope a b)) := by
    simpa only [id_eq, zero_add] using
      ((transport_error_limit h).div_atTop tendsto_id).add_const (asymptoticSlope a b)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp [ne_of_gt hx]
  ring

lemma tanh_exp_form (x : ℝ) :
    Real.tanh x = (1-Real.exp (-2*x))/(1+Real.exp (-2*x)) := by
  have he : Real.exp (-x) = Real.exp x*Real.exp (-2*x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Real.tanh_eq, he]
  have hp : 1+Real.exp (-2*x) ≠ 0 := ne_of_gt (by positivity)
  field_simp [ne_of_gt (Real.exp_pos x), hp]

lemma tanh_limit : Tendsto Real.tanh atTop (𝓝 1) := by
  have he := exp_neg_two_limit
  have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh : Tendsto (fun x : ℝ => (1 - Real.exp (-2*x)) / (1 + Real.exp (-2*x)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (hOne.sub he).div (hOne.add he) (by norm_num)
  simpa only [sub_zero, add_zero, div_one, ← tanh_exp_form] using hh

lemma speed_limit {a b : ℝ} (h : Admissible a b) :
    Tendsto (speed a b) atTop (𝓝 (asymptoticSlope a b)) := by
  have ha := (admissible_bounds h).1
  have h1 := (tanh_limit.comp (tendsto_id.const_mul_atTop ha)).const_mul a
  have h2 := (tanh_limit.comp ((transport_atTop h).const_mul_atTop h.1)).const_mul b
  have hdenom : 1 + b * 1 ≠ 0 := by
    simpa only [mul_one] using (ne_of_gt (admissible_bounds h).2.2.2)
  have hh : Tendsto (speed a b) atTop (𝓝 ((1 + a * 1) / (1 + b * 1))) :=
    (h1.const_add 1).div (h2.const_add 1) hdenom
  simpa only [asymptoticSlope, mul_one] using hh

lemma elasticity_limit {a b : ℝ} (h : Admissible a b) :
    Tendsto (elasticity a b) atTop (𝓝 1) := by
  have hc : asymptoticSlope a b ≠ 0 := by
    dsimp [asymptoticSlope]
    exact ne_of_gt (div_pos (by linarith [(admissible_bounds h).1]) (admissible_bounds h).2.2.2)
  have hh := (speed_limit h).div (transport_div_limit h) hc
  have heq : ∀ᶠ x : ℝ in atTop, speed a b x/(transport a b x/x) = elasticity a b x := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp [elasticity]
    field_simp [ne_of_gt hx, ne_of_gt (transport_pos h hx)]
  simpa only [div_self hc] using hh.congr' heq

lemma exists_negative_curvature {a b : ℝ} (h : Admissible a b) :
    ∃ x, 0 < x ∧ curvature a b x < 0 := by
  by_contra hn
  have hH : ∀ x, 0 < x → 0 ≤ curvature a b x := by
    intro x hx
    by_contra hh
    exact hn ⟨x, hx, lt_of_not_ge hh⟩
  have huMono : MonotoneOn (speed a b) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x _ => (speed_hasDerivAt h x).continuousAt.continuousWithinAt)
      (fun x _ => (speed_hasDerivAt h x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(speed_hasDerivAt h x).deriv]
    exact hH x (by simpa using hx)
  have huLe (x : ℝ) (hx : 0 < x) : speed a b x ≤ asymptoticSlope a b := by
    apply ge_of_tendsto (speed_limit h)
    filter_upwards [eventually_ge_atTop x] with y hy
    exact huMono hx (lt_of_lt_of_le hx hy) hy
  have heAnti : AntitoneOn (fun x => transport a b x-asymptoticSlope a b*x) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x _ => ((hasDerivAt_transport h x).sub
        ((hasDerivAt_id x).const_mul (asymptoticSlope a b))).continuousAt.continuousWithinAt)
      (fun x _ => ((hasDerivAt_transport h x).sub
        ((hasDerivAt_id x).const_mul (asymptoticSlope a b))).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [((hasDerivAt_transport h x).sub
      ((hasDerivAt_id x).const_mul (asymptoticSlope a b))).deriv]
    simpa only [mul_one] using sub_nonpos.mpr (huLe x (by simpa using hx))
  have hlimit : 0 ≤ transport a b 1-asymptoticSlope a b*1 := by
    apply le_of_tendsto (transport_error_limit h)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    have h1 : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr zero_lt_one
    have hy0 : y ∈ Ioi 0 := mem_Ioi.mpr (zero_lt_one.trans_le hy)
    exact heAnti h1 hy0 hy
  have hneg := transport_lt_asymptote h (by norm_num : (0:ℝ)<1)
  linarith

/-- The inverse transport has exactly one positive inflection point. -/
theorem unique_inflection {a b : ℝ} (h : Admissible a b) :
    ∃ t, 0 < t ∧ curvature a b t = 0 ∧
      (∀ x, 0 < x → x < t → 0 < curvature a b x) ∧
      (∀ x, t < x → curvature a b x < 0) := by
  obtain ⟨y, hy, hHy⟩ := exists_negative_curvature h
  have hc : ContinuousOn (curvature a b) (Icc 0 y) :=
    fun x _ => (curvature_hasDerivAt h x).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hHt⟩ := intermediate_value_Icc' (le_of_lt hy) hc
    ⟨le_of_lt hHy, le_of_lt (curvature_zero_pos h)⟩
  have ht0 : 0 < t := by
    by_contra hh
    have : t=0 := le_antisymm (le_of_not_gt hh) ht.1
    subst t
    linarith [curvature_zero_pos h]
  have hzneg : ∀ x ∈ Ioi (0:ℝ), curvature a b x = 0 → curvatureSlope a b x < 0 := by
    intro x hx he
    exact curvatureSlope_neg_of_nonneg h hx (by rw [he])
  obtain ⟨hl, hr⟩ := downward_zero_signs (convex_Ioi (0:ℝ))
    (fun x _ => curvature_hasDerivAt h x) hzneg ht0 hHt
  refine ⟨t, ht0, hHt, ?_, ?_⟩
  · intro x hx hxt
    exact hl x hx hxt
  · intro x htx
    exact hr x (lt_trans ht0 htx) htx

end RatioCrossings
