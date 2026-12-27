module
public import YuleRates.Roots
public import YuleRates.Equilibrium
public import YuleRates.Damped
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

def ratio (r : ℝ) (x e : ℝ → ℝ) (t : ℝ) := zShift r e t / yShift r x t

lemma ratio_bounds (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) (t : ℝ) (ht : 0 ≤ t) : 0 < ratio r x e t ∧ ratio r x e t < 1 := by
  have hh := subcritical_cone r hr hc x e h t ht
  have hy : 0 < yShift r x t := hh.1.trans hh.2
  exact ⟨div_pos hh.1 hy,(div_lt_one hy).2 hh.2⟩

lemma ratio_derivative (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (ratio r x e)
      (base r-damping r*ratio r x e t+base r*(ratio r x e t)^2+
        yShift r x t/2*(1-(ratio r x e t)^2)) t := by
  obtain ⟨hy,hz⟩ := shifted_derivatives r hr hc x e h t ht
  have hp := subcritical_cone r hr hc x e h t ht
  have hyn : yShift r x t ≠ 0 := (hp.1.trans hp.2).ne'
  convert hz.div hy hyn using 1 <;> first | rfl |
    (simpa only [ratio,zField,yField] using
      (ratio_algebra (damping r) (base r) (yShift r x t) (zShift r e t) hyn).symm)

lemma yShift_limit (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) : Tendsto (yShift r x) atTop (nhds 0) := by
  have hx := (subcritical_limits r hr hc x e h).1
  change Tendsto (fun t => x t-base r) atTop (nhds 0)
  simpa only [sub_self] using hx.sub_const (base r)

lemma ratio_limit (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) : Tendsto (ratio r x e) atTop (nhds (qSlow r)) := by
  have hp := base_parameters r hr hc
  obtain ⟨_,_,_,hqs,_,hqf,hcpos⟩ := slow_parameters r hr hc
  let a : ℝ → ℝ := fun t => base r*(qFast r-ratio r x e t)
  let b : ℝ → ℝ := fun t => yShift r x t/2*(1-(ratio r x e t)^2)
  have hb : Tendsto b atTop (nhds 0) := by
    apply squeeze_zero' (g := fun t => yShift r x t/2)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have hq := ratio_bounds r hr hc x e h t ht
      have hy := subcritical_cone r hr hc x e h t ht
      exact mul_nonneg (div_nonneg (hy.1.trans hy.2).le (by norm_num)) (by nlinarith)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have hy := subcritical_cone r hr hc x e h t ht
      have hh : 0 ≤ (yShift r x t/2)*(ratio r x e t)^2 :=
        mul_nonneg (div_nonneg (hy.1.trans hy.2).le (by norm_num)) (sq_nonneg (ratio r x e t))
      dsimp only [b]
      nlinarith
    · simpa only [zero_div] using (yShift_limit r hr hc x e h).div_const 2
  have hf : ∀ t ≥ 0, HasDerivAt (fun t => ratio r x e t-qSlow r)
      (-a t*(ratio r x e t-qSlow r)+b t) t := by
    intro t ht
    convert (ratio_derivative r hr hc x e h t ht).sub_const (qSlow r) using 1 <;>
      first | rfl | (dsimp only [a,b]; nlinarith [ratio_factor r hr hc (ratio r x e t)])
  have ha : ∀ t ≥ 0, base r*(qFast r-1) ≤ a t := by
    intro t ht
    have hq := (ratio_bounds r hr hc x e h t ht).2
    exact mul_le_mul_of_nonneg_left (by linarith) hp.1.le
  have H := damped_converges_zero a b (fun t => ratio r x e t-qSlow r)
    (base r*(qFast r-1)) hcpos hf ha hb
  have H' := H.add_const (qSlow r)
  simpa only [sub_add_cancel,zero_add] using H'

lemma ratio_error_derivative (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun t => ratio r x e t-qSlow r)
      (-(base r*(qFast r-ratio r x e t))*(ratio r x e t-qSlow r)+
        yShift r x t/2*(1-(ratio r x e t)^2)) t := by
  convert (ratio_derivative r hr hc x e h t ht).sub_const (qSlow r) using 1 <;>
    first | rfl | nlinarith [ratio_factor r hr hc (ratio r x e t)]

lemma ratio_forcing_bounds (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ yShift r x t/2*(1-(ratio r x e t)^2) ∧
      yShift r x t/2*(1-(ratio r x e t)^2) ≤ yShift r x t/2 := by
  have hq := ratio_bounds r hr hc x e h t ht
  have hy := subcritical_cone r hr hc x e h t ht
  have hh : 0 ≤ yShift r x t/2 := div_nonneg (hy.1.trans hy.2).le (by norm_num)
  exact ⟨mul_nonneg hh (by nlinarith),by nlinarith [mul_nonneg hh (sq_nonneg (ratio r x e t))]⟩

end YuleRates
