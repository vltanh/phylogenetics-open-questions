module
public import YuleRates.AboveODE
@[expose] public noncomputable section
namespace YuleRates
open Filter Set MeasureTheory

def aboveLog (r : ℝ) (x : ℝ → ℝ) (t : ℝ) := Real.log (x t)+delta r*t
def aboveA (e : ℝ → ℝ) := Real.exp (-(∫ t in Ioi (0:ℝ), criticalV e t))
def aboveJ (e : ℝ → ℝ) (t : ℝ) := Real.exp ((3/2)*primitive (criticalV e) t)
def aboveJinf (e : ℝ → ℝ) := Real.exp ((3/2)*(∫ t in Ioi (0:ℝ), criticalV e t))
def aboveX (r : ℝ) (x : ℝ → ℝ) (t : ℝ) := Real.exp (delta r*t)*x t

lemma above_log_derivative (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (aboveLog r x) (-criticalV e t) t := by
  have hp := bias_positive r x e h t ht
  have H := ((above_x_derivative r x e h t ht).log hp.ne').add
    ((hasDerivAt_id t).const_smul (delta r))
  convert H using 1 <;>
    first | rfl | (funext s; simp only [aboveLog,Pi.add_apply,Pi.smul_apply,smul_eq_mul,id_eq]) |
      (simp only [smul_eq_mul]; field_simp [hp.ne']; ring)

lemma above_prefactor (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e) :
    0 < aboveA e ∧ Tendsto (aboveX r x) atTop (nhds (aboveA e)) := by
  have hi := (above_v_integrable r hr x e h).neg
  obtain ⟨L,hL⟩ := integrable_derivative_limit (aboveLog r x) (fun t => -criticalV e t) 0
    (fun t ht => above_log_derivative r x e h t ht.le) hi
  have hid := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : t ∈ Ici (0:ℝ)) => above_log_derivative r x e h t ht) hi hL
  have hLid : L = -(∫ t in Ioi (0:ℝ), criticalV e t) := by
    simpa [aboveLog,h.x0,integral_neg] using hid.symm
  refine ⟨Real.exp_pos _,?_⟩
  have H := Real.continuous_exp.continuousAt.tendsto.comp hL
  rw [hLid] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Function.comp_def]
  unfold aboveLog aboveX
  rw [Real.exp_add,Real.exp_log (bias_positive r x e h t ht)]
  ring

lemma above_x_scaled_bound (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (t : ℝ) (ht : 0 ≤ t) : 0 < aboveX r x t ∧ aboveX r x t ≤ 1 := by
  have H := above_x_bound r hr x e h t ht
  have hh := mul_le_mul_of_nonneg_left H.2 (Real.exp_pos (delta r*t)).le
  have he : Real.exp (delta r*t)*Real.exp (-delta r*t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [he] at hh
  exact ⟨mul_pos (Real.exp_pos _) H.1,hh⟩

lemma above_j_derivative (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (aboveJ e) ((3/2)*criticalV e t*aboveJ e t) t := by
  have hc : ∀ s ≥ 0, ContinuousAt (criticalV e) s := fun s hs =>
    (above_v_derivative r x e h s hs).continuousAt
  convert ((primitive_deriv (criticalV e) hc t ht).const_smul (3/2 : ℝ)).exp using 1 <;>
    first | rfl | (simp only [aboveJ,Pi.smul_apply,smul_eq_mul]; ring)

lemma above_j_limit (r : ℝ) (hr : 1/6 < r) (x e : ℝ → ℝ) (h : Trajectory r x e) :
    0 < aboveJinf e ∧ Tendsto (aboveJ e) atTop (nhds (aboveJinf e)) := by
  have H := intervalIntegral_tendsto_integral_Ioi 0 (above_v_integrable r hr x e h) tendsto_id
  have Hp : Tendsto (primitive (criticalV e)) atTop
      (nhds (∫ t in Ioi (0:ℝ), criticalV e t)) := by
    apply H.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    unfold primitive
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [id_eq] at hs
    rw [uIcc_of_le ht] at hs
    simp [rightExt,max_eq_left hs.1]
  exact ⟨Real.exp_pos _,Real.continuous_exp.continuousAt.tendsto.comp (Hp.const_mul (3/2))⟩

end YuleRates
