module
public import YuleRates.Defs
@[expose] public noncomputable section
namespace YuleRates
open Filter Set MeasureTheory

/-- Extend a right-half-line coefficient continuously without imposing any
regularity assumption on the original function at negative times. -/
def rightExt (a : ℝ → ℝ) (t : ℝ) := a (max t 0)
def primitive (a : ℝ → ℝ) (t : ℝ) := ∫ s in 0..t, rightExt a s
lemma continuous_rightExt (a : ℝ → ℝ) (ha : ∀ u ≥ 0, ContinuousAt a u) :
    Continuous (rightExt a) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (ha (max t 0) (le_max_right _ _)).comp (f := fun s : ℝ => max s 0) (x := t)
    ((continuous_id.max continuous_const).continuousAt)
lemma primitive_deriv (a : ℝ → ℝ) (ha : ∀ u ≥ 0, ContinuousAt a u)
    (u : ℝ) (hu : 0 ≤ u) : HasDerivAt (primitive a) (a u) u := by
  have hc := continuous_rightExt a ha
  have heq : a u = rightExt a u := by simp [rightExt,max_eq_left hu]
  rw [heq]
  unfold primitive
  apply intervalIntegral.integral_hasDerivAt_right
  · exact hc.intervalIntegrable 0 u
  · exact hc.stronglyMeasurableAtFilter volume (nhds u)
  · exact hc.continuousAt

lemma linear_identity (a f : ℝ → ℝ) (ha : ∀ u ≥ 0, ContinuousAt a u)
    (hf : ∀ u ≥ 0, HasDerivAt f (a u*f u) u) (u : ℝ) (hu : 0 ≤ u) :
    f u = f 0 * Real.exp (primitive a u) := by
  let F : ℝ → ℝ := fun t => f t*Real.exp (-primitive a t)
  have hF (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F 0 t := by
    have hh := (hf t ht).mul (((primitive_deriv a ha t ht).neg).exp)
    convert hh using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hF t (by rw [uIcc_of_le hu] at ht; exact ht.1))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 u)
  have hsame : f u*Real.exp (-primitive a u) = f 0 := by
    have h0 : F 0 = f 0 := by simp [F,primitive]
    simpa only [intervalIntegral.integral_zero,h0,sub_eq_zero] using hi.symm
  have heq := (eq_div_iff (Real.exp_ne_zero (-primitive a u))).2 hsame
  simpa only [Real.exp_neg,div_inv_eq_mul] using heq
lemma bias_positive (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) : 0 < x u := by
  have ha : ∀ t ≥ 0, ContinuousAt (fun t => e t-2*r) t :=
    fun t ht => (h.de t ht).continuousAt.sub continuousAt_const
  have hf : ∀ t ≥ 0, HasDerivAt x ((e t-2*r)*x t) t := h.dx
  rw [linear_identity _ x ha hf u hu,h.x0,one_mul]
  exact Real.exp_pos _

end YuleRates
