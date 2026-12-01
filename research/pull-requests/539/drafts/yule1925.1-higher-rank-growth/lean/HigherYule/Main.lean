module
public import HigherYule.Defs
import Mathlib.Tactic

public noncomputable section
namespace HigherYule
open Set Filter MeasureTheory
open scoped Topology BigOperators Interval

theorem mean_snoc (rs : List ℝ) (b : ℝ) : mean (rs ++ [b]) = extend b (mean rs) := by
  simp [mean, List.foldl_append]

theorem initial (rs : List ℝ) : mean rs 0 = 1 := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs b ih => simpa [mean_snoc, extend] using ih

/-- Differentiate the exponential integrating factor and its continuous primitive. -/
private theorem extend_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) (b t : ℝ) :
    HasDerivAt (extend b f) (deriv f t + b*extend b f t) t := by
  let F := fun u : ℝ => Real.exp (-b*u) * f u
  have hc : Continuous F := by dsimp [F]; fun_prop (disch := exact hf.continuous)
  have hI := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := t)
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hE : HasDerivAt (fun x : ℝ => Real.exp (b*x)) (Real.exp (b*t)*b) t := by
    convert ((hasDerivAt_id t).const_mul b).exp using 1 <;> simp [mul_comm]
  convert (hf t).hasDerivAt.add ((hE.const_mul b).mul hI) using 1
  dsimp [extend,F]
  rw [show -b*t = -(b*t) by ring, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

private theorem smooth (rs : List ℝ) : Differentiable ℝ (mean rs) := by
  induction rs using List.reverseRecOn with
  | nil => exact differentiable_const _
  | append_singleton rs b ih =>
    rw [mean_snoc]
    exact fun t => (extend_deriv ih b t).differentiableAt

theorem drift (rs : List ℝ) (b t : ℝ) :
    deriv (mean (rs ++ [b])) t = deriv (mean rs) t + b * mean (rs ++ [b]) t := by
  simpa only [mean_snoc] using (extend_deriv (smooth rs) b t).deriv

theorem transform (rs : List ℝ) (hrs : Positive rs) {z : ℝ} (hz : highest rs < z) :
    laplace (mean rs) z = z^(rs.length-1)/denominator rs z := by
  -- Integrate the drift by parts; each snoc multiplies the transform by z/(z-b).
  -- The integral boundary at infinity vanishes by the inductive polynomial-exponential bound.
  sorry

theorem perm_mean {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs) (hp : rs.Perm qs) :
    ∀ t ∈ Ici (0:ℝ), mean rs t = mean qs t := by
  -- Uniqueness of the transform on the common right half-line, with the permuted denominator.
  sorry

/-- Leibniz differentiation of the ratio integral from manuscript Theorem 2.
The endpoint term is positive and the interior derivative is nonnegative. -/
private theorem quotient_increase (rs : List ℝ) {b : ℝ} (hb : 0 < b)
    (hpos : ∀ t ∈ Ici (0:ℝ), 0 < mean rs t ∧ 0 < growth rs t)
    (hdec : AntitoneOn (growth rs) (Ici 0)) :
    let Q := fun t => mean (rs++[b]) t / mean rs t
    (∀ t ∈ Ici (0:ℝ), 0 < Q t ∧ 0 < deriv Q t) ∧ StrictMonoOn Q (Ici 0) := by
  -- Substitute u=t-s in the rank-extension integral before differentiating.
  sorry

private theorem extension_growth (rs : List ℝ) {b : ℝ} (hb : 0 < b)
    (hpos : ∀ t ∈ Ici (0:ℝ), 0 < mean rs t ∧ 0 < growth rs t)
    (hdec : AntitoneOn (growth rs) (Ici 0)) :
    (∀ t ∈ Ici (0:ℝ), growth rs t < growth (rs++[b]) t) ∧
    StrictAntiOn (growth (rs++[b])) (Ici 0) ∧
    (∀ h t : ℝ, 0 < h → 0 ≤ t → window rs h t < window (rs++[b]) h t) := by
  let Q := fun t => mean (rs++[b]) t / mean rs t
  obtain ⟨hQ,hm⟩ := quotient_increase rs hb hpos hdec
  have hy (t : ℝ) (ht : 0 ≤ t) : 0 < mean (rs++[b]) t :=
    (div_pos_iff.mp (hQ t ht).1).elim And.left (fun h => (not_lt_of_ge (hpos t ht).1.le h.2).elim)
  have ratio (t : ℝ) (ht : 0 ≤ t) : growth (rs++[b]) t = b + growth rs t/Q t := by
    simp only [growth,Q,drift]
    field_simp [(hy t ht).ne', (hpos t ht).1.ne']
    <;> ring
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have hf := (hpos t ht).1
    have hd := (smooth (rs++[b]) t).hasDerivAt.div (smooth rs t).hasDerivAt hf.ne'
    have hp := (hQ t ht).2
    rw [hd.deriv] at hp
    have hn := (div_pos_iff_of_pos_right (sq_pos_of_pos hf)).mp hp
    unfold growth
    exact (div_lt_div_iff₀ hf (hy t ht)).mpr (by linarith)
  · intro t ht u hu htu
    rw [ratio t ht,ratio u hu]
    apply add_lt_add_left
    exact (div_le_div_of_nonneg_right (hdec ht hu htu.le) (hQ u hu).1.le).trans_lt
      (div_lt_div_of_pos_left (hpos t ht).2 (hQ t ht).1 (hm ht hu htu))
  · intro h t hh ht
    have hth : 0 ≤ t+h := by linarith
    have hlt := hm ht hth (lt_add_of_pos_right t hh)
    change mean (rs++[b]) t / mean rs t < mean (rs++[b]) (t+h) / mean rs (t+h) at hlt
    unfold window
    apply (div_lt_div_iff₀ (hpos t ht).1 (hy t ht)).mpr
    linarith [(div_lt_div_iff₀ (hpos t ht).1 (hpos (t+h) hth).1).mp hlt]

theorem one_clock (b t : ℝ) : mean [b] t = Real.exp (b*t) ∧ growth [b] t = b := by
  have he : mean [b] = fun u => Real.exp (b*u) := by
    funext u
    change extend b (fun _ => 1) u = _
    have hc := mul_integral_comp_mul_left (f := Real.exp) (a := (0:ℝ)) (b := u) (-b)
    simp [integral_exp, neg_mul, Real.exp_neg] at hc
    simp only [extend, mul_one]
    linear_combination -Real.exp (b*u)*hc
  simp only [growth, he]
  have hder := ((hasDerivAt_id t).const_mul b).exp
  constructor
  · rfl
  · rw [hder.deriv]
    field_simp [Real.exp_ne_zero]
    <;> ring

theorem decline (rs : List ℝ) (hr : Positive rs) (hsize : 2 ≤ rs.length) :
    StrictAntiOn (growth rs) (Ici 0) ∧ ∀ h : ℝ, 0 < h → StrictAntiOn (window rs h) (Ici 0) := by
  -- Induct from one_clock using extension_growth. The window log derivative
  -- is the difference of the rates at t+h and t.
  sorry

theorem reinforce (rs : List ℝ) (hr : Positive rs) {b : ℝ} (hb : 0 < b)
    (t h : ℝ) (ht : 0 ≤ t) (hh : 0 < h) :
    growth rs t < growth (rs++[b]) t ∧ window rs h t < window (rs++[b]) h t := by
  -- Positivity follows by induction from the drift and the integral solution.
  -- Apply extension_growth using one_clock or decline for the previous rate.
  sorry

theorem founder_rates (rs : List ℝ) (hr : Positive rs) :
    growth rs 0 = rs.sum ∧ deriv (growth rs) 0 = -pairsum rs := by
  -- Differentiate drift twice at zero and subtract the square of the founder slope.
  sorry

theorem asymptotic (rs : List ℝ) (hr : Positive rs) :
    Tendsto (fun t : ℝ => mean rs t /
      (lead rs * t^(multiplicity rs-1) * Real.exp (highest rs*t))) atTop (𝓝 1) ∧
    Tendsto (growth rs) atTop (𝓝 (highest rs)) ∧
    ∀ h : ℝ, 0 < h → Tendsto (window rs h) atTop (𝓝 (Real.exp (highest rs*h))) := by
  -- Invert the transform at its real poles. At the largest pole retain the term
  -- of highest multiplicity; the other exponential-polynomial terms vanish after scaling.
  sorry

theorem rate_identifiability {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs) :
    (∀ t ∈ Ici (0:ℝ), mean rs t = mean qs t) ↔ rs.Perm qs := by
  constructor
  · intro he
    -- The transform is reduced. Equality forces identical nonzero poles with multiplicity.
    sorry
  · exact perm_mean hr hq

theorem derivative_coefficients (rs : List ℝ) (n : ℕ) :
    iteratedDeriv n (mean rs) 0 = homogeneous rs n := by
  -- Differentiate the drift and solve h[i,k+1]=h[i-1,k+1]+b_i*h[i,k].
  sorry

theorem finite_identification {R : ℕ} {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs)
    (hs : rs.length ≤ R) (ht : qs.length ≤ R)
    (he : ∀ k ≤ R, iteratedDeriv k (mean rs) 0 = iteratedDeriv k (mean qs) 0) : rs.Perm qs := by
  -- Invert the ordinary generating series to order R. The denominator has degree at most R.
  sorry

theorem labelled_rate (rs : List ℝ) (b : ℝ) :
    deriv (mean (rs++[b])) 0 - deriv (mean rs) 0 = b := by rw [drift, initial]; ring

theorem certified_error (rs : List ℝ) (hr : Positive rs) (t : ℝ) (ht : 0 ≤ t)
    (K : ℕ) (hk : rs.sum*t < (K+2:ℕ)) :
    0 ≤ mean rs t - approx rs t K ∧ mean rs t - approx rs t K ≤ errorBound rs t K := by
  -- Expand the entire mean; each complete homogeneous coefficient is at most
  -- rs.sum^j. Sum the geometric bound with ratio rs.sum*t/(K+2).
  sorry

end HigherYule
