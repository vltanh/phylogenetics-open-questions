module
public import YuleRates.Forcing
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

lemma upper_damped_bound (a b f : ℝ → ℝ) (c D M T u : ℝ)
    (hc : 0 < c) (hD : 0 < D) (hM : 0 ≤ M) (hu : T ≤ u)
    (hf : ∀ t ≥ T, HasDerivAt f (-a t*f t+b t) t)
    (ha : ∀ t ≥ T, c ≤ a t) (hb : ∀ t ≥ T, b t < D) (h0 : f T ≤ M) :
    f u ≤ M*Real.exp (-c*(u-T))+D/c := by
  let B : ℝ → ℝ := fun t => M*Real.exp (-c*(t-T))+D/c
  let B' : ℝ → ℝ := fun t => -c*M*Real.exp (-c*(t-T))
  have hB (t : ℝ) : HasDerivAt B (B' t) t := by
    have hlin : HasDerivAt (fun s : ℝ => -c*(s-T)) (-c) t := by
      convert ((hasDerivAt_id t).sub_const T).const_smul (-c) using 1 <;> first | rfl | simp [smul_eq_mul]
    convert (hlin.exp.const_smul M).add_const (D/c) using 1 <;>
      first | rfl | (simp only [smul_eq_mul]; ring)
  have hBc (t : ℝ) : 0 ≤ B t :=
    add_nonneg (mul_nonneg hM (Real.exp_pos _).le) (div_pos hD hc).le
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun t => -a t*f t+b t) (B := B) (B' := B')
    (fun t ht => (hf t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hf t ht.1).hasDerivWithinAt)
    (show f T ≤ B T by dsimp only [B]; simp only [sub_self,mul_zero,Real.exp_zero,mul_one]; linarith [div_pos hD hc])
    hB (fun t ht heq => ?_) ⟨hu,le_rfl⟩
  have hm := mul_nonneg (sub_nonneg.mpr (ha t ht.1)) (hBc t)
  have hbc := hb t ht.1
  have hdiv : c*(D/c) = D := mul_div_cancel₀ D hc.ne'
  rw [heq]
  dsimp only [B,B'] at *
  nlinarith

lemma damped_bound (a b f : ℝ → ℝ) (c D T u : ℝ)
    (hc : 0 < c) (hD : 0 < D) (hu : T ≤ u)
    (hf : ∀ t ≥ T, HasDerivAt f (-a t*f t+b t) t)
    (ha : ∀ t ≥ T, c ≤ a t) (hb : ∀ t ≥ T, |b t| < D) :
    |f u| ≤ |f T| *Real.exp (-c*(u-T))+D/c := by
  have hupper := upper_damped_bound a b f c D (|f T|) T u hc hD (abs_nonneg _) hu hf ha
    (fun t ht => lt_of_le_of_lt (le_abs_self _) (hb t ht)) (le_abs_self _)
  have hneg : ∀ t ≥ T, HasDerivAt (fun s => -f s) (-a t*(-f t)+(-b t)) t := by
    intro t ht
    convert (hf t ht).neg using 1 <;> first | rfl | ring
  have hlower := upper_damped_bound a (fun t => -b t) (fun t => -f t) c D (|f T|) T u
    hc hD (abs_nonneg _) hu hneg ha
    (fun t ht => lt_of_le_of_lt (neg_le_abs _) (hb t ht)) (neg_le_abs _)
  exact abs_le.mpr ⟨by linarith,hupper⟩

lemma exp_tail_zero (c T M : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => M*Real.exp (-c*(t-T))) atTop (nhds 0) := by
  have hs : Tendsto (fun t : ℝ => t-T) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using
      (tendsto_id.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℝ => -T) atTop (nhds (-T))))
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hs.const_mul_atTop hc)
  convert (tendsto_const_nhds.mul he : Tendsto (fun t : ℝ => M*Real.exp (-(c*(t-T)))) atTop (nhds (M*0))) using 1
  · funext t
    rw [neg_mul]
  · simp

lemma damped_converges_zero (a b f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hf : ∀ t ≥ 0, HasDerivAt f (-a t*f t+b t) t)
    (ha : ∀ t ≥ 0, c ≤ a t) (hb : Tendsto b atTop (nhds 0)) :
    Tendsto f atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let D := c*ε/2
  have hD : 0 < D := by dsimp [D]; positivity
  have hbsmall : ∀ᶠ t in atTop, |b t| < D := by
    have hh := hb.norm.eventually (gt_mem_nhds (show ‖(0:ℝ)‖ < D by simpa using hD))
    simpa only [Real.norm_eq_abs] using hh
  obtain ⟨T,hT⟩ := eventually_atTop.1 hbsmall
  let T0 := max T 0
  have hT0 : 0 ≤ T0 := le_max_right _ _
  have he := (exp_tail_zero c T0 (|f T0|) hc).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨S,hS⟩ := eventually_atTop.1 he
  refine ⟨max T0 S,?_⟩
  intro u hu
  have hTu : T0 ≤ u := (le_max_left _ _).trans hu
  have hSu : S ≤ u := (le_max_right _ _).trans hu
  have hbound := damped_bound a b f c D T0 u hc hD hTu
    (fun t ht => hf t (hT0.trans ht)) (fun t ht => ha t (hT0.trans ht))
    (fun t ht => hT t ((le_max_left _ _).trans ht))
  have hdiv : D/c = ε/2 := by dsimp [D]; field_simp
  rw [hdiv] at hbound
  rw [Real.dist_eq,sub_zero]
  linarith [hS u hSu]

lemma damped_uniform_bound (a b f : ℝ → ℝ) (c D T u : ℝ)
    (hc : 0 < c) (hD : 0 < D) (hu : T ≤ u)
    (hf : ∀ t ≥ T, HasDerivAt f (-a t*f t+b t) t)
    (ha : ∀ t ≥ T, c ≤ a t) (hb : ∀ t ≥ T, |b t| < D) :
    |f u| ≤ |f T|+D/c := by
  have hh := damped_bound a b f c D T u hc hD hu hf ha hb
  have he : Real.exp (-c*(u-T)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hm : |f T| * Real.exp (-c*(u-T)) ≤ |f T| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (abs_nonneg (f T))
  linarith

end YuleRates
