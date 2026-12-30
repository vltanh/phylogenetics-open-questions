module

public import RateThreshold.Separation

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace RateThreshold

theorem fidelity_pos (r t : ℝ) : 0 < fidelity r t := Real.exp_pos _

theorem fidelity_lt_one {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : fidelity r t < 1 := by
  apply Real.exp_lt_one_iff.mpr
  exact neg_lt_zero.mpr (mul_pos hr ht)

theorem fidelity_cube (r t : ℝ) : (Real.exp (-(r*t)/3))^3 = fidelity r t := by
  rw [← Real.exp_natCast_mul]
  congr 1
  norm_num; ring

theorem rate_sufficiency {t s : ℝ} (ht : 0 < t) (hs : t/3 ≤ s) :
    RateUniform t s (1/3) := by
  intro r hr
  let z := Real.exp (-(r*t)/3)
  have hz : 0 < z := Real.exp_pos _
  have hz' : z < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith [mul_pos hr ht]
  have hy : fidelity r s ≤ z := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hs (le_of_lt hr)]
  have h := separation_correct hz hz' (le_of_lt (fidelity_pos r s)) hy
  simpa only [z, fidelity_cube] using h

theorem fidelity_tendsto_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => fidelity r t) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ht)
  simpa only [fidelity, Function.comp_def, id] using h

theorem saturation_limits {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Tendsto (fun r : ℝ => trueWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => falseWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => pendantWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (9/64)) := by
  have hx := fidelity_tendsto_zero ht
  have hy := fidelity_tendsto_zero hs
  have hp : Continuous fun q : ℝ × ℝ => trueWeight q.1 q.2 := by unfold trueWeight; fun_prop
  have hf : Continuous fun q : ℝ × ℝ => falseWeight q.1 q.2 := by unfold falseWeight; fun_prop
  have hd : Continuous fun q : ℝ × ℝ => pendantWeight q.1 q.2 := by unfold pendantWeight; fun_prop
  have hxy := hx.prodMk_nhds hy
  constructor
  · simpa [trueWeight, Function.comp_def] using hp.continuousAt.tendsto.comp hxy
  constructor
  · simpa [falseWeight, Function.comp_def] using hf.continuousAt.tendsto.comp hxy
  · have h := hd.continuousAt.tendsto.comp hxy
    norm_num [pendantWeight, Function.comp_def] at h ⊢
    exact h

theorem uniform_threshold_unique {t s θ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (h : RateUniform t s θ) : θ = 1/3 := by
  obtain ⟨hp,hf,hd⟩ := saturation_limits ht hs
  have he : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  have hlow : (3/64 : ℝ) ≤ θ*(9/64) := by
    apply le_of_tendsto_of_tendsto hf (hd.const_mul θ)
    filter_upwards [he] with r hr
    exact le_of_lt (h r hr).1
  have hupp : θ*(9/64) ≤ (3/64 : ℝ) := by
    apply le_of_tendsto_of_tendsto (hd.const_mul θ) hp
    filter_upwards [he] with r hr
    exact (h r hr).2
  linarith

theorem fidelity_derivative (t : ℝ) : HasDerivAt (fun r => fidelity r t) (-t) 0 := by
  convert (((hasDerivAt_id (0 : ℝ)).mul_const t).neg.exp) using 1 <;>
    simp [fidelity]

theorem true_derivative (t s : ℝ) :
    HasDerivAt (fun r => trueWeight (fidelity r t) (fidelity r s)) (3*s/4) 0 := by
  have hx := fidelity_derivative t
  have hy := fidelity_derivative s
  have h := ((((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hx.pow 2).const_mul 6)).add
      ((hx.pow 4).const_mul 9)).sub (((hx.pow 2).mul hy).const_mul 4)).sub
      (((hx.pow 3).mul hy).const_mul 8)).sub
      (((hx.pow 4).mul hy).const_mul 4)).const_mul 3 |>.div_const 64
  convert h using 1
  · funext r
    simp [trueWeight]; ring
  · norm_num [fidelity]; ring

theorem pendant_derivative (t s : ℝ) :
    HasDerivAt (fun r => pendantWeight (fidelity r t) (fidelity r s)) (3*t/4) 0 := by
  have hx := fidelity_derivative t
  have hy := fidelity_derivative s
  have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hx.pow 2)).mul
      (((hy.const_mul 4).add_const 1).mul (hx.pow 2) |>.add_const 3)).const_mul 3 |>.div_const 64
  convert h using 1
  · funext r
    simp [pendantWeight]; ring
  · norm_num [fidelity]; ring

theorem uniform_geometry_necessary {t s θ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (h : RateUniform t s θ) : t/3 ≤ s := by
  have hθ := uniform_threshold_unique ht hs h
  subst θ
  let g : ℝ → ℝ := fun r => trueWeight (fidelity r t) (fidelity r s) -
    pendantWeight (fidelity r t) (fidelity r s)/3
  have hg : HasDerivAt g (3*s/4 - t/4) 0 := by
    convert (true_derivative t s).sub ((pendant_derivative t s).div_const 3) using 1;
      simp; ring
  have hg₀ : g 0 = 0 := by norm_num [g, fidelity, trueWeight, pendantWeight]
  have hlim := hg.tendsto_slope_zero_right
  have hnonneg : 0 ≤ 3*s/4-t/4 := by
    apply ge_of_tendsto hlim
    filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with r hr
    have hr' : 0 < r := hr
    have hgr : 0 ≤ g r := by
      have hh := (h r hr').2
      dsimp [g]
      linarith
    simpa [hg₀, zero_add, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr hr'.le) hgr
  linarith

theorem rate_uniform_iff {t s θ : ℝ} (ht : 0 < t) (hs : 0 < s) :
    RateUniform t s θ ↔ θ = 1/3 ∧ t/3 ≤ s := by
  constructor
  · intro h
    exact ⟨uniform_threshold_unique ht hs h, uniform_geometry_necessary ht hs h⟩
  · rintro ⟨rfl,h⟩
    exact rate_sufficiency ht h

theorem no_other_percentage {t s c : ℝ} (ht : 0 < t) (hs : 0 < s) :
    RateUniform t s (c/100) ↔ c = 100/3 ∧ t/3 ≤ s := by
  rw [rate_uniform_iff ht hs]
  constructor
  · rintro ⟨h,hs'⟩
    have hc := (div_eq_iff (by norm_num : (100:ℝ) ≠ 0)).mp h
    exact ⟨by linarith, hs'⟩
  · rintro ⟨rfl,hs'⟩
    exact ⟨by norm_num, hs'⟩

end RateThreshold
