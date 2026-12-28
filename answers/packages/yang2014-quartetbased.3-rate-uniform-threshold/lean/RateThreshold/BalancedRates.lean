module

public import RateThreshold.BalancedSeparation
public import RateThreshold.Rates

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace RateThreshold

theorem fidelity_sixth_power (r a : ℝ) :
    (Real.exp (-(r*a)/6))^6 = fidelity r a := by
  rw [← Real.exp_natCast_mul]
  congr 1
  norm_num; ring

theorem balanced_rate_strict {a b s r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : (a+b)/6 ≤ s) :
    balancedFalse (fidelity r a) (fidelity r b) (fidelity r s) <
        balancedMean (fidelity r a) (fidelity r b) (fidelity r s)/3 ∧
      balancedMean (fidelity r a) (fidelity r b) (fidelity r s)/3 <
        balancedTrue (fidelity r a) (fidelity r b) (fidelity r s) := by
  let u := Real.exp (-(r*a)/6)
  let v := Real.exp (-(r*b)/6)
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  have hu' : u < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith [mul_pos hr ha]
  have hv' : v < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith [mul_pos hr hb]
  have hy : fidelity r s ≤ u*v := by
    dsimp [fidelity, u, v]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hs hr.le]
  have h := balanced_separation hu hu' hv hv' (fidelity_pos r s).le hy
  simpa only [u, v, fidelity_sixth_power] using h

theorem balanced_rate_sufficiency {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : (a+b)/6 ≤ s) :
    BalancedRateUniform a b s (1/3) := by
  intro r hr
  have h := balanced_rate_strict ha hb hr hs
  dsimp [Correct]
  constructor <;> linarith [h.1, h.2]

theorem balanced_saturation_limits {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    Tendsto (fun r : ℝ => balancedTrue (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => balancedFalse (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => balancedMean (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (9/64)) := by
  have hx := fidelity_tendsto_zero ha
  have hz := fidelity_tendsto_zero hb
  have hy := fidelity_tendsto_zero hs
  have hxyz := hx.prodMk_nhds (hz.prodMk_nhds hy)
  have hp : Continuous fun q : ℝ × (ℝ × ℝ) => balancedTrue q.1 q.2.1 q.2.2 := by
    unfold balancedTrue
    fun_prop
  have hf : Continuous fun q : ℝ × (ℝ × ℝ) => balancedFalse q.1 q.2.1 q.2.2 := by
    unfold balancedFalse
    fun_prop
  have hd : Continuous fun q : ℝ × (ℝ × ℝ) => balancedMean q.1 q.2.1 q.2.2 := by
    unfold balancedMean balancedPendant balancedSame balancedCross
    fun_prop
  constructor
  · simpa [balancedTrue, Function.comp_def] using hp.continuousAt.tendsto.comp hxyz
  constructor
  · simpa [balancedFalse, Function.comp_def] using hf.continuousAt.tendsto.comp hxyz
  · have h := hd.continuousAt.tendsto.comp hxyz
    norm_num [balancedMean, balancedPendant, balancedSame, balancedCross, Function.comp_def] at h ⊢
    exact h

theorem balanced_threshold_unique {a b s θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h : BalancedRateUniform a b s θ) : θ = 1/3 := by
  obtain ⟨hp, hf, hd⟩ := balanced_saturation_limits ha hb hs
  have he : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  have hlow : (3/64 : ℝ) ≤ θ*(9/64) := by
    apply le_of_tendsto_of_tendsto hf (hd.const_mul θ)
    filter_upwards [he] with r hr
    exact (h r hr).1.le
  have hupp : θ*(9/64) ≤ (3/64 : ℝ) := by
    apply le_of_tendsto_of_tendsto (hd.const_mul θ) hp
    filter_upwards [he] with r hr
    exact (h r hr).2
  linarith

theorem balanced_true_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedTrue (fidelity r a) (fidelity r b) (fidelity r s))
      (3*s/4) 0 := by
  have hx := fidelity_derivative a
  have hz := fidelity_derivative b
  have hy := fidelity_derivative s
  have h := (((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      ((hx.pow 2).const_mul 3)).add ((hz.pow 2).const_mul 3)).add
      (((hx.pow 2).mul (hz.pow 2)).const_mul 9)).sub
      (((((hx.mul hz).mul hy).mul (hx.add_const 1)).mul
        (hz.add_const 1)).const_mul 4)).const_mul 3 |>.div_const 64
  convert h using 1
  · funext r
    simp [balancedTrue]; ring
  · norm_num [fidelity]; ring

theorem balanced_cross_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedCross (fidelity r a) (fidelity r b) (fidelity r s))
      (3*a/4) 0 := by
  have hx := fidelity_derivative a
  have hz := fidelity_derivative b
  have hy := fidelity_derivative s
  have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hx).mul
      (((((hx.mul hz).mul hy).mul (hz.add_const 1)).const_mul 4).add
        ((hx.add_const 1).mul ((hz.pow 2).add_const 3)))).const_mul 3 |>.div_const 64
  convert h using 1
  · funext r
    simp [balancedCross]; ring
  · norm_num [fidelity]; ring

theorem balanced_same_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedSame (fidelity r a) (fidelity r b) (fidelity r s))
      (3*a/4) 0 := by
  have hx := fidelity_derivative a
  have hz := fidelity_derivative b
  have hy := fidelity_derivative s
  have hcorr := ((hz.mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hx)).mul
      ((hz.mul (hx.add_const 1)).sub ((hx.mul hy).mul (hz.add_const 1)))).const_mul 3
      |>.div_const 8
  have h := (balanced_cross_derivative a b s).add hcorr
  convert h using 1
  · funext r
    simp [balancedSame]; ring
  · norm_num [fidelity]

/-- Equal first derivatives control a minimum, including at switching points. -/
theorem common_min_right_slope {f g : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hg : HasDerivAt g d 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) :
    Tendsto (fun r : ℝ => r⁻¹ * min (f r) (g r)) (𝓝[>] 0) (𝓝 d) := by
  have hfl : Tendsto (fun r : ℝ => r⁻¹ * f r) (𝓝[>] 0) (𝓝 d) := by
    simpa [hf₀, smul_eq_mul] using hf.tendsto_slope_zero_right
  have hgl : Tendsto (fun r : ℝ => r⁻¹ * g r) (𝓝[>] 0) (𝓝 d) := by
    simpa [hg₀, smul_eq_mul] using hg.tendsto_slope_zero_right
  have hm : Tendsto (fun r : ℝ => min (r⁻¹*f r) (r⁻¹*g r)) (𝓝[>] 0) (𝓝 d) := by
    simpa using hfl.min hgl
  apply hm.congr'
  filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with r hr
  exact (mul_min_of_nonneg (f r) (g r) (inv_nonneg.mpr (le_of_lt hr))).symm

theorem balanced_mean_right_slope (a b s : ℝ) :
    Tendsto (fun r : ℝ => r⁻¹ * balancedMean
      (fidelity r a) (fidelity r b) (fidelity r s))
      (𝓝[>] 0) (𝓝 (3*(a+b)/8)) := by
  have hx := common_min_right_slope (balanced_cross_derivative a b s)
    (balanced_same_derivative a b s)
    (by norm_num [balancedCross, fidelity])
    (by norm_num [balancedSame, balancedCross, fidelity])
  have hz := common_min_right_slope (balanced_cross_derivative b a s)
    (balanced_same_derivative b a s)
    (by norm_num [balancedCross, fidelity])
    (by norm_num [balancedSame, balancedCross, fidelity])
  have hm := (hx.add hz).div_const (2 : ℝ)
  convert hm using 1
  · funext r
    unfold balancedMean balancedPendant
    ring
  · congr 1
    ring

theorem balanced_geometry_necessary {a b s θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h : BalancedRateUniform a b s θ) : (a+b)/6 ≤ s := by
  have hθ := balanced_threshold_unique ha hb hs h
  subst θ
  have hp₀ : balancedTrue (fidelity 0 a) (fidelity 0 b) (fidelity 0 s) = 0 := by
    norm_num [balancedTrue, fidelity]
  have hp : Tendsto (fun r : ℝ => r⁻¹ * balancedTrue
      (fidelity r a) (fidelity r b) (fidelity r s)) (𝓝[>] 0) (𝓝 (3*s/4)) := by
    simpa only [zero_add, hp₀, sub_zero, smul_eq_mul] using
      (balanced_true_derivative a b s).tendsto_slope_zero_right
  have hd := balanced_mean_right_slope a b s
  have hbound : (3*(a+b)/8)/3 ≤ 3*s/4 := by
    apply le_of_tendsto_of_tendsto (hd.div_const 3) hp
    filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with r hr
    have hi := mul_le_mul_of_nonneg_left (h r hr).2
      (inv_nonneg.mpr (le_of_lt hr))
    nlinarith
  linarith

theorem balanced_rate_uniform_iff {a b s θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    BalancedRateUniform a b s θ ↔ θ = 1/3 ∧ (a+b)/6 ≤ s := by
  constructor
  · intro h
    exact ⟨balanced_threshold_unique ha hb hs h, balanced_geometry_necessary ha hb hs h⟩
  · rintro ⟨rfl, h⟩
    exact balanced_rate_sufficiency ha hb h

theorem balanced_percentage_iff {a b s c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    BalancedRateUniform a b s (c/100) ↔ c = 100/3 ∧ (a+b)/6 ≤ s := by
  rw [balanced_rate_uniform_iff ha hb hs]
  constructor
  · rintro ⟨h,hs'⟩
    have hc := (div_eq_iff (by norm_num : (100:ℝ) ≠ 0)).mp h
    exact ⟨by linarith, hs'⟩
  · rintro ⟨rfl,hs'⟩
    exact ⟨by norm_num, hs'⟩

end RateThreshold
