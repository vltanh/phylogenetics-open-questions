import StarDensity.Main

/-! The actual Gaussian kernel is positive, has positive derivative, and its logarithm is an
order isomorphism of the real line. Static source reviewed; no compilation has been run. -/
namespace StarDensity
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

theorem kernel_integrable (z : ℝ) :
    Integrable (fun u : ℝ => Real.exp (z*u-u^2/2)) := by
  have hb : Integrable (fun u : ℝ => Real.exp (z^2) * Real.exp (-(1/4 : ℝ)*u^2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ)<1/4)).const_mul _
  refine hb.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (z-u/2)]

theorem kernel_derivative_data (z : ℝ) :
    IntegrableOn (fun u : ℝ => u * Real.exp (z*u-u^2/2)) (Ioi 0) ∧
    HasDerivAt kernel (kernelPrime z) z := by
  let M : ℝ := |z|+1
  let bound : ℝ → ℝ := fun u => Real.exp (M^2) * (|u| * Real.exp (-(1/4 : ℝ)*u^2))
  have hb : Integrable bound := by
    convert ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ)<1/4)).norm).const_mul
      (Real.exp (M^2)) using 1
    funext u
    simp [bound, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hd : ∀ x u : ℝ,
      HasDerivAt (fun t => Real.exp (t*u-u^2/2)) (u*Real.exp (x*u-u^2/2)) x := by
    intro x u
    simpa [mul_comm] using (((hasDerivAt_id' x).mul_const u).sub_const (u^2/2)).exp
  have hbound : ∀ u x : ℝ, x ∈ Ioo (z-1) (z+1) →
      ‖u*Real.exp (x*u-u^2/2)‖ ≤ bound u := by
    intro u x hx
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hl : -M ≤ x := by dsimp [M]; linarith [neg_abs_le z, hx.1]
    have hu : x ≤ M := by dsimp [M]; linarith [le_abs_self z, hx.2]
    have hs : x^2 ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0≤M+x)]
    have he : x*u-u^2/2 ≤ M^2+(-(1/4 : ℝ)*u^2) := by
      nlinarith [sq_nonneg (x-u/2)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |u| * Real.exp (M^2+(-(1/4 : ℝ)*u^2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (abs_nonneg _)
      _ = bound u := by rw [Real.exp_add]; dsimp [bound]; ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x u : ℝ => Real.exp (x*u-u^2/2))
    (F' := fun x u : ℝ => u*Real.exp (x*u-u^2/2))
    (s := Ioo (z-1) (z+1)) (bound := bound)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun x =>
      (show Continuous (fun u : ℝ => Real.exp (x*u-u^2/2)) by fun_prop).aestronglyMeasurable)
    (kernel_integrable z).integrableOn
    (show AEStronglyMeasurable (fun u : ℝ => u*Real.exp (z*u-u^2/2))
      (volume.restrict (Ioi (0 : ℝ))) from
      (show Continuous (fun u : ℝ => u*Real.exp (z*u-u^2/2)) by fun_prop).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u x hx => hbound u x hx) hb.integrableOn
    (Filter.Eventually.of_forall fun u x _ => hd x u)
  simpa only [kernel, kernelPrime] using h

theorem kernel_pos (z : ℝ) : 0 < kernel z := by
  have hs : Function.support (fun u : ℝ => Real.exp (z*u-u^2/2)) ∩ Ioi 0 = Ioi 0 := by
    rw [inter_eq_right]
    intro u _
    exact (Real.exp_pos _).ne'
  rw [kernel, setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [hs, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · exact Filter.Eventually.of_forall fun u => (Real.exp_pos _).le
  · exact (kernel_integrable z).integrableOn

theorem kernelPrime_pos (z : ℝ) : 0 < kernelPrime z := by
  have hs : Function.support (fun u : ℝ => u*Real.exp (z*u-u^2/2)) ∩ Ioi 0 = Ioi 0 := by
    rw [inter_eq_right]
    intro u hu
    exact mul_ne_zero (ne_of_gt hu) (Real.exp_pos _).ne'
  rw [kernelPrime, setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [hs, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact (mul_pos hu (Real.exp_pos _)).le
  · exact (kernel_derivative_data z).1

theorem kernel_hasDerivAt (z : ℝ) : HasDerivAt kernel (kernelPrime z) z :=
  (kernel_derivative_data z).2

theorem kernel_strictMono : StrictMono kernel :=
  strictMono_of_hasDerivAt_pos kernel_hasDerivAt kernelPrime_pos

theorem kernel_continuous : Continuous kernel :=
  continuous_iff_continuousAt.mpr fun z => (kernel_hasDerivAt z).continuousAt

theorem kernel_negative_bound (z : ℝ) (hz : z < 0) : kernel z ≤ -1/z := by
  calc
    kernel z ≤ ∫ u in Ioi (0 : ℝ), Real.exp (z*u) := by
      apply setIntegral_mono_on (kernel_integrable z).integrableOn
        (integrableOn_exp_mul_Ioi hz 0) measurableSet_Ioi
      intro u _
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg u]
    _ = -1/z := by rw [integral_exp_mul_Ioi hz]; simp

theorem kernel_positive_bound (z : ℝ) (hz : 0 ≤ z) : Real.exp (z-2) ≤ kernel z := by
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := by
    intro u hu
    exact lt_of_lt_of_le (by norm_num) hu.1
  calc
    Real.exp (z-2) = ∫ u in Icc (1 : ℝ) 2, Real.exp (z-2) := by
      simp [MeasureTheory.setIntegral_const, Measure.real]
    _ ≤ ∫ u in Icc (1 : ℝ) 2, Real.exp (z*u-u^2/2) := by
      apply setIntegral_mono_on
        (show IntegrableOn (fun _ : ℝ => Real.exp (z-2)) (Icc 1 2) from
          continuous_const.integrableOn_Icc)
        (kernel_integrable z).integrableOn measurableSet_Icc
      intro u hu
      apply Real.exp_le_exp.mpr
      have hsq : u^2 ≤ 4 := by nlinarith [hu.1, hu.2]
      nlinarith [mul_nonneg hz (sub_nonneg.mpr hu.1)]
    _ ≤ kernel z := by
      exact setIntegral_mono_set (kernel_integrable z).integrableOn
        (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hsub)

theorem kernelLog_strictMono : StrictMono kernelLog := by
  intro x y h
  exact Real.log_lt_log (kernel_pos x) (kernel_strictMono h)

theorem kernelLog_surjective : Function.Surjective kernelLog := by
  intro y
  let L : ℝ := -2 / Real.exp y
  let U : ℝ := |y|+3
  have he : 0 < Real.exp y := Real.exp_pos _
  have hL : L < 0 := by
    dsimp [L]
    exact div_neg_of_neg_of_pos (by norm_num) he
  have hlo : kernel L ≤ Real.exp y := by
    have h := kernel_negative_bound L hL
    have hval : -1/L=Real.exp y/2 := by dsimp [L]; field_simp [ne_of_gt he]; ring
    rw [hval] at h
    linarith
  have hhi : Real.exp y ≤ kernel U := by
    have h := kernel_positive_bound U (by dsimp [U]; positivity)
    have hu : y ≤ U-2 := by dsimp [U]; linarith [le_abs_self y]
    exact (Real.exp_le_exp.mpr hu).trans h
  obtain ⟨x, hx⟩ := intermediate_value_univ₂ kernel_continuous
    (continuous_const : Continuous (fun _ : ℝ => Real.exp y)) hlo hhi
  refine ⟨x, ?_⟩
  dsimp [kernelLog]
  rw [hx, Real.log_exp]

theorem kernel_log_iso_exists : ∃ g : ℝ ≃o ℝ, ∀ z, g z = kernelLog z := by
  let g : ℝ ≃o ℝ := OrderIso.ofBijective kernelLog
    ⟨kernelLog_strictMono.injective, kernelLog_surjective⟩
    (fun _ _ => kernelLog_strictMono.le_iff_le)
  exact ⟨g, fun _ => rfl⟩

theorem actual_kernel_inverse :
    ∃ g : ℝ ≃o ℝ, (∀ z, g z = kernelLog z) ∧
      ∀ a b c : ℝ, ∃! t : ℝ, scalarSum g a b c t = 0 := by
  obtain ⟨g, hg⟩ := kernel_log_iso_exists
  exact ⟨g, hg, scalar_root_existsUnique g⟩

theorem kernelSlope_pos (z : ℝ) : 0 < kernelSlope z :=
  div_pos (kernelPrime_pos z) (kernel_pos z)

theorem kernel_hasDerivAt_slope (z : ℝ) :
    HasDerivAt kernel (kernel z * kernelSlope z) z := by
  convert kernel_hasDerivAt z using 1
  dsimp [kernelSlope]
  field_simp [ne_of_gt (kernel_pos z)]

theorem weighted_kernel_hasDerivAt (z w : ℝ) :
    HasDerivAt (fun x => w*kernel x) ((w*kernel z)*kernelSlope z) z := by
  convert (kernel_hasDerivAt_slope z).const_mul w using 1 <;> ring

theorem actual_kernel_jacobian_positive (x y u v w : ℝ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) :
    0 < jacobian (u*kernel x) (v*kernel y) (w*kernel (-x-y))
      (kernelSlope x) (kernelSlope y) (kernelSlope (-x-y)) := by
  exact jacobian_positive _ _ _ _ _ _
    (mul_pos hu (kernel_pos _)) (mul_pos hv (kernel_pos _))
    (mul_pos hw (kernel_pos _)) (kernelSlope_pos _) (kernelSlope_pos _)
    (kernelSlope_pos _)


theorem actual_posterior_inverse_exists (p q r u v w : ℝ)
    (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (hs : p+q+r=1) :
    ∃ x y z : ℝ, x+y+z=0 ∧
      (u*kernel x)/(u*kernel x+v*kernel y+w*kernel z)=p ∧
      (v*kernel y)/(u*kernel x+v*kernel y+w*kernel z)=q ∧
      (w*kernel z)/(u*kernel x+v*kernel y+w*kernel z)=r := by
  obtain ⟨g, hg⟩ := kernel_log_iso_exists
  let a := Real.log p-Real.log u
  let b := Real.log q-Real.log v
  let c := Real.log r-Real.log w
  obtain ⟨t, ht, _⟩ := scalar_root_existsUnique g a b c
  refine ⟨g.symm (t+a), g.symm (t+b), g.symm (t+c), ?_, ?_⟩
  · exact ht
  · have hkg : ∀ z : ℝ, Real.exp (g z)=kernel z := by
      intro z
      rw [hg]
      exact Real.exp_log (kernel_pos z)
    have h := decoded_normalization g p q r u v w t hp hq hr hu hv hw hs
    simpa only [hkg, a, b, c, sub_eq_add_neg, add_assoc] using h

theorem actual_kernel_ratio_injective (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx : x₁+x₂+x₃=0) (hy : y₁+y₂+y₃=0)
    (h₁ : kernel x₁/kernel x₃=kernel y₁/kernel y₃)
    (h₂ : kernel x₂/kernel x₃=kernel y₂/kernel y₃) :
    x₁=y₁ ∧ x₂=y₂ ∧ x₃=y₃ := by
  obtain ⟨g, hg⟩ := kernel_log_iso_exists
  have hlog₁ : kernelLog x₁-kernelLog x₃=kernelLog y₁-kernelLog y₃ := by
    have h := congrArg Real.log h₁
    simpa only [kernelLog, Real.log_div (ne_of_gt (kernel_pos x₁)) (ne_of_gt (kernel_pos x₃)),
      Real.log_div (ne_of_gt (kernel_pos y₁)) (ne_of_gt (kernel_pos y₃))] using h
  have hlog₂ : kernelLog x₂-kernelLog x₃=kernelLog y₂-kernelLog y₃ := by
    have h := congrArg Real.log h₂
    simpa only [kernelLog, Real.log_div (ne_of_gt (kernel_pos x₂)) (ne_of_gt (kernel_pos x₃)),
      Real.log_div (ne_of_gt (kernel_pos y₂)) (ne_of_gt (kernel_pos y₃))] using h
  apply equal_logodds_plane_unique g x₁ x₂ x₃ y₁ y₂ y₃ hx hy
  · simpa only [hg] using hlog₁
  · simpa only [hg] using hlog₂

end
end StarDensity
