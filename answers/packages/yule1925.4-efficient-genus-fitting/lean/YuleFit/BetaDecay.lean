module
public import YuleFit.BetaMoments
public import YuleFit.TaylorIdentifiability
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open Filter

lemma continuous_beta_bound (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0:ℝ) 1)) :
    ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, ‖∫ z : ℝ in 0..1,f z*(1-z)^k‖≤C/(k+1:ℝ) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hC0 : 0≤C := (norm_nonneg (f 0)).trans (hC 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨C,hC0,fun k => ?_⟩
  have geom : Continuous (fun z : ℝ => (1-z)^k) := (continuous_const.sub continuous_id).pow k
  have normInt : IntervalIntegrable (fun z : ℝ => ‖f z‖*(1-z)^k) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one,Pi.mul_def] using hf.norm.mul geom.continuousOn
  calc ‖∫ z : ℝ in 0..1,f z*(1-z)^k‖ ≤ ∫ z : ℝ in 0..1,‖f z*(1-z)^k‖ :=
         intervalIntegral.norm_integral_le_integral_norm zero_le_one
       _ = ∫ z : ℝ in 0..1,‖f z‖*(1-z)^k := by
         apply intervalIntegral.integral_congr
         intro z hz
         rw [Set.uIcc_of_le zero_le_one] at hz
         simp only [norm_mul,norm_pow,Real.norm_of_nonneg (sub_nonneg.mpr hz.2)]
       _ ≤ ∫ z : ℝ in 0..1,C*(1-z)^k := by
         apply intervalIntegral.integral_mono_on zero_le_one normInt ((beta_kernel_integrable k).const_mul C)
         intro z hz
         exact mul_le_mul_of_nonneg_right (hC z hz) (pow_nonneg (sub_nonneg.mpr hz.2) k)
       _ = C/(k+1:ℝ) := by rw [intervalIntegral.integral_const_mul,beta_zero]; ring

lemma continuous_beta_tendsto_zero (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0:ℝ) 1)) :
    Tendsto (fun k : ℕ => ∫ z : ℝ in 0..1,f z*(1-z)^k) atTop (nhds 0) := by
  obtain ⟨C,hC,bound⟩ := continuous_beta_bound f hf
  apply squeeze_zero_norm bound
  simpa only [div_eq_mul_inv,one_mul,mul_zero] using (inverse_shift_limit 1).const_mul C

lemma affine_limit_zero (A B : ℝ)
    (h : Tendsto (fun k : ℕ => A+B*(k:ℝ)) atTop (nhds 0)) : A=0 ∧ B=0 := by
  have shifted := h.comp (tendsto_add_atTop_nat 1)
  have limitB : Tendsto (fun _ : ℕ => B) atTop (nhds 0) := by
    convert shifted.sub h using 1
    · ext k
      simp only [Function.comp_def,Nat.cast_add,Nat.cast_one]
      ring
    · norm_num
  have zeroB : B=0 := tendsto_nhds_unique tendsto_const_nhds limitB
  have limitA : Tendsto (fun _ : ℕ => A) atTop (nhds 0) := by simpa only [zeroB,zero_mul,add_zero] using h
  exact ⟨tendsto_nhds_unique tendsto_const_nhds limitA,zeroB⟩

end YuleFit
