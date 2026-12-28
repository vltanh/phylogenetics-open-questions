import LineageLimit

namespace AncestralLineages
open ProbabilityTheory MeasureTheory Filter Set Topology
open scoped ENNReal

theorem exponential_tail {x : ℝ} (hx : 0≤x) : (expMeasure 1).real (Ioi x) = Real.exp (-x) := by
  letI := isProbabilityMeasureExponential (show (0:ℝ)<1 by norm_num)
  have hc := exponentialCDFReal_eq (r:=1) (by norm_num) x
  rw [exponentialCDFReal,cdf_eq_real,if_pos hx,one_mul] at hc
  rw [← compl_Iic,measureReal_compl measurableSet_Iic,hc]
  simp

theorem exp_positive : ∀ᵐ e ∂(expMeasure 1), (0:ℝ)<e := by
  letI := isProbabilityMeasureExponential (show (0:ℝ)<1 by norm_num)
  have hc := exponentialCDFReal_eq (r:=1) (by norm_num) 0
  rw [exponentialCDFReal,cdf_eq_real] at hc
  apply ae_iff.mpr
  change (expMeasure 1) {a | ¬ (0:ℝ) < a} = 0
  simp only [not_lt]
  apply (measureReal_eq_zero_iff (μ:=expMeasure 1) (s := Iic (0:ℝ)) (by finiteness)).mp
  simpa using hc

noncomputable def limitLaw (M : ℝ) : Measure ℝ := (expMeasure 1).map (transformed M)
theorem measurable_transform (M : ℝ) : Measurable (transformed M) := by unfold transformed; fun_prop

theorem limitLaw_tail {M : ℝ} (hM : 0 < M) (w : ℝ) :
    (limitLaw M).real (Ioi w) = limitSurvival M w := by
  letI := isProbabilityMeasureExponential (show (0:ℝ)<1 by norm_num)
  have hm : (limitLaw M).real (Ioi w) = (expMeasure 1).real (transformed M ⁻¹' Ioi w) := by
    rw [limitLaw,measureReal_def,Measure.map_apply (measurable_transform _) measurableSet_Ioi,measureReal_def]
  rw [hm]
  by_cases hw : w≤0
  · rw [limitSurvival,if_pos hw]
    calc _ = (expMeasure 1).real univ := by
              apply measureReal_congr
              filter_upwards [exp_positive] with e he
              exact propext (iff_of_true (hw.trans_lt (transform_range hM he).1) (mem_univ e))
         _ = _ := by simp
  · by_cases hwM : w<M
    · rw [limitSurvival,if_neg hw,if_pos hwM,← exponential_tail (x := inverseLevel M w)
        (div_nonneg (mul_nonneg (sq_nonneg _) (le_of_not_ge hw)) (sub_nonneg.mpr hwM.le))]
      apply measureReal_congr
      filter_upwards [exp_positive] with e he
      exact propext (transformed_exceeds hM he.le hwM)
    · rw [limitSurvival,if_neg hw,if_neg hwM,← measureReal_empty (μ := expMeasure 1)]
      apply measureReal_congr
      filter_upwards [exp_positive] with e he
      exact propext (iff_of_false (not_lt.mpr ((transform_range hM he).2.le.trans (le_of_not_gt hwM)))
        (show ¬ e ∈ (∅ : Set ℝ) from fun h => h))

/-- Strict positivity and the upper support endpoint hold almost surely. -/
theorem limitLaw_support {M : ℝ} (hM : 0<M) : ∀ᵐ w ∂limitLaw M, w ∈ Ioo 0 M := by
  apply (ae_map_iff (p := fun w : ℝ => w ∈ Ioo 0 M) (measurable_transform M).aemeasurable measurableSet_Ioo).mpr
  filter_upwards [exp_positive] with e he using transform_range hM he

theorem lineage_survival_converges (source : JansonCutTail) {M : ℝ} (hM : 0<M) (w : ℝ) :
    Tendsto (fun n => uniformLeafTail n M w) atTop (𝓝 ((limitLaw M).real (Ioi w))) := by
  rw [limitLaw_tail hM]
  exact distribution_limit source hM w

theorem gamma_two_tail {x : ℝ} (hx : 0≤x) : (gammaMeasure 2 1).real (Ioi x) = gammaTail x := by
  rw [gammaMeasure,measureReal_def,withDensity_apply _ measurableSet_Ioi]
  have hint : (∫ y in Ioi x, gammaPDFReal 2 1 y) = (∫⁻ y in Ioi x, gammaPDF 2 1 y).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => gammaPDFReal_nonneg (by norm_num) (by norm_num) y)
      (measurable_gammaPDFReal 2 1).aestronglyMeasurable.restrict
  rw [← hint]
  have he : (∫ y in Ioi x, gammaPDFReal 2 1 y) = ∫ y in Ioi x, y*Real.exp (-y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    norm_num [gammaPDFReal,if_pos (hx.trans (le_of_lt hy)),Real.Gamma_two]
  rw [he]
  have hd (y : ℝ) (_ : y ∈ Ici x) : HasDerivAt (fun u => -gammaTail u) (y*Real.exp (-y)) y := by
    have hh := (((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)).mul ((hasDerivAt_id y).neg.exp)).neg
    convert hh using 1
    simp; ring
  have hlim : Tendsto (fun u => -gammaTail u) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.add (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).neg
    simpa [gammaTail,add_mul] using hh
  have hh := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun y hy => mul_nonneg (hx.trans (le_of_lt hy)) (Real.exp_pos _).le) hlim
  simpa using hh

end AncestralLineages
