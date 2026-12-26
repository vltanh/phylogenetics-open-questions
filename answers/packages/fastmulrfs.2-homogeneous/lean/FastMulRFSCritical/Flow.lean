module
public import FastMulRFSCritical.FlowDefs

@[expose] public noncomputable section
namespace FastMulRFSCritical

private lemma growth_deriv (birth death t : ℝ) :
    HasDerivAt (flowGrowth birth death) (flowGrowth birth death t * (birth - death)) t := by
  unfold flowGrowth
  simpa using ((hasDerivAt_id' t).const_mul (birth - death)).exp

theorem flow_time_derivative (birth death t : ℝ) :
    HasDerivAt (flowTime birth death) (birth * flowGrowth birth death t) t := by
  unfold flowTime
  by_cases h : birth = death
  · simpa [h, flowGrowth] using (hasDerivAt_id' t).const_mul death
  · simp only [ite_eq_right h]
    apply ((((growth_deriv birth death t).sub_const 1).const_mul birth).div_const
      (birth - death)).congr_deriv
    field_simp [sub_ne_zero.mpr h]

theorem flow_time_nonneg (birth death t : ℝ) (hb : 0 ≤ birth) (ht : 0 ≤ t) :
    0 ≤ flowTime birth death t := by
  unfold flowTime
  rcases lt_trichotomy birth death with h | h | h
  · rw [ite_eq_right h.ne]
    exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hb
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) ht)))) (sub_nonpos.mpr h.le)
  · rw [ite_eq_left h]
    exact mul_nonneg hb ht
  · rw [ite_eq_right h.ne']
    exact div_nonneg (mul_nonneg hb (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr h.le) ht)))) (sub_nonneg.mpr h.le)

private lemma den_pos {u q : ℝ} (hu : 0 ≤ u) (hq : q ≤ 1) : 0 < flowDen u q :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu (sub_nonneg.mpr hq))

private lemma den_deriv (birth death q t : ℝ) :
    HasDerivAt (fun x => flowDen (flowTime birth death x) q)
      (birth * flowGrowth birth death t * (1 - q)) t :=
  ((flow_time_derivative birth death t).mul_const (1 - q)).const_add 1

theorem flow_pgf_derivative (birth death q t : ℝ) (hb : 0 ≤ birth) (ht : 0 ≤ t) (hq : q ≤ 1) :
    HasDerivAt (flowPGF birth death q)
      (birth * flowPGF birth death q t ^ 2 - (birth + death) * flowPGF birth death q t + death)
      t := by
  have hd := den_pos (flow_time_nonneg birth death t hb ht) hq
  apply ((((growth_deriv birth death t).mul_const (1 - q)).fun_div
    (den_deriv birth death q t) hd.ne').const_sub 1).congr_deriv
  unfold flowPGF
  field_simp
  ring

theorem flow_jac_derivative (birth death q t : ℝ) (hb : 0 ≤ birth) (ht : 0 ≤ t) (hq : q ≤ 1) :
    HasDerivAt (flowJac birth death q)
      ((2 * birth * flowPGF birth death q t - birth - death) * flowJac birth death q t) t := by
  have hd := den_pos (flow_time_nonneg birth death t hb ht) hq
  apply ((growth_deriv birth death t).fun_div ((den_deriv birth death q t).fun_pow 2)
    (pow_ne_zero 2 hd.ne')).congr_deriv
  unfold flowJac flowPGF
  norm_num
  field_simp
  ring

theorem flow_side_formula (birth death e a t : ℝ) (hb : 0 ≤ birth) (ht : 0 ≤ t)
    (he : e ≤ 1) (ha : e + a ≤ 1) :
    flowSide birth death e a t = flowGrowth birth death t * a /
      (flowDen (flowTime birth death t) e * flowDen (flowTime birth death t) (e + a)) := by
  have hd := den_pos (flow_time_nonneg birth death t hb ht) he
  have hd' := den_pos (flow_time_nonneg birth death t hb ht) ha
  unfold flowSide flowPGF
  field_simp
  unfold flowDen
  ring

theorem flow_primitive_derivative (e a b z u : ℝ) (hu : 0 ≤ u)
    (he : e ≤ 1) (ha : e + a ≤ 1) (hb : e + b ≤ 1) :
    HasDerivAt (flowPrimitive e a b z) (flowKernel e a b z u) u := by
  have cont (v : ℝ) (hv : 0 ≤ v) : ContinuousAt (flowKernel e a b z) v := by
    have h := mul_pos (mul_pos (pow_pos (den_pos hv he) 2) (den_pos hv ha)) (den_pos hv hb)
    unfold flowKernel
    exact ContinuousAt.div (by unfold flowDen; fun_prop) (by unfold flowDen; fun_prop) h.ne'
  have int : IntervalIntegrable (flowKernel e a b z) MeasureTheory.volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hu]
    intro x hx
    exact (cont x hx.1).continuousWithinAt
  have meas : Measurable (flowKernel e a b z) := by unfold flowKernel flowDen; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right int
    meas.stronglyMeasurable.stronglyMeasurableAtFilter (cont u hu)

private lemma kernel_factor (birth death e a b z t : ℝ) (hr : 0 ≤ birth) (ht : 0 ≤ t)
    (he : e ≤ 1) (ha : e + a ≤ 1) (hb : e + b ≤ 1) (hz : z ≤ 1) :
    flowJac birth death z t * (2 * a * b *
      (flowKernel e a b z (flowTime birth death t) * (birth * flowGrowth birth death t))) =
    2 * birth * flowSide birth death e a t * flowSide birth death e b t := by
  have h := den_pos (flow_time_nonneg birth death t hr ht) hz
  rw [flow_side_formula birth death e a t hr ht he ha,
    flow_side_formula birth death e b t hr ht he hb]
  unfold flowJac flowKernel
  have h₀ := den_pos (flow_time_nonneg birth death t hr ht) he
  have h₁ := den_pos (flow_time_nonneg birth death t hr ht) ha
  have h₂ := den_pos (flow_time_nonneg birth death t hr ht) hb
  field_simp

theorem mixed_flow_derivative (birth death e a b z m₀ t : ℝ) (I : ℝ → ℝ)
    (hr : 0 ≤ birth) (ht : 0 ≤ t) (he : e ≤ 1) (ha : e + a ≤ 1) (hb : e + b ≤ 1)
    (hz : z ≤ 1)
    (hI : HasDerivAt I (flowKernel e a b z (flowTime birth death t)) (flowTime birth death t)) :
    HasDerivAt (mixedFlow birth death a b z m₀ I)
      (2 * birth * flowSide birth death e a t * flowSide birth death e b t +
        (2 * birth * flowPGF birth death z t - birth - death) *
          mixedFlow birth death a b z m₀ I t) t := by
  have h := ((hI.comp t (flow_time_derivative birth death t)).const_mul (2 * a * b)).const_add m₀
  apply ((flow_jac_derivative birth death z t hr ht hz).fun_mul h).congr_deriv
  rw [kernel_factor birth death e a b z t hr ht he ha hb hz]
  simp only [Function.comp_apply, mixedFlow]
  ring

theorem mixed_integral_derivative (birth death e a b z m₀ t : ℝ)
    (hr : 0 ≤ birth) (ht : 0 ≤ t) (he : e ≤ 1) (ha : e + a ≤ 1) (hb : e + b ≤ 1)
    (hz : z ≤ 1) :
    HasDerivAt (mixedFlow birth death a b z m₀ (flowPrimitive e a b z))
      (2 * birth * flowSide birth death e a t * flowSide birth death e b t +
        (2 * birth * flowPGF birth death z t - birth - death) *
          mixedFlow birth death a b z m₀ (flowPrimitive e a b z) t) t := by
  exact mixed_flow_derivative birth death e a b z m₀ t (flowPrimitive e a b z) hr ht he ha hb hz
    (flow_primitive_derivative e a b z _ (flow_time_nonneg birth death t hr ht) he ha hb)

theorem flow_initial (birth death e a b z m₀ : ℝ) :
    flowTime birth death 0 = 0 ∧ flowPGF birth death e 0 = e ∧ flowJac birth death z 0 = 1 ∧
    flowSide birth death e a 0 = a ∧ flowSide birth death e b 0 = b ∧
    mixedFlow birth death a b z m₀ (flowPrimitive e a b z) 0 = m₀ := by
  simp [mixedFlow, flowJac, flowSide, flowPGF, flowTime, flowGrowth, flowDen, flowPrimitive]

end FastMulRFSCritical
