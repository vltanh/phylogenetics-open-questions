module

public import DLCoalPosterior.Posterior

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace DLCoalPosterior

variable {History : Type*} [MeasurableSpace History]

private theorem measurable_acceptance (weight : History → ℝ≥0∞) (hw : Measurable weight) :
    Measurable (fun z : History × History => acceptance weight z.1 z.2) := by
  unfold acceptance
  fun_prop

theorem measurable_step (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) :
    Measurable (step proposal weight) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hmeas (t : Set History) (ht : MeasurableSet t) :
      Measurable (fun x => (proposal.withDensity (acceptance weight x)) t) := by
    simp only [withDensity_apply _ ht]
    exact (measurable_acceptance weight hweight).lintegral_prod_right' (ν := proposal.restrict t)
  simp only [step, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  exact (hmeas s hs).add ((measurable_const.sub (hmeas univ MeasurableSet.univ)).mul
    (measurable_const.indicator hs))

private theorem moved_le_one (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (x : History) :
    (proposal.withDensity (acceptance weight x)) univ ≤ 1 := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact (lintegral_mono (fun y => min_le_left (1 : ℝ≥0∞) (weight y / weight x))).trans (by simp)

theorem step_is_probability (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (x : History) : IsProbabilityMeasure (step proposal weight x) := by
  constructor
  simp only [step, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, mul_one]
  exact add_tsub_cancel_of_le (moved_le_one proposal weight x)

omit [MeasurableSpace History] in
theorem accepted_flow (weight : History → ℝ≥0∞) (hbounded : ∀ x, weight x ≤ 1)
    (x y : History) : weight x * acceptance weight x y = weight y * acceptance weight y x := by
  have hmin (a b : History) : weight a * acceptance weight a b = min (weight a) (weight b) := by
    by_cases ha : weight a = 0
    · simp [ha]
    have hfin := ((hbounded a).trans_lt ENNReal.one_lt_top).ne
    rw [acceptance, mul_min, mul_one, div_eq_mul_inv, mul_left_comm,
      ENNReal.mul_inv_cancel ha hfin, mul_one]
  rw [hmin, hmin, min_comm]

theorem posterior_stationary (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight)
    (hbounded : ∀ h, weight h ≤ 1) : (posterior proposal weight).bind (step proposal weight) =
      posterior proposal weight := by
  have hstep := measurable_step proposal weight hweight
  have hflow := accepted_flow weight hbounded
  have hfinite (x : History) := ((hbounded x).trans_lt ENNReal.one_lt_top).ne
  let moved (x : History) : Measure History := proposal.withDensity (acceptance weight x)
  have hmove (t : Set History) (ht : MeasurableSet t) : Measurable fun x => moved x t := by
    simp only [moved, withDensity_apply _ ht]
    exact (measurable_acceptance weight hweight).lintegral_prod_right' (ν := proposal.restrict t)
  have hstationary : (proposal.withDensity weight).bind (step proposal weight) =
      proposal.withDensity weight := by
    ext s hs
    have hEval : Measurable (fun x => (step proposal weight x) s) :=
      (Measure.measurable_coe hs).comp hstep
    rw [Measure.bind_apply hs hstep.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul proposal hweight hEval,
      withDensity_apply _ hs]
    have hswap : (∫⁻ x, weight x * moved x s ∂proposal) =
        ∫⁻ x in s, weight x * moved x univ ∂proposal := by
      calc
        _ = ∫⁻ x, ∫⁻ y in s, weight x * acceptance weight x y ∂proposal ∂proposal := by
          simp only [moved, withDensity_apply _ hs]
          exact lintegral_congr (fun x => (lintegral_const_mul' _ _ (hfinite x)).symm)
        _ = ∫⁻ y in s, ∫⁻ x, weight x * acceptance weight x y ∂proposal ∂proposal :=
          lintegral_lintegral_swap ((hweight.comp measurable_fst).mul
            (measurable_acceptance weight hweight)).aemeasurable
        _ = ∫⁻ y in s, ∫⁻ x, weight y * acceptance weight y x ∂proposal ∂proposal := by
          exact lintegral_congr (fun y => lintegral_congr (fun x => hflow x y))
        _ = _ := by
          simp only [moved, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          exact lintegral_congr (fun y => lintegral_const_mul' _ _ (hfinite y))
    have hhold : (∫⁻ x, weight x * ((1 - moved x univ) * s.indicator 1 x) ∂proposal) =
        ∫⁻ x in s, weight x * (1 - moved x univ) ∂proposal := by
      rw [← lintegral_indicator hs]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ s <;> simp [indicator_of_mem, indicator_of_notMem, hx]
    change (∫⁻ x, weight x * (step proposal weight x) s ∂proposal) = _
    simp only [step, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
      mul_add]
    change (∫⁻ x, weight x * moved x s + weight x * ((1 - moved x univ) * s.indicator 1 x)
      ∂proposal) = _
    have hleft : Measurable (fun x => weight x * moved x s) := hweight.mul (hmove s hs)
    have hright : Measurable (fun x => weight x * moved x univ) :=
      hweight.mul (hmove univ MeasurableSet.univ)
    rw [lintegral_add_left hleft, hswap, hhold, ← lintegral_add_left hright]
    exact lintegral_congr (fun x => by
      rw [← mul_add, add_tsub_cancel_of_le (moved_le_one proposal weight x), mul_one])
  unfold posterior
  rw [Measure.bind_smul _ _ hstep.aemeasurable, hstationary]

end DLCoalPosterior
