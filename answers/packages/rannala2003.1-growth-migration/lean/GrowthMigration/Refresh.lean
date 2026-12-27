module

public import GrowthMigration.Core

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthMigration

noncomputable section

universe uHistory

variable {History : Type uHistory} [MeasurableSpace History]

theorem evidence_le_one (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hbounded : ∀ h, weight h ≤ 1) :
    evidence proposal weight ≤ 1 := by
  calc
    evidence proposal weight ≤ ∫⁻ h, (1 : ℝ≥0∞) ∂proposal := lintegral_mono hbounded
    _ = 1 := by simp

theorem posterior_is_probability (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) : IsProbabilityMeasure (posterior proposal weight) := by
  have hfin := (evidence_le_one proposal weight hbounded).trans_lt ENNReal.one_lt_top
  constructor
  rw [posterior, smul_apply]
  change (evidence proposal weight)⁻¹ * (proposal.withDensity weight) univ = 1
  rw [withDensity_apply weight MeasurableSet.univ, setLIntegral_univ]
  exact ENNReal.inv_mul_cancel hevidence.ne' hfin.ne

omit [MeasurableSpace History] in
theorem acceptance_lower_bound (weight : History → ℝ≥0∞) (hbounded : ∀ h, weight h ≤ 1)
    (current candidate : History) :
    weight candidate ≤ acceptance weight current candidate := by
  refine le_min (hbounded _) ?_
  by_cases hc : weight candidate = 0
  · rw [hc]
    exact bot_le
  · rw [ENNReal.le_div_iff_mul_le (Or.inr hc)
        (Or.inl ((hbounded current).trans_lt ENNReal.one_lt_top).ne)]
    simpa [mul_comm] using mul_le_mul_left (hbounded current) (weight candidate)

theorem step_minorization (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) (current : History) :
    evidence proposal weight • posterior proposal weight ≤ step proposal weight current := by
  have hfin := (evidence_le_one proposal weight hbounded).trans_lt ENNReal.one_lt_top
  unfold step posterior
  rw [smul_smul, ENNReal.mul_inv_cancel hevidence.ne' hfin.ne, one_smul]
  exact Measure.le_add_right (withDensity_mono (Filter.Eventually.of_forall
    (acceptance_lower_bound weight hbounded current)))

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

private theorem after_is_probability (kernel : History → Measure History)
    (hstep : Measurable kernel) (hprob : ∀ x, IsProbabilityMeasure (kernel x))
    (initial : Measure History) [IsProbabilityMeasure initial] (k : ℕ) :
    IsProbabilityMeasure (after kernel k initial) := by
  induction k with
  | zero => exact inferInstanceAs (IsProbabilityMeasure initial)
  | succ k ih =>
    let := ih
    exact isProbabilityMeasure_bind hstep.aemeasurable (Filter.Eventually.of_forall hprob)

private theorem update_fraction (r z : ℝ≥0∞) (hr : r ≤ 1) (hz : z ≤ 1) :
    1 - r + r * z = 1 - r * (1 - z) := by
  have hrfin := (hr.trans_lt ENNReal.one_lt_top).ne
  have hzfin := (hz.trans_lt ENNReal.one_lt_top).ne
  have hleft : 1 - r + r * z ≠ ∞ := by finiteness
  have hright : 1 - r * (1 - z) ≠ ∞ := by finiteness
  have hmul : r * (1 - z) ≤ 1 := by
    simpa using mul_le_mul' hr (tsub_le_self : 1 - z ≤ 1)
  apply (ENNReal.toReal_eq_toReal_iff' hleft hright).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_sub_of_le hr (by simp),
    ENNReal.toReal_sub_of_le hmul (by simp), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hz (by simp)]
  simp only [ENNReal.toReal_one]
  ring

private theorem after_minorization (kernel : History → Measure History)
    (hstep : Measurable kernel) (hprob : ∀ x, IsProbabilityMeasure (kernel x))
    (target : Measure History) [IsProbabilityMeasure target] (Z : ℝ≥0∞) (hZ : Z ≤ 1)
    (hstat : target.bind kernel = target) (hminor : ∀ x, Z • target ≤ kernel x)
    (initial : Measure History) [IsProbabilityMeasure initial] (k : ℕ) :
    (1 - (1 - Z)^k) • target ≤ after kernel k initial := by
  induction k with
  | zero => simpa [after] using (Measure.zero_le initial)
  | succ k hk =>
    let current := after kernel k initial
    let r : ℝ≥0∞ := (1 - Z) ^ k
    let common := (1 - r) • target
    let rest := current - common
    let : IsProbabilityMeasure current := after_is_probability kernel hstep hprob initial k
    let : IsFiniteMeasure common :=
      target.smul_finite ((tsub_le_self : 1 - r ≤ 1).trans_lt ENNReal.one_lt_top).ne
    have hle : common ≤ current := hk
    have hrest : rest + common = current := Measure.sub_add_cancel_of_le hle
    have hr : r ≤ 1 := pow_le_one₀ zero_le tsub_le_self
    have hmass : rest univ = r := by
      rw [Measure.sub_apply MeasurableSet.univ hle]
      change current univ - ((1 - r) • target) univ = r
      simp [ENNReal.sub_sub_cancel ENNReal.one_ne_top hr]
    apply Measure.le_iff.2
    intro s hs
    have hfirst : (rest.bind kernel) s ≥ (r * Z) * target s := by
      rw [Measure.bind_apply hs hstep.aemeasurable]
      calc
        (r * Z) * target s = ∫⁻ _ : History, Z * target s ∂rest := by
          rw [lintegral_const, hmass]
          ac_rfl
        _ ≤ _ := lintegral_mono
          (fun x => hminor x s)
    have hsecond : (common.bind kernel) s = (1 - r) * target s := by
      rw [show common = (1 - r) • target from rfl, Measure.bind_smul _ _ hstep.aemeasurable, hstat]
      rfl
    have hcurrent : (current.bind kernel) s =
        (rest.bind kernel) s + (common.bind kernel) s := by
      rw [← hrest, Measure.bind_apply hs hstep.aemeasurable, lintegral_add_measure,
        Measure.bind_apply hs hstep.aemeasurable, Measure.bind_apply hs hstep.aemeasurable]
    change (1 - (1 - Z) ^ (k + 1)) * target s ≤ (current.bind kernel) s
    rw [pow_succ]
    change (1 - r * (1 - Z)) * target s ≤ _
    rw [← update_fraction r Z hr hZ, add_mul, hcurrent, hsecond,
      add_comm ((1 - r) * target s)]
    exact add_le_add_left hfirst _

private theorem kernel_total_variation (kernel : History → Measure History)
    (hstep : Measurable kernel) (hprob : ∀ x, IsProbabilityMeasure (kernel x))
    (target : Measure History) [IsProbabilityMeasure target] (Z : ℝ≥0∞) (hZ : Z ≤ 1)
    (hstat : target.bind kernel = target) (hminor : ∀ x, Z • target ≤ kernel x)
    (initial : Measure History) [IsProbabilityMeasure initial] (k : ℕ) :
    tv (after kernel k initial) target ≤ ((1 - Z).toReal)^k := by
  let left := after kernel k initial
  let r : ℝ≥0∞ := (1 - Z)^k
  let : IsProbabilityMeasure left := after_is_probability kernel hstep hprob initial k
  have hr : r ≤ 1 := pow_le_one₀ zero_le tsub_le_self
  have hminor : (1 - r) • target ≤ left :=
    after_minorization kernel hstep hprob target Z hZ hstat hminor initial k
  have hbound (s : Set History) : (target s).toReal - (left s).toReal ≤ r.toReal := by
    have hle := ENNReal.toReal_mono (measure_ne_top left s) (hminor s)
    change ((1 - r) * target s).toReal ≤ (left s).toReal at hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hr (by simp), ENNReal.toReal_one] at hle
    have hprob : (target s).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := target) (s := s))
    nlinarith [mul_le_mul_of_nonneg_left hprob (ENNReal.toReal_nonneg (a := r))]
  rw [← ENNReal.toReal_pow]
  apply csSup_le
  · exact ⟨0, ∅, MeasurableSet.empty, by simp⟩
  rintro _ ⟨s, hs, rfl⟩
  apply abs_le.mpr
  have hl := probReal_add_probReal_compl (μ := left) hs
  have ht := probReal_add_probReal_compl (μ := target) hs
  change (left s).toReal + (left sᶜ).toReal = 1 at hl
  change (target s).toReal + (target sᶜ).toReal = 1 at ht
  exact ⟨by linarith [hbound s], by linarith [hbound sᶜ]⟩

theorem independence_metropolis_tv (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) (initial : Measure History)
    [IsProbabilityMeasure initial] (k : ℕ) :
    tv (after (step proposal weight) k initial) (posterior proposal weight) ≤
      ((1 - evidence proposal weight).toReal)^k := by
  let : IsProbabilityMeasure (posterior proposal weight) :=
    posterior_is_probability proposal weight hbounded hevidence
  exact kernel_total_variation _ (measurable_step proposal weight hweight)
    (step_is_probability proposal weight) _ _ (evidence_le_one proposal weight hbounded)
    (posterior_stationary proposal weight hweight hbounded)
    (step_minorization proposal weight hbounded hevidence) initial k

theorem mixed_refresh_minorization (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hbounded : ∀ x, weight x ≤ 1)
    (hevidence : 0 < evidence proposal weight) (fraction : ℝ≥0∞)
    (localStep : History → Measure History) (x : History) :
    (fraction * evidence proposal weight) • posterior proposal weight ≤
      mixedRefresh proposal weight fraction localStep x := by
  rw [← smul_smul, mixedRefresh]
  exact le_trans
    (by
      apply Measure.le_iff.2
      intro s hs
      simp only [smul_apply, smul_eq_mul]
      have lb := step_minorization proposal weight hbounded hevidence x s
      simp only [smul_apply, smul_eq_mul] at lb
      simpa only [mul_comm fraction] using (mul_le_mul_left lb fraction))
    (Measure.le_add_left (le_refl _))

private theorem measurable_mixed_refresh (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) (fraction : ℝ≥0∞)
    (localStep : History → Measure History) (hlocal : Measurable localStep) :
    Measurable (mixedRefresh proposal weight fraction localStep) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [mixedRefresh, add_apply, smul_apply, smul_eq_mul]
  exact (measurable_const.mul ((Measure.measurable_coe hs).comp hlocal)).add
    (measurable_const.mul ((Measure.measurable_coe hs).comp (measurable_step proposal weight hweight)))

theorem mixed_refresh_stationary (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) (hbounded : ∀ x, weight x ≤ 1)
    (fraction : ℝ≥0∞) (hfraction : fraction ≤ 1)
    (localStep : History → Measure History) (hlocal : Measurable localStep)
    (hstationary : (posterior proposal weight).bind localStep = posterior proposal weight) :
    (posterior proposal weight).bind (mixedRefresh proposal weight fraction localStep) =
      posterior proposal weight := by
  let target := posterior proposal weight
  have hrefresh := measurable_step proposal weight hweight
  have hmix := measurable_mixed_refresh proposal weight hweight fraction localStep hlocal
  ext s hs
  have hLoc : Measurable (fun x => (1 - fraction) * (localStep x) s) :=
    measurable_const.mul ((Measure.measurable_coe hs).comp hlocal)
  change (target.bind (mixedRefresh proposal weight fraction localStep)) s = target s
  rw [Measure.bind_apply hs hmix.aemeasurable]
  simp only [mixedRefresh, add_apply, smul_apply, smul_eq_mul, target]
  rw [lintegral_add_left hLoc,
    lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
    lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top hfraction),
    ← Measure.bind_apply hs hlocal.aemeasurable, ← Measure.bind_apply hs hrefresh.aemeasurable,
    hstationary, posterior_stationary proposal weight hweight hbounded,
    ← add_mul, tsub_add_cancel_of_le hfraction, one_mul]


theorem mixed_refresh_tv (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) (hbounded : ∀ x, weight x ≤ 1)
    (hevidence : 0 < evidence proposal weight) (fraction : ℝ≥0∞) (hfraction : fraction ≤ 1)
    (localStep : History → Measure History) (hlocal : Measurable localStep)
    (hprob : ∀ x, IsProbabilityMeasure (localStep x))
    (hstationary : (posterior proposal weight).bind localStep = posterior proposal weight)
    (initial : Measure History) [IsProbabilityMeasure initial] (k : ℕ) :
    tv (after (mixedRefresh proposal weight fraction localStep) k initial)
      (posterior proposal weight) ≤ ((1 - fraction * evidence proposal weight).toReal)^k := by
  let : IsProbabilityMeasure (posterior proposal weight) :=
    posterior_is_probability proposal weight hbounded hevidence
  have mixedProb (x : History) : IsProbabilityMeasure (mixedRefresh proposal weight fraction localStep x) := by
    let : IsProbabilityMeasure (localStep x) := hprob x
    let : IsProbabilityMeasure (step proposal weight x) := step_is_probability proposal weight x
    constructor
    simp [mixedRefresh, add_apply, smul_apply, smul_eq_mul, tsub_add_cancel_of_le hfraction]
  have upper : fraction * evidence proposal weight ≤ 1 := by
    simpa using mul_le_mul' hfraction (evidence_le_one proposal weight hbounded)
  exact kernel_total_variation _
    (measurable_mixed_refresh proposal weight hweight fraction localStep hlocal)
    mixedProb _ _ upper
    (mixed_refresh_stationary proposal weight hweight hbounded fraction hfraction localStep hlocal hstationary)
    (mixed_refresh_minorization proposal weight hbounded hevidence fraction localStep) initial k

end

end GrowthMigration
