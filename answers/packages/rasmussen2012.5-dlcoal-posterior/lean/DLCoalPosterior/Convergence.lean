module

public import DLCoalPosterior.Stationary

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace DLCoalPosterior

variable {History : Type*} [MeasurableSpace History]

private theorem after_is_probability (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight)
    (initial : Measure History) [IsProbabilityMeasure initial] (k : ℕ) :
    IsProbabilityMeasure (after proposal weight k initial) := by
  induction k with
  | zero => exact inferInstanceAs (IsProbabilityMeasure initial)
  | succ k ih =>
    let := ih
    exact isProbabilityMeasure_bind (measurable_step proposal weight hweight).aemeasurable
      (Filter.Eventually.of_forall (step_is_probability proposal weight))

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

private theorem after_minorization (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) (initial : Measure History)
    [IsProbabilityMeasure initial] (k : ℕ) :
    (1 - (1 - evidence proposal weight) ^ k) • posterior proposal weight ≤
      after proposal weight k initial := by
  let target := posterior proposal weight
  let Z := evidence proposal weight
  let : IsProbabilityMeasure target := posterior_is_probability proposal weight hbounded hevidence
  have hZ : Z ≤ 1 := evidence_le_one proposal weight hbounded
  have hstep := measurable_step proposal weight hweight
  have hstat : target.bind (step proposal weight) = target :=
    posterior_stationary proposal weight hweight hbounded
  induction k with
  | zero => simpa [after] using (Measure.zero_le initial)
  | succ k hk =>
    let current := after proposal weight k initial
    let r : ℝ≥0∞ := (1 - Z) ^ k
    let common := (1 - r) • target
    let rest := current - common
    let : IsProbabilityMeasure current := after_is_probability proposal weight hweight initial k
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
    have hfirst : (rest.bind (step proposal weight)) s ≥ (r * Z) * target s := by
      rw [Measure.bind_apply hs hstep.aemeasurable]
      calc
        (r * Z) * target s = ∫⁻ _ : History, Z * target s ∂rest := by
          rw [lintegral_const, hmass]
          ac_rfl
        _ ≤ _ := lintegral_mono
          (fun x => step_minorization proposal weight hbounded hevidence x s)
    have hsecond : (common.bind (step proposal weight)) s = (1 - r) * target s := by
      rw [show common = (1 - r) • target from rfl, Measure.bind_smul _ _ hstep.aemeasurable, hstat]
      rfl
    have hcurrent : (current.bind (step proposal weight)) s =
        (rest.bind (step proposal weight)) s + (common.bind (step proposal weight)) s := by
      rw [← hrest, Measure.bind_apply hs hstep.aemeasurable, lintegral_add_measure,
        Measure.bind_apply hs hstep.aemeasurable, Measure.bind_apply hs hstep.aemeasurable]
    change (1 - (1 - Z) ^ (k + 1)) * target s ≤ (current.bind (step proposal weight)) s
    rw [pow_succ]
    change (1 - r * (1 - Z)) * target s ≤ _
    rw [← update_fraction r Z hr hZ, add_mul, hcurrent, hsecond,
      add_comm ((1 - r) * target s)]
    exact add_le_add_left hfirst _

theorem independence_metropolis_tv (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) (initial : Measure History)
    [IsProbabilityMeasure initial] (k : ℕ) :
    tv (after proposal weight k initial) (posterior proposal weight) ≤
      ((1 - evidence proposal weight).toReal) ^ k := by
  let left := after proposal weight k initial
  let target := posterior proposal weight
  let r : ℝ≥0∞ := (1 - evidence proposal weight) ^ k
  let : IsProbabilityMeasure left := after_is_probability proposal weight hweight initial k
  let : IsProbabilityMeasure target := posterior_is_probability proposal weight hbounded hevidence
  have hr : r ≤ 1 := pow_le_one₀ zero_le tsub_le_self
  have hminor : (1 - r) • target ≤ left :=
    after_minorization proposal weight hweight hbounded hevidence initial k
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

end DLCoalPosterior
