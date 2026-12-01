import Steppingstone.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Lattice

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace Steppingstone

lemma sampleMinimum_nonneg {m : ℕ} (y : Samples m) : 0 ≤ sampleMinimum y := by
  exact Finset.le_inf' _ _ (fun i _ => (y i).coe_nonneg)

lemma sampleMinimum_le {m : ℕ} (y : Samples m) (i : Fin (m + 1)) :
    sampleMinimum y ≤ (y i : ℝ) :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma sampleMinimum_attained {m : ℕ} (y : Samples m) :
    ∃ i : Fin (m + 1), sampleMinimum y = (y i : ℝ) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (m + 1) => (y i : ℝ))
  exact ⟨i, hi⟩

@[fun_prop] lemma continuous_sampleMinimum (m : ℕ) :
    Continuous (sampleMinimum : Samples m → ℝ) := by
  exact Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _ => by fun_prop)

lemma sampleWeight_pos {m : ℕ} (δ : ℝ) (y : Samples m) : 0 < sampleWeight δ y := by
  unfold sampleWeight
  apply div_pos
  · exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  · positivity

@[fun_prop] lemma continuous_logCost (m : ℕ) (δ : ℝ) :
    Continuous (logCost δ : Samples m → ℝ) := by
  have h : Continuous (sampleWeight δ : Samples m → ℝ) := by
    unfold sampleWeight
    fun_prop
  exact (h.log (fun y => (sampleWeight_pos δ y).ne')).neg

/-- The logarithm of a sample mean is within `log m` of the largest log weight. -/
theorem logCost_bounds {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (y : Samples m) :
    δ * sampleMinimum y ≤ logCost δ y ∧
      logCost δ y ≤ δ * sampleMinimum y + Real.log (m + 1) := by
  have hn : (0 : ℝ) < m + 1 := by positivity
  have hw := sampleWeight_pos δ y
  have hupper : sampleWeight δ y ≤ Real.exp (-δ * sampleMinimum y) := by
    rw [sampleWeight, div_le_iff₀ hn]
    calc
      (∑ i : Fin (m + 1), Real.exp (-δ * (y i : ℝ)))
          ≤ ∑ _i : Fin (m + 1), Real.exp (-δ * sampleMinimum y) := by
            apply Finset.sum_le_sum
            intro i _
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonpos_left (sampleMinimum_le y i) (by linarith)
      _ = Real.exp (-δ * sampleMinimum y) * (m + 1) := by simp; ring
  have hlower : Real.exp (-δ * sampleMinimum y) / (m + 1) ≤ sampleWeight δ y := by
    obtain ⟨i, hi⟩ := sampleMinimum_attained y
    apply div_le_div_of_nonneg_right _ hn.le
    rw [hi]
    exact Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hu := Real.log_le_log hw hupper
  have hl := Real.log_le_log (div_pos (Real.exp_pos _) hn) hlower
  rw [Real.log_exp] at hu
  rw [Real.log_div (Real.exp_pos _).ne' hn.ne', Real.log_exp] at hl
  unfold logCost
  constructor <;> linarith

lemma logCost_nonneg {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (y : Samples m) :
    0 ≤ logCost δ y :=
  (mul_nonneg hδ (sampleMinimum_nonneg y)).trans (logCost_bounds hδ y).1

theorem integrable_logCost_iff_minimum {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (μ : Measure (Samples m)) [IsFiniteMeasure μ] :
    Integrable (logCost δ) μ ↔ Integrable sampleMinimum μ := by
  constructor
  · intro h
    have hd : Integrable (fun y : Samples m => δ * sampleMinimum y) μ := by
      apply h.mono' (by fun_prop)
      exact ae_of_all _ (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hδ.le (sampleMinimum_nonneg y))]
        exact (logCost_bounds hδ.le y).1)
    have := hd.const_mul δ⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] using this
  · intro h
    have hd := (h.const_mul δ).add (integrable_const (Real.log (m + 1)))
    apply hd.mono' (continuous_logCost m δ).measurable.aestronglyMeasurable
    exact ae_of_all _ (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (logCost_nonneg hδ.le y)]
      exact (logCost_bounds hδ.le y).2)

theorem minimum_tail_identity (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (m : ℕ) :
    (∫⁻ y : Samples m, ENNReal.ofReal (sampleMinimum y)
      ∂Measure.pi (fun _ : Fin (m + 1) => ν)) = tailIntegral ν m := by
  rw [MeasureTheory.lintegral_eq_lintegral_meas_lt _
    (ae_of_all _ sampleMinimum_nonneg)
    (continuous_sampleMinimum m).measurable.aemeasurable]
  unfold tailIntegral
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t _
  change (Measure.pi (fun _ : Fin (m + 1) => ν)) {y | t < sampleMinimum y} =
    survival ν t ^ (m + 1)
  have hs : {y : Samples m | t < sampleMinimum y} =
      Set.pi Set.univ (fun _ : Fin (m + 1) => {z : ℝ≥0 | t < (z : ℝ)}) := by
    ext y
    simp [sampleMinimum, Finset.lt_inf'_iff, Set.mem_pi]
  rw [hs, Measure.pi_pi]
  simp [survival]

/-- Exact criterion; the tail integral is an extended nonnegative integral. -/
theorem finite_log_bias_iff_tail (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (logCost δ) (Measure.pi (fun _ : Fin (m + 1) => ν)) ↔
      tailIntegral ν m ≠ ∞ := by
  rw [integrable_logCost_iff_minimum hδ]
  rw [← lintegral_ofReal_ne_top_iff_integrable
    (continuous_sampleMinimum m).measurable.aestronglyMeasurable
    (ae_of_all _ sampleMinimum_nonneg)]
  rw [minimum_tail_identity]

lemma integrable_power_weight (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun y : ℝ≥0 => Real.exp (-β * (y : ℝ))) ν := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  exact ae_of_all _ (fun y => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) y.coe_nonneg))

lemma exponentially_weighted_loss_bound {β : ℝ} (hβ : 0 < β) (y : ℝ≥0) :
    Real.exp (-β * (y : ℝ)) * (y : ℝ) ≤ 1 / β := by
  have he : β * (y : ℝ) ≤ Real.exp (β * (y : ℝ)) := by
    linarith [Real.add_one_le_exp (β * (y : ℝ))]
  have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos (-β * (y : ℝ))).le
  have hid : Real.exp (β * (y : ℝ)) * Real.exp (-β * (y : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hid] at hm
  apply (le_div_iff₀ hβ).mpr
  nlinarith

theorem integrable_loss_at_positive_temperature (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    Integrable (fun y : ℝ≥0 => (y : ℝ)) (powerLaw ν β) := by
  have he := integrable_power_weight ν hβ.le
  change Integrable _ (ν.tilted (fun y : ℝ≥0 => -β * (y : ℝ)))
  apply (integrable_tilted_iff he _).mpr
  apply (integrable_const (1 / β)).mono' (by fun_prop)
  exact ae_of_all _ (fun y => by
    simp only [smul_eq_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le y.coe_nonneg)]
    exact exponentially_weighted_loss_bound hβ y)

/-- Every genuinely positive-temperature stage has finite logarithmic error,
even when the prior stage does not. -/
theorem positive_temperature_finite (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    Integrable (logCost δ)
      (Measure.pi (fun _ : Fin (m + 1) => powerLaw ν β)) := by
  have hprob : IsProbabilityMeasure (powerLaw ν β) :=
    isProbabilityMeasure_tilted (integrable_power_weight ν hβ.le)
  letI := hprob
  apply (integrable_logCost_iff_minimum hδ _).mpr
  have hc : Integrable (fun y : Samples m => (y 0 : ℝ))
      (Measure.pi (fun _ : Fin (m + 1) => powerLaw ν β)) :=
    integrable_comp_eval (integrable_loss_at_positive_temperature ν hβ)
  apply hc.mono' (continuous_sampleMinimum m).measurable.aestronglyMeasurable
  exact ae_of_all _ (fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sampleMinimum_nonneg y)]
    exact sampleMinimum_le y 0)

lemma stageCost_positive_finite (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    stageCost ν β δ m ≠ ∞ := by
  exact (positive_temperature_finite ν m hβ hδ).lintegral_lt_top.ne

lemma first_stage_finite_iff (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    stageCost ν 0 δ m ≠ ∞ ↔ tailIntegral ν m ≠ ∞ := by
  have h0 : powerLaw ν 0 = ν := by simp [powerLaw]
  unfold stageCost
  rw [h0, lintegral_ofReal_ne_top_iff_integrable
    (continuous_logCost m δ).measurable.aestronglyMeasurable
    (ae_of_all _ (logCost_nonneg hδ.le)), finite_log_bias_iff_tail ν m hδ]

/-- Finiteness of the whole log estimator depends only on the prior-stage
sample budget; adding any finite set of positive-temperature stages cannot
repair an infinite expectation at the prior. -/
theorem whole_ladder_finite_iff {ι : Type*} [Fintype ι]
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (m : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (β δ : ι → ℝ) (samples : ι → ℕ)
    (hβ : ∀ i, 0 < β i) (hδ : ∀ i, 0 < δ i) :
    stageCost ν 0 δ₀ m + ∑ i, stageCost ν (β i) (δ i) (samples i) ≠ ∞ ↔
      tailIntegral ν m ≠ ∞ := by
  have hrest : (∑ i, stageCost ν (β i) (δ i) (samples i)) ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro i _
    exact stageCost_positive_finite ν (samples i) (hβ i) (hδ i)
  rw [ENNReal.add_ne_top, and_iff_left hrest]
  exact first_stage_finite_iff ν m hδ₀

end Steppingstone
