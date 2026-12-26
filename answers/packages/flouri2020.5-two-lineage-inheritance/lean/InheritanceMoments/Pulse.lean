import InheritanceMoments.Moments

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InheritanceMoments

open PulseHistory

theorem sum_history (f : PulseHistory → ℝ) :
    ∑ h, f h = f mergedLeft + f mergedRight + f leftLeft +
      f leftRight + f rightLeft + f rightRight := by
  have he : (Finset.univ : Finset PulseHistory) =
      {mergedLeft, mergedRight, leftLeft, leftRight, rightLeft, rightRight} := by decide
  rw [he]
  simp
  ring

theorem historyWeight_total (c p : ℝ) : ∑ h, historyWeight c p h = 1 := by
  rw [sum_history]
  simp only [historyWeight]
  ring

theorem historyWeight_nonneg {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : PulseHistory) : 0 ≤ historyWeight c p h := by
  have hc : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  cases h <;> unfold historyWeight <;> positivity

theorem pulseLikelihood_nonneg {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : PulseHistory → ℝ) (hK : ∀ h, 0 ≤ K h) :
    0 ≤ pulseLikelihood c K p := by
  apply Finset.sum_nonneg
  intro h hh
  exact mul_nonneg (historyWeight_nonneg hc0 hc1 hp0 hp1 h) (hK h)

/-- The six-history process followed by any stochastic observation channel is normalized. -/
theorem pulseLikelihood_total {O : Type*} [Fintype O] (c p : ℝ)
    (K : PulseHistory → O → ℝ) (hK : ∀ h, ∑ o, K h o = 1) :
    ∑ o, pulseLikelihood c (fun h => K h o) p = 1 := by
  unfold pulseLikelihood
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hK, mul_one]
  exact historyWeight_total c p

def historyCoefficients (c : ℝ) : PulseHistory → ℝ × ℝ × ℝ
  | .mergedLeft => (0, c, 0)
  | .mergedRight => (c, -c, 0)
  | .leftLeft => (0, 0, 1 - c)
  | .leftRight => (0, 1 - c, -(1 - c))
  | .rightLeft => (0, 1 - c, -(1 - c))
  | .rightRight => (1 - c, -2 * (1 - c), 1 - c)

theorem historyWeight_quadratic (c p : ℝ) (h : PulseHistory) :
    historyWeight c p h = (historyCoefficients c h).1 +
      (historyCoefficients c h).2.1 * p + (historyCoefficients c h).2.2 * p ^ 2 := by
  cases h <;> simp only [historyWeight, historyCoefficients] <;> ring

theorem continuous_historyWeight (c : ℝ) (h : PulseHistory) :
    Continuous (fun p : unitInterval => historyWeight c p h) := by
  cases h <;> unfold historyWeight <;> fun_prop

theorem historyAverage_eq (μ : Law) (c : ℝ) (h : PulseHistory) :
    (∫ p : unitInterval, historyWeight c p h ∂(μ : Measure unitInterval)) =
      (historyCoefficients c h).1 + (historyCoefficients c h).2.1 * moment μ 1 +
      (historyCoefficients c h).2.2 * moment μ 2 := by
  simp_rw [historyWeight_quadratic]
  exact integral_quadratic μ _ _ _

theorem pulseAverage_eq (μ : Law) (c : ℝ) (K : PulseHistory → ℝ) :
    pulseAverage μ c K = ∑ h,
      ((historyCoefficients c h).1 + (historyCoefficients c h).2.1 * moment μ 1 +
       (historyCoefficients c h).2.2 * moment μ 2) * K h := by
  unfold pulseAverage pulseLikelihood
  rw [integral_finsetSum _ (f := fun h (p : unitInterval) => historyWeight c p h * K h)
    (fun h hh => integrable_continuous μ
      (fun p => historyWeight c p h * K h)
      ((continuous_historyWeight c h).mul continuous_const))]
  simp_rw [integral_mul_const, historyAverage_eq]

theorem pulseAverage_eq_of_moments {μ ν : Law}
    (hm : moment μ 1 = moment ν 1) (hs : moment μ 2 = moment ν 2)
    (c : ℝ) (K : PulseHistory → ℝ) : pulseAverage μ c K = pulseAverage ν c K := by
  simp only [pulseAverage_eq, hm, hs]

theorem oneAverage_eq (μ : Law) (K : Bool → ℝ) :
    oneAverage μ K = oneLikelihood K (moment μ 1) := by
  have he : oneAverage μ K =
      ∫ p : unitInterval, K false + (K true - K false) * (p : ℝ) +
        0 * (p : ℝ) ^ 2 ∂(μ : Measure unitInterval) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by unfold oneLikelihood; ring
  rw [he, integral_quadratic]
  unfold oneLikelihood
  ring

/-- This derives the within-hybrid observation from the actual latent routes. -/
theorem withinProbability_from_history (c a b p : ℝ) :
    pulseLikelihood c (withinEmission a b) p = withinProbability c a b p := by
  unfold pulseLikelihood
  rw [sum_history]
  simp only [historyWeight, withinEmission, withinProbability]
  ring

theorem crossProbability_from_route (a p : ℝ) :
    oneLikelihood (fun h => if h then a else 0) p = crossProbability a p := by
  simp [oneLikelihood, crossProbability, mul_comm]

theorem crossAverage_eq (μ : Law) (a : ℝ) : crossAverage μ a = a * moment μ 1 := by
  simp [crossAverage, crossProbability, moment, integral_const_mul]

theorem withinAverage_eq (μ : Law) (c a b : ℝ) :
    withinAverage μ c a b =
      c + (1 - c) * (a * moment μ 2 + b * (1 - 2 * moment μ 1 + moment μ 2)) := by
  have he : withinAverage μ c a b =
      ∫ p : unitInterval, (c + (1 - c) * b) + (-2 * (1 - c) * b) * (p : ℝ) +
        ((1 - c) * (a + b)) * (p : ℝ) ^ 2 ∂(μ : Measure unitInterval) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by unfold withinProbability; ring
  rw [he, integral_quadratic]
  ring

/-- Heterogeneity has an observable effect even when the mean is held fixed. -/
theorem variance_effect (μ : Law) (c a b : ℝ) :
    withinAverage μ c a b - withinProbability c a b (moment μ 1) =
      (1 - c) * (a + b) * variance μ := by
  rw [withinAverage_eq]
  unfold withinProbability variance
  ring

theorem variance_detectable (μ : Law) {c a b : ℝ} (hc : c < 1) (hab : 0 < a + b) :
    withinAverage μ c a b = withinProbability c a b (moment μ 1) ↔ variance μ = 0 := by
  have hp : (1 - c) * (a + b) ≠ 0 := (mul_pos (sub_pos.mpr hc) hab).ne'
  rw [← sub_eq_zero, variance_effect, mul_eq_zero]
  simp [hp]

theorem zero_variance_single_call (μ : Law) (hv : variance μ = 0)
    (c : ℝ) (K : PulseHistory → ℝ) :
    pulseAverage μ c K = pulseLikelihood c K (moment μ 1) := by
  have hs : moment μ 2 = moment μ 1 ^ 2 := sub_eq_zero.mp hv
  rw [pulseAverage_eq]
  unfold pulseLikelihood
  apply Finset.sum_congr rfl
  intro h hh
  rw [historyWeight_quadratic, hs]

/-- Explicit recovery from the two coalescence-event probabilities. -/
theorem recover_moments (μ : Law) {c a b : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 1) (hab : a + b ≠ 0) :
    moment μ 1 = crossAverage μ a / a ∧
    moment μ 2 = ((withinAverage μ c a b - c) / (1 - c) - b +
      2 * b * (crossAverage μ a / a)) / (a + b) := by
  have hc' : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  rw [crossAverage_eq, withinAverage_eq]
  constructor
  · field_simp
  · field_simp
    <;> ring

/-- The two observable coalescence-event probabilities identify exactly mean and
second moment, when the demographic probabilities are known and informative. -/
theorem observables_iff_moments (μ ν : Law) {c a b : ℝ}
    (hc : c < 1) (ha : 0 < a) (hb : 0 ≤ b) :
    (crossAverage μ a = crossAverage ν a ∧ withinAverage μ c a b = withinAverage ν c a b) ↔
      (moment μ 1 = moment ν 1 ∧ moment μ 2 = moment ν 2) := by
  constructor
  · rintro ⟨hcross, hwithin⟩
    rw [crossAverage_eq, crossAverage_eq] at hcross
    have hm := mul_left_cancel₀ ha.ne' hcross
    refine ⟨hm, ?_⟩
    rw [withinAverage_eq, withinAverage_eq, hm] at hwithin
    have hz : ((1 - c) * (a + b)) * (moment μ 2 - moment ν 2) = 0 := by
      nlinarith [hwithin]
    have hp : (1 - c) * (a + b) ≠ 0 :=
      (mul_pos (sub_pos.mpr hc) (lt_of_lt_of_le ha (le_add_of_nonneg_right hb))).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp)
  · rintro ⟨hm, hs⟩
    simp only [crossAverage_eq, withinAverage_eq, hm, hs, and_self]

/-- Moment equivalence remains exact for any number of independent loci. -/
theorem multilocus_equivalence {L : Type*} [Fintype L] {μ ν : Law}
    (hm : moment μ 1 = moment ν 1) (hs : moment μ 2 = moment ν 2)
    (c : L → ℝ) (K : L → PulseHistory → ℝ) :
    ∏ l, pulseAverage μ (c l) (K l) = ∏ l, pulseAverage ν (c l) (K l) := by
  apply Finset.prod_congr rfl
  intro l hl
  exact pulseAverage_eq_of_moments hm hs _ _

end InheritanceMoments
