module

public import InheritanceMoments.Defs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InheritanceMoments

theorem integrable_continuous (μ : Law) (f : unitInterval → ℝ) (hf : Continuous f) :
    Integrable f (μ : Measure unitInterval) := by
  simpa only [integrableOn_univ] using
    (ContinuousOn.integrableOn_compact (μ := (μ : Measure unitInterval))
      isCompact_univ hf.continuousOn)

@[simp] theorem moment_zero (μ : Law) : moment μ 0 = 1 := by simp [moment]

@[simp] theorem mixedMoment_zero_right (μ : Law) (a : ℕ) :
    mixedMoment μ a 0 = moment μ a := by simp [mixedMoment, moment]

theorem mixedMoment_step (μ : Law) (a b : ℕ) :
    mixedMoment μ a b = mixedMoment μ (a + 1) b + mixedMoment μ a (b + 1) := by
  unfold mixedMoment
  rw [← integral_add (integrable_continuous μ _ (by fun_prop))
    (integrable_continuous μ _ (by fun_prop))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by simp only [pow_succ]; ring

theorem mixedMoment_eq_of_sameMoments {μ ν : Law} {n : ℕ} (h : SameMoments μ ν n)
    (a b : ℕ) (hab : a + b ≤ n) : mixedMoment μ a b = mixedMoment ν a b := by
  induction b generalizing a with
  | zero => simpa using h a (by omega)
  | succ b ih =>
    have h0 := ih a (by omega)
    have h1 := ih (a + 1) (by omega)
    have rμ := mixedMoment_step μ a b
    have rν := mixedMoment_step ν a b
    linarith

theorem sameMoments_of_exact_mixed {μ ν : Law} (n : ℕ)
    (h : ∀ a b, a + b = n → mixedMoment μ a b = mixedMoment ν a b) :
    SameMoments μ ν n := by
  revert h
  induction n with
  | zero =>
    intro h k hk
    have hk0 : k = 0 := by omega
    subst k
    simp
  | succ n ih =>
    intro h
    have hlow : ∀ a b, a + b = n → mixedMoment μ a b = mixedMoment ν a b := by
      intro a b hab
      have h0 := h (a + 1) b (by omega)
      have h1 := h a (b + 1) (by omega)
      have rμ := mixedMoment_step μ a b
      have rν := mixedMoment_step ν a b
      linarith
    intro k hk
    by_cases hkn : k ≤ n
    · exact ih hlow k hkn
    · have he : k = n + 1 := by omega
      subst k
      simpa using h (n + 1) 0 (by omega)

theorem countMass_eq (μ : Law) (n k : ℕ) :
    countMass μ n k = (n.choose k : ℝ) * mixedMoment μ k (n - k) := by
  simp only [countMass, countProbability, mixedMoment, mul_assoc, integral_const_mul]

/-- Complete routing counts have precisely the first n power moments as information. -/
theorem counts_iff_moments (μ ν : Law) (n : ℕ) :
    SameCounts μ ν n ↔ SameMoments μ ν n := by
  constructor
  · intro h
    apply sameMoments_of_exact_mixed n
    intro a b hab
    have ha : a ≤ n := by omega
    have hb : n - a = b := by omega
    have hc := h a ha
    rw [countMass_eq, countMass_eq, hb] at hc
    have hp : (n.choose a : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos ha).ne'
    exact mul_left_cancel₀ hp hc
  · intro h k hk
    rw [countMass_eq, countMass_eq]
    congr 1
    exact mixedMoment_eq_of_sameMoments h k (n - k) (by omega)

theorem countProbability_nonneg (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ countProbability n k p := by
  unfold countProbability
  positivity

theorem countProbability_total (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), countProbability n k p = 1 := by
  have h := (add_pow p (1 - p) n).symm
  have he : p + (1 - p) = 1 := by ring
  rw [he, one_pow] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro k hk
  unfold countProbability
  ring

theorem countMass_nonneg (μ : Law) (n k : ℕ) : 0 ≤ countMass μ n k := by
  apply integral_nonneg
  intro p
  exact countProbability_nonneg n k p.property.1 p.property.2

theorem countMass_total (μ : Law) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), countMass μ n k = 1 := by
  unfold countMass
  rw [← integral_finsetSum _ (fun k hk => integrable_continuous μ _ (by
    unfold countProbability
    fun_prop))]
  simp [countProbability_total]

/-- Integrating the complete-history likelihood gives a finite linear combination
of routing moments with continuous-time and observation factors in the coefficients. -/
theorem routingAverage_eq {S : Type*} [Fintype S] (μ : Law)
    (left right : S → ℕ) (coefficient : S → ℝ) :
    routingAverage μ left right coefficient =
      ∑ s, coefficient s * mixedMoment μ (left s) (right s) := by
  unfold routingAverage routingLikelihood
  rw [integral_finsetSum _ (fun s hs => integrable_continuous μ _ (by fun_prop))]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [mixedMoment, mul_assoc, integral_const_mul]

theorem routingAverage_eq_of_sameMoments {S : Type*} [Fintype S] {μ ν : Law} {n : ℕ}
    (h : SameMoments μ ν n) (left right : S → ℕ) (coefficient : S → ℝ)
    (hcap : ∀ s, left s + right s ≤ n) :
    routingAverage μ left right coefficient = routingAverage ν left right coefficient := by
  rw [routingAverage_eq, routingAverage_eq]
  apply Finset.sum_congr rfl
  intro s hs
  rw [mixedMoment_eq_of_sameMoments h _ _ (hcap s)]

theorem integral_quadratic (μ : Law) (a b d : ℝ) :
    (∫ p : unitInterval, a + b * (p : ℝ) + d * (p : ℝ) ^ 2
      ∂(μ : Measure unitInterval)) = a + b * moment μ 1 + d * moment μ 2 := by
  rw [integral_add (integrable_continuous μ _ (by fun_prop))
    (integrable_continuous μ _ (by fun_prop))]
  rw [integral_add (integrable_continuous μ _ (by fun_prop))
    (integrable_continuous μ _ (by fun_prop))]
  simp [moment, integral_const_mul]

theorem moment_nonneg (μ : Law) (k : ℕ) : 0 ≤ moment μ k :=
  integral_nonneg fun p => pow_nonneg p.property.1 k

theorem mean_le_one (μ : Law) : moment μ 1 ≤ 1 := by
  have h := integral_mono (integrable_continuous μ (fun p => (p : ℝ)) (by fun_prop))
    (integrable_continuous μ (fun _ => (1 : ℝ)) (by fun_prop))
    (fun p => p.property.2)
  simpa [moment] using h

theorem second_le_mean (μ : Law) : moment μ 2 ≤ moment μ 1 := by
  apply integral_mono (integrable_continuous μ _ (by fun_prop))
    (integrable_continuous μ _ (by fun_prop))
  intro p
  have h0 := p.property.1
  have h1 := p.property.2
  simp only [pow_one]
  nlinarith

theorem variance_eq_integral (μ : Law) :
    variance μ = ∫ p : unitInterval, ((p : ℝ) - moment μ 1) ^ 2
      ∂(μ : Measure unitInterval) := by
  have h := integral_quadratic μ (moment μ 1 ^ 2) (-2 * moment μ 1) 1
  have he : (∫ p : unitInterval, ((p : ℝ) - moment μ 1) ^ 2
      ∂(μ : Measure unitInterval)) =
      ∫ p : unitInterval, moment μ 1 ^ 2 + (-2 * moment μ 1) * (p : ℝ) +
        1 * (p : ℝ) ^ 2 ∂(μ : Measure unitInterval) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by ring
  rw [he, h]
  unfold variance
  ring

theorem variance_nonneg (μ : Law) : 0 ≤ variance μ := by
  rw [variance_eq_integral]
  exact integral_nonneg fun p => sq_nonneg _

theorem mean_sq_le_second (μ : Law) : moment μ 1 ^ 2 ≤ moment μ 2 := by
  have h := variance_nonneg μ
  unfold variance at h
  linarith

end InheritanceMoments
