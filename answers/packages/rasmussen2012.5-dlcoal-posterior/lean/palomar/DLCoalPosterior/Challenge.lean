module

public import DLCoalPosterior.Model

@[expose] public section

namespace DLCoalPosterior

open MeasureTheory Set Finset
open scoped BigOperators ENNReal

theorem bridge_order_statistic_density (times : List ℝ) (ending : ℝ)
    (hending : 0 < ending) (_hordered : times.Pairwise (· < ·))
    (_hinside : ∀ t ∈ times, 0 < t ∧ t < ending) :
    waitingDensity 1 0 times ending /
        (Real.exp (-ending) * (1 - Real.exp (-ending)) ^ times.length) =
      (times.length.factorial : ℝ) *
        (times.map (fun t => Real.exp t / (Real.exp ending - 1))).prod := by
  sorry

theorem branch_configuration_probability {n : ℕ}
    (parent : Fin n → Option (Fin n)) (counts : CountKernel) (a b : Config n)
    (hsize : b.card ≤ a.card) :
    configurationKernel parent counts a b =
      ∑ path : Fin (a.card - b.card) → Fin n × Fin n,
        if mergePath parent a (List.ofFn path) = some b then
          counts a.card b.card * pathPairWeight a.card (a.card - b.card)
        else 0 := by
  sorry

theorem independent_module_normalization {m : ℕ}
    (numerator completion : Fin m → ℝ)
    (_hnum : ∀ i, 0 ≤ numerator i ∧ numerator i ≤ completion i)
    (_hcomplete : ∀ i, 0 < completion i) :
    (∏ i, numerator i) / (∏ i, completion i) =
      ∏ i, numerator i / completion i := by
  sorry

theorem projected_traceback_law {Trace Mapping : Type*}
    [Fintype Trace] [DecidableEq Mapping] (traceWeight : Trace → ℝ)
    (project : Trace → Mapping) (output : Mapping)
    (_hnonneg : ∀ t, 0 ≤ traceWeight t)
    (_hpositive : 0 < ∑ t, traceWeight t) :
    (∑ t, if project t = output then traceWeight t / (∑ s, traceWeight s) else 0) =
      (∑ t, if project t = output then traceWeight t else 0) / (∑ s, traceWeight s) := by
  sorry

theorem rare_copy_pattern (birth duration population wait : ℝ)
    (hbirth : 0 < birth) (hduration : 0 < duration) (hpop : 0 < population)
    (hwait : 0 ≤ wait ∧ wait ≤ duration) :
    let u := Real.exp (-wait / (2 * population))
    let w := 1 - u + u / 3
    0 < Real.exp (-2 * birth * duration) * (1 - Real.exp (-birth * duration)) ∧
      w = 1 - 2 * u / 3 ∧ (1 : ℝ) / 3 ≤ w := by
  sorry

variable {History : Type*} [MeasurableSpace History]

theorem posterior_is_probability (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) : IsProbabilityMeasure (posterior proposal weight) := by
  sorry

theorem step_minorization (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) (current : History) :
    evidence proposal weight • posterior proposal weight ≤ step proposal weight current := by
  sorry

theorem rejection_waiting_time (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (_hweight : Measurable weight)
    (hbounded : ∀ h, weight h ≤ 1) (_hevidence : 0 < evidence proposal weight) :
    (∑' k : ℕ, (1 - evidence proposal weight) ^ k) =
      (evidence proposal weight)⁻¹ ∧
    ∀ event : Set History, MeasurableSet event →
      (proposal.withDensity weight) event / evidence proposal weight =
        posterior proposal weight event := by
  sorry

theorem traceback_posterior_law {Mapping : Type*} [MeasurableSpace Mapping]
    (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight)
    (_hbounded : ∀ h, weight h ≤ 1) (_hevidence : 0 < evidence proposal weight)
    (traceback : History → Measure Mapping)
    (_htraceback : ∀ h, IsProbabilityMeasure (traceback h))
    (hjoint : Measurable (fun h => Measure.map (Prod.mk h) (traceback h)))
    (event : Set (History × Mapping)) (hevent : MeasurableSet event) :
    ((posterior proposal weight).bind
        (fun h => Measure.map (Prod.mk h) (traceback h))) event =
      (∫⁻ h, weight h * (traceback h) ((Prod.mk h) ⁻¹' event) ∂proposal) /
        evidence proposal weight := by
  sorry

theorem posterior_stationary (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight)
    (hbounded : ∀ h, weight h ≤ 1) : (posterior proposal weight).bind (step proposal weight) =
      posterior proposal weight := by
  sorry

theorem independence_metropolis_tv (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight) (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) (initial : Measure History)
    [IsProbabilityMeasure initial] (k : ℕ) :
    tv (after proposal weight k initial) (posterior proposal weight) ≤
      ((1 - evidence proposal weight).toReal) ^ k := by
  sorry

end DLCoalPosterior
