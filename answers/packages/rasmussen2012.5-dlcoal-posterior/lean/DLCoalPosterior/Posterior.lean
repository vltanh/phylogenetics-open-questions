module

public import DLCoalPosterior.Model

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace DLCoalPosterior

variable {History : Type*} [MeasurableSpace History]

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

theorem rejection_waiting_time (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (_hweight : Measurable weight)
    (hbounded : ∀ h, weight h ≤ 1) (_hevidence : 0 < evidence proposal weight) :
    (∑' k : ℕ, (1 - evidence proposal weight) ^ k) =
      (evidence proposal weight)⁻¹ ∧
    ∀ event : Set History, MeasurableSet event →
      (proposal.withDensity weight) event / evidence proposal weight =
        posterior proposal weight event := by
  constructor
  · rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top (evidence_le_one proposal weight hbounded)]
  · intro event _
    simp [posterior, div_eq_mul_inv, mul_comm]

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
  rw [Measure.bind_apply hevent hjoint.aemeasurable, posterior, lintegral_smul_measure]
  have hEval : Measurable (fun h => (Measure.map (Prod.mk h) (traceback h)) event) :=
    (Measure.measurable_coe hevent).comp hjoint
  rw [lintegral_withDensity_eq_lintegral_mul proposal hweight hEval]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
  congr 2
  ext h
  change weight h * ((traceback h).map (Prod.mk h)) event = _
  have hmk : Measurable (Prod.mk h : Mapping → History × Mapping) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_apply hmk hevent]

end DLCoalPosterior
