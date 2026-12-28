module

public import StarStickiness.Exclusion

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem iid_incident (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (G : Fan E) (z : E → ℝ) :
    signCondition G law z ↔ ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ d ∈ tests G z,
      0 ≤ prefixScore (fun i => data i ω) m z d := by
  constructor
  · intro h
    exact ae_eventually_finite (Proofs.tests_finite G z) fun d hd =>
      (iid_score_sign μ law h2 data hm hind z d).mpr (h d hd)
  intro h d hd
  exact (iid_score_sign μ law h2 data hm hind z d).mp
    (h.mono fun _ hh => hh.mono fun _ hh' => hh' d hd)

theorem iid_sharp (μ : Measure Ω)
    (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {G : Fan E} {z : E → ℝ} (h : allSharp G law z) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ d ∈ tests G z, 0 < prefixScore (fun i => data i ω) m z d := by
  simp only [prefix_score]
  exact ae_eventually_finite (Proofs.tests_finite G z) fun d hd =>
    iid_positive μ law data hm hind _ (fan_score_measurable z d)
      (fan_score_integrable law h2 z d).1 (h d hd)

theorem iid_local_sign (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {G : Fan E} {z : E → ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalMean G (fun i => data i ω) m z) :
    signCondition G law z := by
  intro d hd
  obtain ⟨he,C,hC,ht⟩ := hd
  apply (iid_score_sign μ law h2 data hm hind z d).mp
  filter_upwards [h] with ω hω
  filter_upwards [hω] with m hm'
  exact along_necessary _ _ (fun v hv => hm' v ⟨C,hC,hv⟩) ht he.1

theorem iid_fan_necessity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {G : Fan E} {z : E → ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalMean G (fun i => data i ω) m z) :
    fanPersistent G law z := by
  intro u hu
  rcases (iid_delta_sign μ law h2 data hm hind z u).mp
      (h.mono fun _ hh => hh.mono fun _ he => he u hu) with hwin|ht
  · exact Or.inl hwin
  refine Or.inr ⟨ht,iid_local_sign μ law h2 data hm hind ?_⟩
  filter_upwards [h,iid_same μ law data hm ht] with ω hw he
  filter_upwards [hw] with m h' v hv
  exact (he m).trans_le (h' v hv)

theorem iid_cone_compare (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {G : Fan E} {z : E → ℝ} (h : fanPersistent G law z)
    (C : Finset (Facet E)) (hC : C ∈ G) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ v, fits C v →
      prefixLoss (fun i => data i ω) m z ≤ prefixLoss (fun i => data i ω) m v := by
  by_cases hlt : ∀ u, fits C u → PopulationLoss law z < PopulationLoss law u
  · exact (iid_exclusion μ law h2 data hm hind hlt).mono fun _ hh => hh.mono fun _ he v hv =>
      (he v hv).le
  push Not at hlt
  obtain ⟨u,hu,hle⟩ := hlt
  obtain ⟨ha,hsgn⟩ := (h u ⟨C,hC,hu⟩).resolve_left hle.not_gt
  have hs := (iid_incident μ law h2 data hm hind G u).mp hsgn
  filter_upwards [hs,iid_same μ law data hm ha] with ω hw he
  filter_upwards [hw] with m h' v hv
  rw [← he m]
  exact (Proofs.cone_criterion (fun _ : Fin m => 1) (fun i : Fin m => data i.val ω)
    (fun _ => zero_le_one) hu).mpr (fun d hd ht => h' d ⟨hd,C,hC,ht⟩) v hv

theorem Proofs.iid_fan_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (G : Fan E) (z : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalMean G (fun i => data i ω) m z) ↔
      fanPersistent G law z := by
  refine ⟨iid_fan_necessity μ law h2 data hm hind,fun h => ?_⟩
  have hh : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ C ∈ G, ∀ v, fits C v →
      prefixLoss (fun i => data i ω) m z ≤ prefixLoss (fun i => data i ω) m v :=
    ae_eventually_finite G.finite_toSet (iid_cone_compare μ law h2 data hm hind h)
  filter_upwards [hh] with ω hw
  filter_upwards [hw] with m he v hv
  obtain ⟨C,hC,hv⟩ := hv
  exact he C hC v hv

end StarStickinessDraft
