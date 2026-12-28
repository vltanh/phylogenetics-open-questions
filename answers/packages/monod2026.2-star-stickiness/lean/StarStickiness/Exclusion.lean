module

public import StarStickiness.ExclusionTests

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem iid_exclusion (μ : Measure Ω)
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {C : Finset (Facet E)} {z : E → ℝ}
    (h : ∀ u, fits C u → PopulationLoss law z < PopulationLoss law u) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ v, fits C v →
      prefixLoss (fun i => data i ω) m z < prefixLoss (fun i => data i ω) m v := by
  obtain ⟨H,ht,hs⟩ := Proofs.exclusion_tests law h2 h
  have hh : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ f ∈ H, 0 < ∑ i ∈ range m, f (data i ω) := by
    refine ae_eventually_finite H.finite_toSet fun f hf =>
      iid_positive μ law data hm hind f (ht _ hf).1
        ((ht _ hf).2.1.integrable (by norm_num)) (ht _ hf).2.2
  filter_upwards [hh] with ω hω
  filter_upwards [hω] with m he v hv
  have hr : 0 < Radius (v-z) := lt_of_le_of_ne (radius_nn _) fun hz =>
    (h v hv).ne (population_agree law hz.symm).symm
  exact hs (fun i => data i ω) m he v ⟨C,mem_singleton_self C,hv⟩ hr hr.le

theorem iid_score_sign (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (z d : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, 0 ≤ prefixScore (fun i => data i ω) m z d) ↔
      0 < (∫ y, score z d y ∂law) ∨ ∀ᵐ y ∂law, score z d y = 0 := by
  simp only [prefix_score]
  exact iid_sign μ law data hm hind _ (fan_score_measurable z d)
    (fan_score_integrable law h2 z d).1 (fan_score_integrable law h2 z d).2

theorem iid_delta_sign (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (z u : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      prefixLoss (fun i => data i ω) m z ≤ prefixLoss (fun i => data i ω) m u) ↔
      PopulationLoss law z < PopulationLoss law u ∨ ∀ᵐ y ∂law, lossDelta z u y = 0 := by
  have h := iid_sign μ law data hm hind _ (delta_measurable z u)
    (delta_integrable law h2 z u).1 (delta_integrable law h2 z u).2
  rw [delta_mean law h2,sub_pos] at h
  rw [← h]
  apply Filter.eventually_congr
  filter_upwards with ω
  apply Filter.eventually_congr
  filter_upwards with m
  exact sub_nonneg.symm.trans (by rw [prefix_diff])

omit [Fintype E] [Nonempty E] in
theorem iid_same (μ : Measure Ω) (law : Measure (E → ℝ))
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    {z u : E → ℝ} (h : ∀ᵐ y ∂law, lossDelta z u y = 0) :
    ∀ᵐ ω ∂μ, ∀ m, prefixLoss (fun i => data i ω) m u = prefixLoss (fun i => data i ω) m z := by
  have hh : ∀ᵐ ω ∂μ, ∀ i, lossDelta z u (data i ω) = 0 :=
    ae_all_iff.mpr fun i => (hm i).quasiMeasurePreserving.ae h
  filter_upwards [hh] with ω he m
  rw [← sub_eq_zero,prefix_diff]
  exact sum_eq_zero fun i _ => he i

end StarStickinessDraft
