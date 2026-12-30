module

public import StarStickiness.Growth

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

omit [Nonempty E] in
theorem persistent_witness {G : Fan E} {law : Measure (E → ℝ)} {z : E → ℝ}
    (h : fanPersistent G law z) : coneWitness G law z := by
  intro C hC
  by_cases hlt : ∀ u, fits C u → PopulationLoss law z < PopulationLoss law u
  · exact Or.inl hlt
  push Not at hlt
  obtain ⟨u,hu,hle⟩ := hlt
  obtain ⟨ha,hsgn⟩ := (h u ⟨C,hC,hu⟩).resolve_left hle.not_gt
  exact Or.inr ⟨_,hu,ha,fun d he ht => hsgn d ⟨he,C,hC,ht⟩⟩

theorem Proofs.iid_witness (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (G : Fan E) (z : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalMean G (fun i => data i ω) m z) ↔
      coneWitness G law z := by
  refine ⟨fun h => persistent_witness ((Proofs.iid_fan_mean μ law h2 data hm hind G z).mp h),?_⟩
  intro h
  have hh : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ C ∈ G, ∀ v, fits C v →
      prefixLoss (fun i => data i ω) m z ≤ prefixLoss (fun i => data i ω) m v := by
    refine ae_eventually_finite G.finite_toSet fun C hC => ?_
    rcases h C hC with hlt|⟨u,hu,ha,hs⟩
    · exact (iid_exclusion μ law h2 data hm hind hlt).mono fun _ hh => hh.mono fun _ he v hv =>
        (he v hv).le
    let s := {d | elementary d ∧ tangent C u d}
    have hf : s.Finite := elementary_finite.subset fun _ he => he.1
    have h' : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ d ∈ s,
        0 ≤ prefixScore (fun i => data i ω) m u d :=
      ae_eventually_finite hf fun d hd =>
        (iid_score_sign μ law h2 data hm hind u d).mpr (hs d hd.1 hd.2)
    filter_upwards [h',iid_same μ law data hm ha] with ω hw he
    filter_upwards [hw] with m hv v hc
    rw [← he m]
    exact (Proofs.cone_criterion (fun _ : Fin m => 1) (fun i : Fin m => data i.val ω)
      (fun _ => zero_le_one) hu).mpr (fun d hd ht => hv d ⟨hd,ht⟩) v hc
  filter_upwards [hh] with ω hw
  filter_upwards [hw] with m he v hv
  obtain ⟨C,hC,hv⟩ := hv
  exact he C hC v hv

theorem Proofs.iid_pull_criterion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {G : Fan E} {z : E → ℝ} (hz : onFan G z)
    (hp : ∀ d ∈ tests G z, ¬ ∀ᵐ y ∂law, score z d y = 0) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalUnique G (fun i => data i ω) m z) ↔
      fanPerturb G law z := by
  rw [Proofs.iid_fan_unique μ law h2 data hm hind,(Proofs.perturb_criterion law h2 hz).1]
  exact ⟨fun h => ⟨h.1,fun d hd => (h.2.1 d hd).resolve_right (hp d hd)⟩,
    fun h => ⟨h.1,fun d hd => Or.inl (h.2 d hd),Or.inl h.2⟩⟩

end StarStickinessDraft
