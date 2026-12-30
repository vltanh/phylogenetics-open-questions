module

public import LocusQuartets.PopulationSelection
public import LocusQuartets.Process
public import LocusQuartets.Votes

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets

open MeasureTheory ProbabilityTheory Filter Topology

variable {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Weights α} {z : ℝ}

theorem CopyBound.product (h : CopyBound μ Y z) (i : ℕ) :
    CopyBound (Measure.infinitePi (fun _ : ℕ => μ)) (fun ω => Y (ω i)) z := by
  obtain ⟨K,⟨hK,hp⟩,hw⟩ := h
  refine ⟨fun ω => K (ω i), ⟨hK.comp (measurable_pi_apply i),fun k => ?_⟩,fun f => ?_⟩
  · have hmeas : MeasurableSet {ω | K ω = k} := hK (measurableSet_singleton k)
    change (Measure.infinitePi (fun _ : ℕ => μ) ((Function.eval i) ⁻¹' {ω | K ω = k})).toReal = _
    rw [← Measure.map_apply (measurable_pi_apply i) hmeas,Measure.infinitePi_map_eval]
    exact hp k
  · have ha := hw f
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ => μ) i] at ha
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable ha

theorem population_product [Finite α] (h : IntegrableWeights μ Y) (i : ℕ) :
    population (Measure.infinitePi (fun _ : ℕ => μ)) (fun ω => Y (ω i)) = population μ Y := by
  funext U
  have hm := (h.objective_integrable U).aestronglyMeasurable
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => μ) i] at hm
  unfold population
  have he := integral_map (μ := Measure.infinitePi (fun _ : ℕ => μ))
    (measurable_pi_apply i).aemeasurable hm
  rw [Measure.infinitePi_map_eval] at he
  exact he.symm

namespace Six

/-- On the independent product, positive probability of a single
family realizing all true disagreements suffices for the joint test. -/
theorem joint_product (B T : Tree) (Y : Ω → Weights Taxon) (hY : ∀ A C, Measurable fun ω => Y ω A C)
    (hp : 0 < μ {ω | ∀ f ∈ disagreements B T,
      f.weight (Y ω) - (Frame.cross f).weight (Y ω) = 1}) :
    Joint (Measure.infinitePi (fun _ : ℕ => μ)) (fun i ω => Y (ω i)) B T := by
  let d (f : Frame Taxon) (ω : Ω) := f.weight (Y ω) - (Frame.cross f).weight (Y ω)
  have hd (f : Frame Taxon) : Measurable (d f) := (hY _ _).sub (hY _ _)
  let X (ω : Ω) := ∑ f ∈ disagreements B T, d f ω
  have hx : Measurable X := Finset.measurable_fun_sum _ (fun f _ => hd f)
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  have hm (i : ℕ) : Measure.map (fun ω : ℕ → Ω => X (ω i)) ν = Measure.map X μ := by
    change Measure.map (X ∘ Function.eval i) (Measure.infinitePi (fun _ : ℕ => μ)) = _
    rw [← Measure.map_map hx (measurable_pi_apply i),Measure.infinitePi_map_eval]
  refine ⟨iIndepFun_infinitePi (X := fun _ => X) (fun _ => hx),
    fun i => ⟨(hx.comp (measurable_pi_apply i)).aemeasurable,
      (hx.comp (measurable_pi_apply 0)).aemeasurable,(hm i).trans (hm 0).symm⟩,?_⟩
  let E := {ω | ∀ f ∈ disagreements B T, d f ω = 1}
  have he : MeasurableSet E := by
    rw [show E = ⋂ f, ⋂ _ : f ∈ disagreements B T, {ω | d f ω = 1} by ext; simp [E]]
    exact MeasurableSet.iInter fun f => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hd f) measurable_const
  change 0 < Measure.infinitePi (fun _ : ℕ => μ) ((Function.eval 0) ⁻¹' E)
  rwa [← Measure.map_apply (measurable_pi_apply 0) he, Measure.infinitePi_map_eval]

end Six

namespace Focal

variable {p : Rates} {agg : Bool} {t : ℝ} {B T : Six.Tree}
    {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {V : Ξ → Weights Six.Taxon} {K : Ξ → ℕ}

/-- A stratum tested on the whole line gives the proposal count law
of the family, irrespective of its continuation reports. -/
theorem Sample.proposals (h : Sample p agg B t ν V K) (ht : 0 < t) :
    ProposalCounts ν K (p.load t) := by
  let f : Frame Six.Taxon := ⟨0,1,2,3,by decide,by decide,by decide,by decide,by decide,by decide⟩
  obtain ⟨_,_,hb,_⟩ := Six.exists_trees
  have hf : Six.pairs.Faces f := hb.1.faces (hb.1.shows (.inl ⟨false,.inl ⟨rfl,rfl⟩⟩))
  obtain ⟨a,e,ha⟩ := h.rows f hf
  obtain ⟨d,hd⟩ := a.project e agg t ht
  refine ⟨h.count,fun k => ?_⟩
  have hh := ha k Set.univ MeasurableSet.univ
  rw [hd,Set.indicator_univ,p.stratum_one] at hh
  simpa only [Set.mem_univ,and_true] using hh

variable [IsProbabilityMeasure ν]

/-- A physical bound on the single family's copy choices converts the
projected prediction into the expected optimum of that family and the
empirical optimum on its independent product. -/
theorem population_selects (h : Six.PopulationPredicts p agg B T) :
    ∀ᶠ t in 𝓝[>] 0, ∀ (V : Ξ → Weights Six.Taxon) (K : Ξ → ℕ),
      Sample p agg B t ν V K →
      (∀ f : Frame Six.Taxon, ∀ᵐ ω ∂ν, |f.weight (V ω)| ≤ ((K ω:ℝ)+1)^4) →
      (∀ U, Integrable (fun ω => objective (V ω) U) ν) ∧
      (∀ U, Optimal (population ν V) U ↔ U = T) ∧
      Selects (Measure.infinitePi (fun _ : ℕ => ν))
        (fun i ω => V (ω i)) (fun U => U = T) := by
  filter_upwards [h,time_pos] with t ht hpos
  intro V K hv hw
  have hc : CopyBound ν V (p.load t) := ⟨K,hv.proposals hpos,hw⟩
  have hi := hc.integrable (p.load_pos hpos).le hv.votes
  obtain ⟨_,hp,hs⟩ := ht _ _ _ (hv.product hpos) (hc.product 0)
  rw [population_product hi 0] at hp
  exact ⟨hi.objective_integrable,hp,hs⟩

end Focal
end LocusQuartets
