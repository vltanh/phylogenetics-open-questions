module

public import LocusQuartets.PopulationNormalization
public import LocusQuartets.PopulationPhase
public import LocusQuartets.PopulationWitness
public import LocusQuartets.PopulationSpecies

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets

open MeasureTheory Filter Topology

namespace Focal

variable {p : Rates} {agg : Bool} {B T : Six.Tree}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The population score in the single-family model is the sum over
four-species sets, with no frame multiplicity. -/
theorem quartet_prediction (h : Six.PopulationPredicts p agg B T) :
    ∀ᶠ t in 𝓝[>] 0, ∀ (Y : Ω → Weights Six.Taxon) (K : Ω → ℕ),
      Sample p agg B t μ Y K → (∀ᵐ ω ∂μ, SymmetricWeights (Y ω)) →
      (∀ f : Frame Six.Taxon, ∀ᵐ ω ∂μ, |f.weight (Y ω)| ≤ ((K ω:ℝ)+1)^4) →
      (∀ U, Integrable (fun ω => quartetObjective (Y ω) U) μ) ∧
      (∀ U, Optimal (fun V => ∫ ω, quartetObjective (Y ω) V ∂μ) U ↔ U = T) ∧
      Selects (Measure.infinitePi (fun _ : ℕ => μ))
        (fun i ω => Y (ω i)) (fun U => U = T) := by
  filter_upwards [population_selects (ν := μ) h,time_pos] with t ha ht
  intro Y K hs hy hw
  have hc : CopyBound μ Y (p.load t) := ⟨K,hs.proposals ht,hw⟩
  have hi := hc.integrable (p.load_pos ht).le hs.votes
  obtain ⟨_,hp,he⟩ := ha Y K hs hw
  exact ⟨hi.quartet_integrable hy,fun U => (population_iff_quartets hy U).symm.trans (hp U),he⟩

end Focal

end LocusQuartets
