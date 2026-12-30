module

public import LocusQuartets.FamilyProjection

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Rates

open MeasureTheory ProbabilityTheory LocusQuartets.Frame

variable {Ω α ι : Type*} [MeasurableSpace Ω]

/-- Single-family probabilities within each proposal stratum yield the joint weight
observations on the independent product space. -/
theorem observations_product (p : Rates) (agg : Bool) (e : Pairs ι α)
    (B : Geometry.Topology α) (t : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Weights α) (K : Ω → ℕ) (hK : Measurable K)
    (hY : ∀ A C, Measurable fun ω => Y ω A C)
    (hrows : ∀ f : Frame α, e.Faces f → ∃ d, ∀ k (A : Set ℝ), MeasurableSet A →
      μ.real {ω | K ω = k ∧ f.weight (Y ω) - (cross f).weight (Y ω) ∈ A} =
        p.stratum t agg (e.view B f) d (A.indicator 1) k) :
    p.Observations agg e B t (Measure.infinitePi (fun _ : ℕ => μ))
      (fun i ω => Y (ω i)) := by
  refine ⟨fun i A C => (hY A C).comp (measurable_pi_apply i),?_⟩
  intro f hf
  obtain ⟨d,hd⟩ := hrows f hf
  let X (ω : Ω) := f.weight (Y ω) - (cross f).weight (Y ω)
  have hx : Measurable X := (hY _ _).sub (hY _ _)
  exact ⟨d,product_strata hK hx
    (fun k A => p.stratum t agg (e.view B f) d (A.indicator 1) k) hd⟩

end LocusQuartets.Rates
