module

public import LocusQuartets.PopulationShort
public import LocusQuartets.PopulationProduct
public import LocusQuartets.SpeciesBirthSample

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open MeasureTheory
open LocusQuartets.Frame (cross)

variable {α Ω : Type*} [DecidableEq α] [Finite α] {B : Full α}
    [MeasurableSpace Ω] {p : Clock B} {agg : Bool} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → Weights α} {K : Ω → ℕ}

/-- Recovery for a species tree with a common proposal count for all
quartets of a family. Each true split wins in expectation, and so does
the full tree. The sample statement is on the independent product. -/
theorem Sample.population (h : Sample p agg μ Y K) (hn : 4 ≤ B.tree.tips.card)
    (hs : p.load ≤ 1/32) (hH : 2*p.lower*B.tree.height ≤ 1)
    (hl : p.threshold * B.tree.height^2 ≤ B.minimumDuration hn)
    (hcopies : ∀ f : Frame α, ∀ᵐ ω ∂μ, |f.weight (Y ω)| ≤ ((K ω:ℝ)+1)^4) :
    (∀ U, Integrable (fun ω => objective (Y ω) U) μ) ∧
    (∀ f : Frame α, f.Shows B.topology →
      0 < ∫ ω, f.weight (Y ω) - (cross f).weight (Y ω) ∂μ) ∧
    (∀ U, Optimal (LocusQuartets.population μ Y) U ↔ U = B.topology) ∧
    Selects (Measure.infinitePi (fun _ : ℕ => μ))
      (fun i ω => Y (ω i)) (fun U => U = B.topology) := by
  have hc : CopyBound μ Y p.load := ⟨K,⟨h.count,h.proposals hn⟩,hcopies⟩
  have hi := hc.integrable p.load_ge h.votes
  have hw (i : ℕ) (A C : Set α) : Measurable (fun ω : ℕ → Ω => Y (ω i) A C) :=
    (h.votes A C).comp (measurable_pi_apply i)
  obtain ⟨_,hm,ho,he⟩ := p.population_recovery agg hn hs hH hl hw (hc.product 0)
    (fun f hf => by
      obtain ⟨d,hd⟩ := h.product f hf
      exact ⟨_,p.run_zero hf agg d,fun _ => ⟨d.clock,p.run_one hf agg d⟩,hd⟩)
  rw [population_product hi 0] at ho
  refine ⟨hi.objective_integrable,fun f hf => ?_,ho,he⟩
  let X (ω : Ω) := f.weight (Y ω) - (cross f).weight (Y ω)
  have hx : Measurable X := (h.votes _ _).sub (h.votes _ _)
  have hmap := integral_map (μ := Measure.infinitePi (fun _ : ℕ => μ))
    (measurable_pi_apply (0 : ℕ)).aemeasurable hx.aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at hmap
  exact (hm f hf).trans_eq hmap.symm

end LocusQuartets.Species
