module

public import LocusQuartets.FocalEvents
public import LocusQuartets.SpeciesBirthRecovery
public import LocusQuartets.PopulationTrial

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Focal

open Six MeasureTheory Filter Topology
open LocusQuartets.Frame (cross)
open Species (Tagged)

variable {Ω : Type} [MeasurableSpace Ω] {K : Ω → ℕ}

/-- The input is a random locus tree with its gene genealogy. The
conditional calculation is required only on the events described by
Visible.exposed. All their complements may have arbitrary dependence
on every other quartet. -/
structure Observation (p : Rates) (agg : Bool) (B : Six.Tree) (t : ℝ)
    (μ : Measure Ω) (K : Ω → ℕ) (G : ∀ ω, Tagged Taxon (K ω)) : Prop where
  count : ProposalCounts μ K (p.load t)
  votes : ∀ f, Measurable fun ω => (G ω).weight agg f
  genealogy : ∀ f : Frame Taxon, pairs.Faces f → ∃ (a : Visible) (e : Layout p)
    (E : ℕ → Set Ω), (∀ k, MeasurableSet (E k)) ∧ ∀ k (A : Set ℝ), MeasurableSet A →
      μ.real {ω | K ω = k ∧ ω ∈ E k ∧
        ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f) ∈ A} =
        a.exposed e agg t (pairs.view B f) (A.indicator 1) k

variable {p : Rates} {agg : Bool} {B T : Six.Tree} {t : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : ∀ ω, Tagged Taxon (K ω)}

/-- Conditioning the actual counts on the complementary events gives
the continuations used in the full score law. -/
theorem Observation.sample (h : Observation p agg B t μ K G) (hp : p.u = 0) (ht : 0 < t) :
    Sample p agg B t μ (fun ω => (G ω).weights agg) K := by
  refine ⟨h.count.1,Tagged.measurable h.votes,fun f hf => ?_⟩
  obtain ⟨a,e,E,hE,he⟩ := h.genealogy f hf
  have hm (k : ℕ) : MeasurableSet {ω | K ω = k} := h.count.1 (measurableSet_singleton _)
  choose b hb using fun k => Tagged.residual h.votes μ f k ({ω | K ω = k} \ E k)
    ((hm k).diff (hE k)) (fun _ h => h.1)
  refine ⟨a.fill b,e,fun k A hA => ?_⟩
  have h₀ := he k Set.univ MeasurableSet.univ
  simp only [Set.mem_univ,and_true,Set.indicator_univ] at h₀
  have hc := measureReal_inter_add_sdiff (μ := μ) (s := {ω | K ω = k}) (hE k)
  have hmass : μ.real ({ω | K ω = k} \ E k) =
      proposals (p.load t) k - a.exposed e agg t (pairs.view B f) 1 k := by
    rw [← h₀,← h.count.2]
    exact eq_sub_of_add_eq' hc
  let X (ω : Ω) := ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f)
  have h₁ : {ω | K ω = k ∧ X ω ∈ A} ∩ E k =
      {ω | K ω = k ∧ ω ∈ E k ∧ X ω ∈ A} := by
    ext; simp only [Set.mem_inter_iff,Set.mem_ofPred]; tauto
  have h₂ : {ω | K ω = k ∧ X ω ∈ A} \ E k =
      {ω | ω ∈ {ω | K ω = k} \ E k ∧ X ω ∈ A} := by
    ext; simp only [Set.mem_sdiff,Set.mem_ofPred]; tauto
  simp only [Tagged.frame]
  rw [← measureReal_inter_add_sdiff (hE k),h₁,h₂,he k A hA,hb k A,hmass,
    a.complete e agg t b hp ht]

/-- Population and sample optima of the score read from the tagged
locus and gene trees, with the four-species sets counted once. -/
theorem tagged_prediction (hp : p.u = 0) (h : PopulationPredicts p agg B T) :
    ∀ᶠ t in 𝓝[>] 0, ∀ (K : Ω → ℕ) (G : ∀ ω, Tagged Taxon (K ω)),
      Observation p agg B t μ K G →
      (∀ U, Integrable (fun ω => Species.Observation.score agg (G ω) U) μ) ∧
      (∀ U, Optimal (fun V => ∫ ω, Species.Observation.score agg (G ω) V ∂μ) U ↔ U = T) ∧
      Selects (Measure.infinitePi (fun _ : ℕ => μ))
        (fun i ω => (G (ω i)).weights agg) (fun U => U = T) := by
  filter_upwards [quartet_prediction (μ := μ) h,time_pos] with t he ht
  intro K G hG
  exact he _ K (hG.sample hp ht) (Filter.Eventually.of_forall fun ω => (G ω).symmetric agg)
    Species.Observation.copy_limit

end LocusQuartets.Focal
