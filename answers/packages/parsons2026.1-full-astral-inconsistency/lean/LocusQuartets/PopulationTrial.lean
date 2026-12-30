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

namespace Six

open Rates

variable {p : Rates} {agg : Bool} {B T : Tree} {g j : Curve} {q : ℝ → ℝ} {t : ℝ}

/-- For independent samples the marginal experiment specifies the
population and empirical winners. At equality the joint test needs only
a positive probability witness from one family. -/
def ProductPhase (p : Rates) (agg : Bool) (g j : Curve) (B T : Tree)
    (q : ℝ → ℝ) (t : ℝ) :=
  ∀ s, 0 < s → s ≤ t → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → Weights Taxon),
      let ν := Measure.infinitePi (fun _ : ℕ => μ)
      let W := fun i (ω : ℕ → Ω) => Y (ω i)
      let L := fun U => ∫ ω, quartetObjective (Y ω) U ∂μ
      Experiment p agg g j B T t s ν W →
      CopyBound μ Y (p.rate * span t s) → (∀ᵐ ω ∂μ, SymmetricWeights (Y ω)) →
      (∀ U, Integrable (fun ω => quartetObjective (Y ω) U) μ) ∧
      (s < q t → (∀ U, Optimal L U ↔ U = T) ∧ Selects ν W (fun U => U = T)) ∧
      (q t < s → (∀ U, Optimal L U ↔ U = B) ∧ Selects ν W (fun U => U = B)) ∧
      (s = q t → (∀ U, Optimal L U ↔ U = B ∨ U = T) ∧
        Selects ν W (fun U => U = B ∨ U = T) ∧
        (0 < μ {ω | ∀ f ∈ disagreements B T,
          f.weight (Y ω) - (Frame.cross f).weight (Y ω) = 1} → Half ν W B ∧ Half ν W T))

theorem PopulationPhase.product (hp : PopulationPhase p agg g j B T q t)
    (he : Phase p agg g j B T q t) : ProductPhase p agg g j B T q t := by
  intro s hs hst Ω _ μ _ Y ν W L hx hc hy
  have hm : ∀ A C, Measurable fun ω => Y ω A C := by
    obtain ⟨_,hm,_⟩ := hx
    have hd : Measurable (fun ω : Ω => fun _ : ℕ => ω) := Measurable.of_eval fun _ => measurable_id
    exact fun A C => (hm.1 0 A C).comp hd
  have ht := hs.trans_le hst
  have hi := hc.integrable (mul_nonneg p.rate_pos.le (by unfold span; positivity)) hm
  obtain ⟨_,h₁,h₂,h₃⟩ := hp s hs hst (ℕ → Ω) ν W hx (hc.product 0)
  obtain ⟨e₁,e₂,e₃⟩ := he s hs hst (ℕ → Ω) ν W hx
  have eq (U : Tree) : Optimal L U ↔ Optimal (population ν (W 0)) U := by
    rw [show population ν (W 0) = population μ Y from population_product hi 0]
    exact (population_iff_quartets hy U).symm
  refine ⟨hi.quartet_integrable hy,fun h => ⟨fun U => (eq U).trans (h₁ h U),e₁ h⟩,
    fun h => ⟨fun U => (eq U).trans (h₂ h U),e₂ h⟩,?_⟩
  intro h
  exact ⟨fun U => (eq U).trans ((h₃ h).1 U),(h₃ h).2,
    fun hw => (e₃ h (joint_product B T Y hm hw)).2⟩

theorem exact_product_transition (hp : p.u = 0) (hb : TrueTree B) (ht : FalseTree T)
    (hg : p.Calibrated agg g) (hj : Other p agg j) :
    ∃ q, Leading 2 q (p.threshold agg) ∧ ∀ᶠ t in 𝓝[>] 0,
      Crossing (p.response g) q t ∧ ProductPhase p agg g j B T q t := by
  obtain ⟨q,hq,h⟩ := exact_population_transition hp hb ht hg hj
  exact ⟨q,hq,h.mono fun _ he => ⟨he.1,he.2.1.product he.2.2⟩⟩

end Six
end LocusQuartets
