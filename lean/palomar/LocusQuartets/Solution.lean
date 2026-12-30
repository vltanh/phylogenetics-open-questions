module

public import LocusQuartets.Main

public noncomputable section

namespace LocusQuartetsChallenge

open LocusQuartets LocusQuartets.Six Filter Topology MeasureTheory
open scoped Classical

theorem root_calculation :
    Root.count 255 = 1587600 ∧
    Root.votes Root.doubles true .xy 255 = 145794 ∧
    Root.votes Root.doubles true .xz 255 = 126662 ∧
    Root.votes Root.doubles false .xy 255 = 262848 ∧
    Root.votes Root.doubles false .xz 255 = 195420 := by
  exact LocusQuartets.root_calculation

theorem normalization (p : Rates) (agg : Bool) (v : View) (d : Continuation)
    (t : ℝ) (ht : 0 < t) : p.events agg v d t Set.univ = 1 := by
  exact LocusQuartets.normalization p agg v d t ht

theorem transversal (p : Rates) (agg : Bool) (d : ℝ → Continuation)
    (q : Profile) (s : Root.Split) :
    Leading 2 (fun t => p.contrast t agg (.transversal q s) (d t)) (p.crossTerm agg q s) := by
  exact p.cross_leading agg d q s

theorem sisters (p : Rates) (agg two : Bool) (d : ℝ → Continuation) :
    Leading 1 (fun t => p.contrast t agg (.sisters two) (d t)) (p.sistersTerm agg two) := by
  exact p.sisters_leading agg d two

theorem wrong_optimum (p : Rates) (h : p.u = 0) :
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧ ∀ r, PopulationPredicts p r B T := by
  exact Six.population_counterexample p h

theorem simultaneous (p : Rates) (agg : Bool) (h : p.u = 0) :
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
      ∀ᶠ t in 𝓝[>] 0, ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (W : ℕ → Ω → Weights Taxon),
        p.Observations agg pairs B t μ W ∧ (∀ i ω A C, W i ω A C = W i ω C A) ∧
        (∀ i, CopyBound μ (W i) (p.load t)) ∧
        (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
        (∀ U, Optimal (population μ (W 0)) U ↔ U = T) ∧ Selects μ W (fun U => U = T) := by
  exact Coupling.wrong_population p agg h

theorem single_birth (m S : ℕ) (hm : Root.lineages 31 ⊆ Root.lineages m)
    (hx : 0 ∈ Root.lineages S) (hy : 1 ∈ Root.lineages S) (agg : Bool) (s : Root.Split) :
    0 ≤ rootTest (Root.birth S) m agg .xy s id := by
  exact Root.birth_nonneg hm hx hy agg s

theorem one_proposal (a : Input) (agg : Bool) : 0 ≤ a.run agg id := by
  exact a.nonneg agg

theorem quadratic_bound (agg : Bool) (b : Family) (z m x : ℝ) (h : Reduced agg m x b)
    (hz : 0 ≤ z) (hs : z ≤ 1/32) (hm : 0 ≤ m) (hx : 0 < x) (hu : x ≤ 1) :
    x/4 - (16*z*m + 97*z^2) < b.mean z := by
  exact h.bound hz hs hm hx hu

theorem recovery {α Ω : Type*} [Finite α] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights α)
    (B : LocusQuartets.Geometry.Topology α) (agg : Bool) (z m x : ℝ)
    (hz : 0 ≤ z) (hs : z ≤ 1/32) (hm : 0 ≤ m) (hx : 0 < x) (hu : x ≤ 1)
    (hl : 4*(16*z*m + 97*z^2) ≤ x) (hw : ∀ i A C, Measurable (fun ω => W i ω A C))
    (hc : CopyBound μ (W 0) z)
    (ho : ∀ f : Frame α, f.Shows B → ∃ b, Reduced agg m x b ∧
      Replicates μ (difference W f) (b.events z)) :
    (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
    (∀ f : Frame α, f.Shows B → 0 < ∫ ω, difference W f 0 ω ∂μ) ∧
    (∀ U, Optimal (population μ (W 0)) U ↔ U = B) ∧ Selects μ W (fun U => U = B) := by
  exact quadratic_population hz hs hm hx hu hl hw hc ho

theorem transition (p : Rates) (agg : Bool) (B T : Tree) (g j : Curve)
    (hp : p.u = 0) (hb : TrueTree B) (ht : FalseTree T)
    (hg : p.Calibrated agg g) (hj : Other p agg j) :
    ∃ q, Leading 2 q (p.threshold agg) ∧ ∀ᶠ t in 𝓝[>] 0,
      Crossing (p.response g) q t ∧ TrialPhase p agg g j B T q t := by
  exact exact_trial_transition hp hb ht hg hj

theorem trial_witness (p : Rates) (agg : Bool) (B T : Tree)
    (hp : p.u = 0) (hb : TrueTree B) (ht : FalseTree T) :
    ∃ g j, p.Calibrated agg g ∧ Other p agg j ∧
      ∀ t s, 0 < t → 0 ≤ s → s ≤ t →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (Y : Ω → Weights Taxon) (K : Ω → ℕ),
            Trial p agg g j B T t s μ Y K ∧ ∀ ω A C, Y ω A C = Y ω C A := by
  exact Coupling.trial_witness p agg hb ht hp

theorem thresholds (p : Rates) : 0 < p.threshold true ∧ p.threshold true < p.threshold false := by
  exact ⟨p.threshold_pos true, p.threshold_order⟩

theorem ordered (p : Rates) (g f : Curve)
    (hl : p.Calibrated true g) (hr : p.Calibrated false f) (hp : p.u = 0) :
    ∃ q r : ℝ → ℝ, Leading 2 q (p.threshold true) ∧ Leading 2 r (p.threshold false) ∧
      ∀ᶠ t in 𝓝[>] 0, q t < r t ∧ Crossing (p.response g) q t ∧ Crossing (p.response f) r t := by
  exact hl.ordered hr hp

end LocusQuartetsChallenge
