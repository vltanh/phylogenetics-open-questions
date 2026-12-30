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
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧ ∀ r, Predicts p r B T := by
  exact Six.counterexample p h

theorem below_threshold (p : Rates) (agg : Bool) (B T : Tree) (ht : FalseTree T)
    (h : p.u < p.threshold agg) : Predicts p agg B T := by
  exact Six.threshold_low p agg ht h

theorem above_threshold (p : Rates) (agg : Bool) (B : Tree) (hb : TrueTree B)
    (h : p.threshold agg < p.u) : Predicts p agg B B := by
  exact Six.threshold_high p agg hb h

theorem thresholds (p : Rates) : 0 < p.threshold true ∧ p.threshold true < p.threshold false := by
  exact ⟨p.threshold_pos true, p.threshold_order⟩

theorem separation (b m c : ℝ) (hb : 0 < b) (hm : 0 ≤ m) (hc : 0 < c) :
    ∃ u : ℝ, ∃ hu : 0 ≤ u,
      let r : Rates := ⟨6,b,m,c,u,le_rfl,hb,hm,hc,hu,.inr rfl⟩
      r.threshold true < u ∧ u < r.threshold false ∧
        ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
          Predicts r true B B ∧ Predicts r false B T := by
  exact Six.separation_exists b m c hb hm hc

theorem forced_grouping {α ι Ω : Type*} [Finite α] [MeasurableSpace Ω]
    (p : Rates) (agg : Bool) (e : Pairs ι α) (B : LocusQuartets.Geometry.Topology α)
    (h : p.u = 0) (ha : (Set.range e).Nonempty) (hb : (Set.range e)ᶜ.Nonempty) :
    ∀ᶠ t in 𝓝[>] 0, ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : ℕ → Ω → Weights α), p.Observations agg e B t μ W → Selects μ W e.Groups := by
  exact p.grouping agg e B h ha hb

end LocusQuartetsChallenge
