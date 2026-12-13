module

public import DiscoSmallDuplication.Main

open scoped Topology

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

open DiscoSmallDuplication

namespace DiscoSmallDuplicationChallenge

/-- A fragment containing every queried species uses a distinct copy of each. -/
theorem vote_bound_by_single_species {Copy Species : Type*} [DecidableEq Copy]
    [DecidableEq Species] (fragments : Finset (Finset Copy)) (speciesOf : Copy → Species)
    (x : Species) (allCopies : Finset Copy)
    (contained : ∀ f ∈ fragments, f ⊆ allCopies)
    (disjoint : ∀ f ∈ fragments, ∀ g ∈ fragments, f ≠ g → Disjoint f g)
    (present : ∀ f ∈ fragments, x ∈ f.image speciesOf) :
    fragments.card ≤ (allCopies.filter (fun copy => speciesOf copy = x)).card :=
  DiscoSmallDuplication.vote_bound_by_single_species fragments speciesOf x allCopies contained disjoint present

/-- Algebraic form of the positive rate interval in Theorem 1. -/
theorem margin_iff_rate_threshold {dup loss total longest shortest : ℝ}
    (hShortest : 0 < shortest) (hLength : 0 < total + longest) :
    0 < scoreMargin dup loss total longest shortest ↔
      dup < rateThreshold loss total longest shortest :=
  DiscoSmallDuplication.margin_iff_rate_threshold (dup := dup) hShortest hLength

/-- One-family expectation bound at the coupling interface of Theorem 1.
The omitted DLCoal construction supplies the two integral estimates. -/
theorem coupled_mean_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {good : Set Ω} (hGoodMeasurable : MeasurableSet good) (envelope : Ω → ℝ)
    (hIntegrable : Integrable envelope P)
    (dup loss total longest shortest : ℝ)
    (hGood : Real.exp (-dup * total - loss * total) * coalescentGap shortest ≤
      ∫ ω in good, envelope ω ∂P)
    (hBad : -(Real.exp (dup * longest) - Real.exp (-dup * total)) ≤
      ∫ ω in goodᶜ, envelope ω ∂P) :
    scoreMargin dup loss total longest shortest ≤ ∫ ω, envelope ω ∂P :=
  DiscoSmallDuplication.coupled_mean_bound P hGoodMeasurable envelope hIntegrable dup loss total longest shortest hGood hBad

/-- The Chebyshev and union-bound step, with the sample moments supplied.
The index consists of two rivals per four-species set. -/
theorem finite_locus_risk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n m : Nat) (hm : 0 < m) (gap secondMoment : ℝ)
    (hGap : 0 < gap)
    (scores : Fin (2 * n.choose 4) → Ω → ℝ)
    (expected : Fin (2 * n.choose 4) → ℝ)
    (hMeasurable : ∀ j, Measurable (scores j))
    (hMean : ∀ j, (m : ℝ) * gap ≤ expected j)
    (hCenteredMoment : ∀ j, Integrable (fun ω => (scores j ω - expected j) ^ 2) P)
    (hSecond : ∀ j, (∫ ω, (scores j ω - expected j) ^ 2 ∂P) ≤ (m : ℝ) * secondMoment) :
    P.real {ω | ∃ j, scores j ω ≤ 0} ≤ scoreErrorBound n m gap secondMoment :=
  DiscoSmallDuplication.finite_locus_risk P n m hm gap secondMoment hGap scores expected hMeasurable hMean hCenteredMoment hSecond

/-- Strict true-quartet dominance gives uniqueness among binary trees
once the quartet-display map is injective. -/
theorem unique_score_maximizer {Candidate Query : Type*} [Fintype Query]
    (display : Candidate → Query → Topology) (hInjective : Function.Injective display)
    (truth : Candidate) (weight : Query → Topology → ℝ)
    (hStrict : ∀ query split, split ≠ display truth query →
      weight query split < weight query (display truth query)) :
    ∀ rival : Candidate, rival ≠ truth →
      (∑ query, weight query (display rival query)) <
        ∑ query, weight query (display truth query) :=
  DiscoSmallDuplication.unique_score_maximizer display hInjective truth weight hStrict

/-- The eventual comparison step after the family strong law and score bound. -/
theorem eventual_dominance {Index : Type*} [Fintype Index]
    (averages actual : Nat → Index → ℝ) (limit : Index → ℝ)
    (hPositive : ∀ j, 0 < limit j)
    (hLower : ∀ m j, averages m j ≤ actual m j)
    (hLimit : ∀ j, Tendsto (fun m => averages m j) atTop (𝓝 (limit j))) :
    ∀ᶠ m in atTop, ∀ j, 0 < actual m j :=
  DiscoSmallDuplication.eventual_dominance averages actual limit hPositive hLower hLimit

/-- Proposition 2, retaining all ranked histories as separate draws. -/
theorem five_copy_counts (leftOnTie : Bool) :
    (rankedForests 4 ([0, 1, 2, 3, 4].map GeneTree.tip)).length = 180 ∧
    ((selectedQuartets leftOnTie).filter (· == .ab_cd)).length = 13 ∧
    ((selectedQuartets leftOnTie).filter (· == .ac_bd)).length = 8 ∧
    ((selectedQuartets leftOnTie).filter (· == .ad_bc)).length = 8 :=
  DiscoSmallDuplication.five_copy_counts leftOnTie

theorem uniform_mother_counts :
    (motherQuartets.filter (· == .ab_cd)).length = 60 ∧
    (motherQuartets.filter (· == .ac_bd)).length = 60 ∧
    (motherQuartets.filter (· == .ad_bc)).length = 60 :=
  DiscoSmallDuplication.uniform_mother_counts

end DiscoSmallDuplicationChallenge
