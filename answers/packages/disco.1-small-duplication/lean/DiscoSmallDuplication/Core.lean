module

public import DiscoSmallDuplication.Defs

open scoped Topology

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace DiscoSmallDuplication

/-- A fragment containing every queried species uses a distinct copy of each. -/
theorem vote_bound_by_single_species {Copy Species : Type*} [DecidableEq Copy]
    [DecidableEq Species] (fragments : Finset (Finset Copy)) (speciesOf : Copy → Species)
    (x : Species) (allCopies : Finset Copy)
    (contained : ∀ f ∈ fragments, f ⊆ allCopies)
    (disjoint : ∀ f ∈ fragments, ∀ g ∈ fragments, f ≠ g → Disjoint f g)
    (present : ∀ f ∈ fragments, x ∈ f.image speciesOf) :
    fragments.card ≤ (allCopies.filter (fun copy => speciesOf copy = x)).card := by
  classical
  have pick (f : {f // f ∈ fragments}) : ∃ y ∈ f.val, speciesOf y = x :=
    Finset.mem_image.mp (present f.val f.property)
  choose copy mem label using pick
  rw [← fragments.card_attach]
  apply Finset.card_le_card_of_injOn copy
  · intro f _
    exact Finset.mem_filter.mpr ⟨contained _ f.property (mem f), label f⟩
  · intro f _ g _ h
    apply Subtype.ext
    by_contra ne
    exact (Finset.disjoint_left.mp (disjoint _ f.property _ g.property ne)) (mem f)
      (h.symm ▸ mem g)

/-- Algebraic form of the positive rate interval in Theorem 1. -/
theorem margin_iff_rate_threshold {dup loss total longest shortest : ℝ}
    (hShortest : 0 < shortest) (hLength : 0 < total + longest) :
    0 < scoreMargin dup loss total longest shortest ↔
      dup < rateThreshold loss total longest shortest := by
  have hg : 0 < coalescentGap shortest :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hShortest))
  have h : 0 < 1 + Real.exp (-loss * total) * coalescentGap shortest := by positivity
  rw [scoreMargin, rateThreshold, sub_pos, ← div_lt_iff₀' (Real.exp_pos _),
    ← Real.exp_sub, lt_div_iff₀ hLength, Real.lt_log_iff_exp_lt h]
  ring_nf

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
    scoreMargin dup loss total longest shortest ≤ ∫ ω, envelope ω ∂P := by
  rw [← integral_add_compl hGoodMeasurable hIntegrable, scoreMargin]
  rw [sub_eq_add_neg, Real.exp_add, ← neg_mul] at hGood
  linarith only [hGood, hBad]

/-- Strict true-quartet dominance gives uniqueness among binary trees
once the quartet-display map is injective. -/
theorem unique_score_maximizer {Candidate Query : Type*} [Fintype Query]
    (display : Candidate → Query → Topology) (hInjective : Function.Injective display)
    (truth : Candidate) (weight : Query → Topology → ℝ)
    (hStrict : ∀ query split, split ≠ display truth query →
      weight query split < weight query (display truth query)) :
    ∀ rival : Candidate, rival ≠ truth →
      (∑ query, weight query (display rival query)) <
        ∑ query, weight query (display truth query) := by
  intro rival ne
  have diff : ∃ q, display rival q ≠ display truth q := by
    by_contra! same
    exact ne (hInjective (funext same))
  obtain ⟨q, hq⟩ := diff
  apply Finset.sum_lt_sum _ ⟨q, Finset.mem_univ q, hStrict q _ hq⟩
  intro i _
  by_cases h : display rival i = display truth i
  · exact le_of_eq (congrArg (weight i) h)
  · exact (hStrict i _ h).le

end DiscoSmallDuplication
