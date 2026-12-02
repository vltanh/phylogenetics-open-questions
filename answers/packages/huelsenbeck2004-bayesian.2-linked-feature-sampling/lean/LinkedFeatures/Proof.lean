module

public import LinkedFeatures.Model

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace LinkedFeatures

/-- Theorem 1, accepted flow for an independence move on each retained-state fibre. -/
theorem conditional_reversibility {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] (L : Θ → ℝ)
    (hL : Measurable L) (hpos : ∀ x, 0 ≤ L x) :
    Measure.map Prod.swap (acceptedFlux prior L) = acceptedFlux prior L := by
  -- The product measure is invariant under swapping the two draws.
  -- Its accepted-flow density is the minimum of the two likelihoods.
  sorry

/-- Prior-refresh minorization by the unnormalized posterior divided by the likelihood bound. -/
theorem full_refresh_minorization {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] (L : Θ → ℝ)
    (hL : Measurable L) (bound : ℝ) (hbound : 0 < bound)
    (range : ∀ x, 0 ≤ L x ∧ L x ≤ bound) (x : Θ) (hx : 0 < L x) :
    prior.withDensity (fun y => ENNReal.ofReal (L y / bound)) ≤ acceptedFrom prior L x := by
  -- Compare the two densities pointwise and use monotonicity of withDensity.
  sorry

/-- Theorem 2. The diagonal coefficient gives the unordered weighted partition sum. -/
theorem rank_transform {α : Type*} [DecidableEq α]
    (w : Finset α → ℝ) (S : Finset α) :
    transformNormalizer w S = normalizer w S := by
  -- Cancel terms whose union is a strict subset. The remaining degree
  -- forces disjoint blocks, and the factorial cancels orderings.
  sorry

/-- Theorem 3. The unnormalized mass of a specified block factors over its complement. -/
theorem block_probability {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    (S B : Finset α) (hB : B.Nonempty) (sub : B ⊆ S) :
    chosenBlockMass w S B = w B * normalizer w (S \ B) := by
  -- Insert or remove the distinguished block.
  sorry

/-- Theorem 3. Nonempty co-assigned sets determine a unique containing block. -/
theorem sharing_probability {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    (S R : Finset α) (hR : R.Nonempty) (sub : R ⊆ S) :
    sharingMass w S R =
      ∑ B ∈ S.powerset.filter (fun B => R ⊆ B), w B * normalizer w (S \ B) := by
  -- Split the events by the unique block containing the queried set.
  sorry

end LinkedFeatures
