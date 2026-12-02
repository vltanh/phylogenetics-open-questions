module

public import LinkedFeatures.Proof

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace LinkedFeaturesChallenge

open LinkedFeatures

theorem conditional_reversibility {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] (L : Θ → ℝ)
    (hL : Measurable L) (hpos : ∀ x, 0 ≤ L x) :
    Measure.map Prod.swap (acceptedFlux prior L) = acceptedFlux prior L := by
  exact LinkedFeatures.conditional_reversibility prior L hL hpos

theorem full_refresh_minorization {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] (L : Θ → ℝ)
    (hL : Measurable L) (bound : ℝ) (hbound : 0 < bound)
    (range : ∀ x, 0 ≤ L x ∧ L x ≤ bound) (x : Θ) (hx : 0 < L x) :
    prior.withDensity (fun y => ENNReal.ofReal (L y / bound)) ≤ acceptedFrom prior L x := by
  exact LinkedFeatures.full_refresh_minorization prior L hL bound hbound range x hx

theorem rank_transform {α : Type*} [DecidableEq α]
    (w : Finset α → ℝ) (S : Finset α) :
    transformNormalizer w S = normalizer w S := by
  exact LinkedFeatures.rank_transform w S

theorem block_probability {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    (S B : Finset α) (hB : B.Nonempty) (sub : B ⊆ S) :
    chosenBlockMass w S B = w B * normalizer w (S \ B) := by
  exact LinkedFeatures.block_probability w S B hB sub

theorem sharing_probability {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    (S R : Finset α) (hR : R.Nonempty) (sub : R ⊆ S) :
    sharingMass w S R =
      ∑ B ∈ S.powerset.filter (fun B => R ⊆ B), w B * normalizer w (S \ B) := by
  exact LinkedFeatures.sharing_probability w S R hR sub

end LinkedFeaturesChallenge
