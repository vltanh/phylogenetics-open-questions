module

public import Mathlib

/-! Components shared by a fixed family are blocks of a partition.
The first statement gives detailed balance of the accepted flow for the prior-conditional
proposal on each fixed retained-state fibre. The other statements give the ranked
subset transform and the weighted block masses used for exact sampling. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators ENNReal
open MeasureTheory

namespace LinkedFeatures

noncomputable def acceptance (old new : ℝ) : ℝ :=
  if old = 0 then 0 else min 1 (new / old)

noncomputable def acceptedFlux {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (L : Θ → ℝ) : Measure (Θ × Θ) :=
  (prior.prod prior).withDensity (fun xy =>
    ENNReal.ofReal (L xy.1 * acceptance (L xy.1) (L xy.2)))

/-- Accepted part of the full-prior independence proposal from one state. -/
noncomputable def acceptedFrom {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (L : Θ → ℝ) (x : Θ) : Measure Θ :=
  prior.withDensity (fun y => ENNReal.ofReal (acceptance (L x) (L y)))

def IsPartition {α : Type*} [DecidableEq α] (S : Finset α)
    (P : Finset (Finset α)) : Prop :=
  (∀ B ∈ P, B.Nonempty ∧ B ⊆ S) ∧
    (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    P.biUnion id = S

noncomputable def partitions {α : Type*} [DecidableEq α] (S : Finset α) :
    Finset (Finset (Finset α)) := by
  classical
  exact S.powerset.powerset.filter (IsPartition S)

noncomputable def partitionWeight {α : Type*} (w : Finset α → ℝ)
    (P : Finset (Finset α)) : ℝ :=
  ∏ B ∈ P, w B

noncomputable def normalizer {α : Type*} [DecidableEq α]
    (w : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ P ∈ partitions S, partitionWeight w P

noncomputable def rankedSubsetPoly {α : Type*} [DecidableEq α]
    (w : Finset α → ℝ) (U : Finset α) : Polynomial ℝ := by
  classical
  exact ∑ B ∈ U.powerset.filter Finset.Nonempty, Polynomial.monomial B.card (w B)

/-- Coefficient of the formal exponential when the input has constant term zero. -/
noncomputable def exponentialCoeff (d : ℕ) (p : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), (p ^ j).coeff d / (j.factorial : ℝ)

noncomputable def transformNormalizer {α : Type*} [DecidableEq α]
    (w : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) *
    exponentialCoeff S.card (rankedSubsetPoly w U)

noncomputable def chosenBlockMass {α : Type*} [DecidableEq α]
    (w : Finset α → ℝ) (S B : Finset α) : ℝ := by
  classical
  exact ∑ P ∈ (partitions S).filter (fun P => B ∈ P), partitionWeight w P

noncomputable def sharingMass {α : Type*} [DecidableEq α]
    (w : Finset α → ℝ) (S R : Finset α) : ℝ := by
  classical
  exact ∑ P ∈ (partitions S).filter (fun P => ∃ B ∈ P, R ⊆ B), partitionWeight w P

end LinkedFeatures
-- END SHARED DEFINITIONS

open scoped BigOperators ENNReal
open MeasureTheory

namespace LinkedFeaturesChallenge

open LinkedFeatures

theorem conditional_reversibility {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] (L : Θ → ℝ)
    (hL : Measurable L) (hpos : ∀ x, 0 ≤ L x) :
    Measure.map Prod.swap (acceptedFlux prior L) = acceptedFlux prior L := by
  sorry

theorem full_refresh_minorization {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] (L : Θ → ℝ)
    (hL : Measurable L) (bound : ℝ) (hbound : 0 < bound)
    (range : ∀ x, 0 ≤ L x ∧ L x ≤ bound) (x : Θ) (hx : 0 < L x) :
    prior.withDensity (fun y => ENNReal.ofReal (L y / bound)) ≤ acceptedFrom prior L x := by
  sorry

theorem rank_transform {α : Type*} [DecidableEq α]
    (w : Finset α → ℝ) (S : Finset α) :
    transformNormalizer w S = normalizer w S := by
  sorry

theorem block_probability {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    (S B : Finset α) (hB : B.Nonempty) (sub : B ⊆ S) :
    chosenBlockMass w S B = w B * normalizer w (S \ B) := by
  sorry

theorem sharing_probability {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    (S R : Finset α) (hR : R.Nonempty) (sub : R ⊆ S) :
    sharingMass w S R =
      ∑ B ∈ S.powerset.filter (fun B => R ⊆ B), w B * normalizer w (S \ B) := by
  sorry

end LinkedFeaturesChallenge
