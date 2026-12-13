module

public import Mathlib

@[expose] public section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

namespace CalibratedInduced

abbrev Quartet := Fin 3

def isLaw {Ω : Type*} [Fintype Ω] (law : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ law x) ∧ (∑ x, law x) = 1

def correctedPopulation {Mask Gene Edge : Type*}
    [Fintype Mask] [Fintype Gene] [Fintype Edge]
    (reference : Mask → ℝ) (geneLaw retention retentionFit : Mask → Gene → ℝ)
    (supportMean supportFit coefficient : Mask → Gene → Edge → ℝ) : ℝ :=
  ∑ s, reference s * ∑ g, geneLaw s g *
    ∑ e, (retention s g * supportMean s g e /
      (retentionFit s g * supportFit s g e)) * coefficient s g e

def referencePopulation {Mask Gene Edge : Type*}
    [Fintype Mask] [Fintype Gene] [Fintype Edge]
    (reference : Mask → ℝ) (geneLaw : Mask → Gene → ℝ)
    (coefficient : Mask → Gene → Edge → ℝ) : ℝ :=
  ∑ s, reference s * ∑ g, geneLaw s g * ∑ e, coefficient s g e

def splitDeficit {Mask : Type*} [Fintype Mask]
    (reference minLength : Mask → ℝ) (changes : Mask → Prop) : ℝ :=
  (∑ s, if changes s then reference s * minLength s else 0) / 2

def errorMass {Ω Candidate : Type*} [Fintype Ω] [Fintype Candidate]
    (law : Ω → ℝ) (score : Candidate → Ω → ℝ) (truth : Candidate) (L : ℕ) : ℝ :=
  ∑ sample : Fin L → Ω,
    if ∃ candidate : Candidate, candidate ≠ truth ∧
      (∑ j, score candidate (sample j)) ≤ ∑ j, score truth (sample j)
    then ∏ j, law (sample j) else 0

def quartetMass (u : ℝ) (truth q : Quartet) : ℝ :=
  if truth = q then 1 - 2*u/3 else u/3

def quartetScore (p w : Quartet → ℝ) (q : Quartet) : ℝ :=
  ∑ r : Quartet, p r * w r * (if r = q then 1 else 3 / 2)

def selectedLaw (p r : Quartet → ℝ) : Option Quartet → ℝ
  | some q => p q * r q
  | none => 1 - ∑ q : Quartet, p q * r q

end CalibratedInduced
