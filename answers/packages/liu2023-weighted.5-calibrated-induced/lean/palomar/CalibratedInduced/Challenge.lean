module

public import Mathlib

@[expose] public section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

namespace CalibratedInducedChallenge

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

theorem split_deficit_from_orders
    {Order : Type*} [Fintype Order] (p : Order → ℝ) (hp : isLaw p)
    (crossings : Order → ℕ) (n : ℕ)
    (hn : ∀ o, 2 ≤ crossings o ∧ crossings o ≤ n) :
    let score := (∑ o, p o * (crossings o : ℝ)) / 2
    1 ≤ score ∧ score ≤ (n : ℝ)/2 ∧
    ((∀ o, crossings o = 2) → score = 1) ∧
    ((∑ o, if 4 ≤ crossings o then p o else 0) ≥ 1/2 → 3/2 ≤ score) := by
  sorry

theorem exact_calibration
    {Mask Gene Edge : Type*} [Fintype Mask] [Fintype Gene] [Fintype Edge]
    (reference : Mask → ℝ) (geneLaw retention : Mask → Gene → ℝ)
    (supportMean coefficient : Mask → Gene → Edge → ℝ)
    (hpos : ∀ s g e, 0 < retention s g ∧ 0 < supportMean s g e) :
    correctedPopulation reference geneLaw retention retention supportMean supportMean coefficient =
      referencePopulation reference geneLaw coefficient := by
  sorry

theorem population_gap
    {Mask : Type*} [Fintype Mask]
    (reference minLength gap : Mask → ℝ) (changes : Mask → Prop) [DecidablePred changes]
    (href : ∀ s, 0 < reference s) (hmin : ∀ s, 0 < minLength s)
    (hchanged : ∀ s, changes s → minLength s / 2 ≤ gap s)
    (hsame : ∀ s, ¬ changes s → gap s = 0) :
    splitDeficit reference minLength changes ≤ ∑ s, reference s * gap s ∧
    ((∑ s, reference s * gap s) = 0 ↔ ∀ s, ¬ changes s) := by
  sorry

theorem approximate_calibration
    {Mask Gene Edge : Type*} [Fintype Mask] [Fintype Gene] [Fintype Edge]
    (reference : Mask → ℝ) (geneLaw retention retentionFit : Mask → Gene → ℝ)
    (supportMean supportFit coefficient : Mask → Gene → Edge → ℝ)
    (bound : Mask → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (href : ∀ s, 0 ≤ reference s) (hLaw : ∀ s, isLaw (geneLaw s))
    (hratio : ∀ s g e,
      |retention s g * supportMean s g e / (retentionFit s g * supportFit s g e) - 1| ≤ η)
    (hbound : ∀ s g, (∑ e, |coefficient s g e|) ≤ bound s) :
    |correctedPopulation reference geneLaw retention retentionFit supportMean supportFit coefficient -
      referencePopulation reference geneLaw coefficient| ≤ η * ∑ s, reference s * bound s := by
  sorry

theorem finite_sample
    {Ω Candidate : Type*} [Fintype Ω] [Fintype Candidate]
    (law : Ω → ℝ) (hlaw : isLaw law) (score : Candidate → Ω → ℝ)
    (truth : Candidate) (L : ℕ) (Γ R : ℝ) (hΓ : 0 < Γ) (hR : 0 < R)
    (hbound : ∀ c ω, |score c ω - score truth ω| ≤ R)
    (hgap : ∀ c, c ≠ truth → Γ ≤ ∑ ω, law ω * (score c ω - score truth ω)) :
    errorMass law score truth L ≤
      ((Fintype.card Candidate : ℝ)-1) * Real.exp (-(L : ℝ) * Γ^2 / (2*R^2)) := by
  sorry

theorem raw_quartet_reversal
    (η : ℝ) (hη : 0 < η ∧ η < 1) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      ∀ q : Quartet, q ≠ 1 →
        let w := fun r : Quartet => if r = 1 then 1 else 1 - η
        quartetScore (quartetMass u 0) w 1 < quartetScore (quartetMass u 0) w q := by
  sorry

theorem unknown_selection
    (truth rival : Quartet) (hne : truth ≠ rival) :
    let trueLaw := quartetMass (3 / 4) truth
    let rivalLaw := quartetMass (3 / 4) rival
    let propensity := fun p : Quartet → ℝ => fun q => 1 / (8 * p q)
    trueLaw truth > trueLaw rival ∧ rivalLaw rival > rivalLaw truth ∧
    (∀ q, 0 < propensity trueLaw q ∧ propensity trueLaw q ≤ 1 ∧
      0 < propensity rivalLaw q ∧ propensity rivalLaw q ≤ 1) ∧
    selectedLaw trueLaw (propensity trueLaw) = selectedLaw rivalLaw (propensity rivalLaw) ∧
    selectedLaw trueLaw (propensity trueLaw) none = 5 / 8 := by
  sorry

end CalibratedInducedChallenge
