module

public import CalibratedInduced.Main

@[expose] public section

open scoped BigOperators

open CalibratedInduced

namespace CalibratedInducedChallenge

theorem split_deficit_from_orders
    {Order : Type*} [Fintype Order] (p : Order → ℝ) (hp : isLaw p)
    (crossings : Order → ℕ) (n : ℕ)
    (hn : ∀ o, 2 ≤ crossings o ∧ crossings o ≤ n) :
    let score := (∑ o, p o * (crossings o : ℝ)) / 2
    1 ≤ score ∧ score ≤ (n : ℝ)/2 ∧
    ((∀ o, crossings o = 2) → score = 1) ∧
    ((∑ o, if 4 ≤ crossings o then p o else 0) ≥ 1/2 → 3/2 ≤ score) :=
  CalibratedInduced.split_deficit_from_orders p hp crossings n hn

theorem exact_calibration
    {Mask Gene Edge : Type*} [Fintype Mask] [Fintype Gene] [Fintype Edge]
    (reference : Mask → ℝ) (geneLaw retention : Mask → Gene → ℝ)
    (supportMean coefficient : Mask → Gene → Edge → ℝ)
    (hpos : ∀ s g e, 0 < retention s g ∧ 0 < supportMean s g e) :
    correctedPopulation reference geneLaw retention retention supportMean supportMean coefficient =
      referencePopulation reference geneLaw coefficient :=
  CalibratedInduced.exact_calibration reference geneLaw retention supportMean coefficient hpos

theorem population_gap
    {Mask : Type*} [Fintype Mask]
    (reference minLength gap : Mask → ℝ) (changes : Mask → Prop) [DecidablePred changes]
    (href : ∀ s, 0 < reference s) (hmin : ∀ s, 0 < minLength s)
    (hchanged : ∀ s, changes s → minLength s / 2 ≤ gap s)
    (hsame : ∀ s, ¬ changes s → gap s = 0) :
    splitDeficit reference minLength changes ≤ ∑ s, reference s * gap s ∧
    ((∑ s, reference s * gap s) = 0 ↔ ∀ s, ¬ changes s) :=
  CalibratedInduced.population_gap reference minLength gap changes href hmin hchanged hsame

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
      referencePopulation reference geneLaw coefficient| ≤ η * ∑ s, reference s * bound s :=
  CalibratedInduced.approximate_calibration reference geneLaw retention retentionFit supportMean supportFit coefficient bound η hη href hLaw hratio hbound

theorem finite_sample
    {Ω Candidate : Type*} [Fintype Ω] [Fintype Candidate]
    (law : Ω → ℝ) (hlaw : isLaw law) (score : Candidate → Ω → ℝ)
    (truth : Candidate) (L : ℕ) (Γ R : ℝ) (hΓ : 0 < Γ) (hR : 0 < R)
    (hbound : ∀ c ω, |score c ω - score truth ω| ≤ R)
    (hgap : ∀ c, c ≠ truth → Γ ≤ ∑ ω, law ω * (score c ω - score truth ω)) :
    errorMass law score truth L ≤
      ((Fintype.card Candidate : ℝ)-1) * Real.exp (-(L : ℝ) * Γ^2 / (2*R^2)) :=
  CalibratedInduced.finite_sample law hlaw score truth L Γ R hΓ hR hbound hgap

theorem raw_quartet_reversal
    (η : ℝ) (hη : 0 < η ∧ η < 1) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      ∀ q : Quartet, q ≠ 1 →
        let w := fun r : Quartet => if r = 1 then 1 else 1 - η
        quartetScore (quartetMass u 0) w 1 < quartetScore (quartetMass u 0) w q :=
  CalibratedInduced.raw_quartet_reversal η hη

theorem unknown_selection
    (truth rival : Quartet) (hne : truth ≠ rival) :
    let trueLaw := quartetMass (3 / 4) truth
    let rivalLaw := quartetMass (3 / 4) rival
    let propensity := fun p : Quartet → ℝ => fun q => 1 / (8 * p q)
    trueLaw truth > trueLaw rival ∧ rivalLaw rival > rivalLaw truth ∧
    (∀ q, 0 < propensity trueLaw q ∧ propensity trueLaw q ≤ 1 ∧
      0 < propensity rivalLaw q ∧ propensity rivalLaw q ≤ 1) ∧
    selectedLaw trueLaw (propensity trueLaw) = selectedLaw rivalLaw (propensity rivalLaw) ∧
    selectedLaw trueLaw (propensity trueLaw) none = 5 / 8 :=
  CalibratedInduced.unknown_selection truth rival hne

end CalibratedInducedChallenge
