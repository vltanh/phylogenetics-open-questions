import Mathlib

open scoped BigOperators

namespace CfnFullSupportChallenge

noncomputable section

abbrev Site := Fin 8
abbrev Taxon := Fin 4
abbrev QuartetLaw := Site → ℝ

structure Fidelity where
  pendant : Taxon → ℝ
  internal : ℝ

inductive Split where
  | ab_cd | ac_bd | ad_bc
  deriving DecidableEq

def firstSide : Split → Finset Taxon
  | .ab_cd => {0, 1}
  | .ac_bd => {0, 2}
  | .ad_bc => {0, 3}

def spin (site : Site) (tip : Taxon) : ℝ :=
  if site.val.testBit tip.val then -1 else 1

def character (site : Site) (tips : Finset Taxon) : ℝ :=
  ∏ tip ∈ tips, spin site tip

def modelMoment (split : Split) (branchValues : Fidelity) (tips : Finset Taxon) : ℝ :=
  (∏ tip ∈ tips, branchValues.pendant tip) *
    (if (tips ∩ firstSide split).card % 2 = 1 then branchValues.internal else 1)

def foldedSpectrum (split : Split) (branchValues : Fidelity) : QuartetLaw :=
  fun site =>
    (∑ tips ∈ (Finset.univ : Finset Taxon).powerset.filter (fun x => x.card % 2 = 0),
      modelMoment split branchValues tips * character site tips) / 8

def moment (law : QuartetLaw) (tips : Finset Taxon) : ℝ :=
  ∑ site, law site * character site tips

def allInCube (v : Fidelity) : Prop :=
  (∀ tip, 0 ≤ v.pendant tip ∧ v.pendant tip ≤ 1) ∧
    0 ≤ v.internal ∧ v.internal ≤ 1

def allFinite (v : Fidelity) : Prop :=
  allInCube v ∧ (∀ tip, 0 < v.pendant tip) ∧ 0 < v.internal

def centerCounts : Site → ℕ := ![9, 6, 6, 27, 6, 2, 2, 6]

def centerData : QuartetLaw := fun site => (centerCounts site : ℝ) / 64

def independentPairs (u v : ℝ) : QuartetLaw :=
  fun site => (1 + u * spin site 0 * spin site 1) *
    (1 + v * spin site 2 * spin site 3) / 8

def crossSum (site : Site) : ℝ :=
  (spin site 0 + spin site 1) * (spin site 2 + spin site 3)

def centerFit : QuartetLaw := independentPairs (1/2) (1/2)

def likelihoodLog {X : Type} [Fintype X] (data law : X → ℝ) : ℝ :=
  ∑ x, data x * Real.log (law x)

def positiveLaw {X : Type} [Fintype X] (law : X → ℝ) : Prop :=
  (∀ x, 0 < law x) ∧ (∑ x, law x) = 1

def dataDistance (f g : QuartetLaw) : ℝ := ∑ site, |f site - g site|

def isMaximum (domain : Fidelity → Prop) (data : QuartetLaw)
    (split : Split) (v : Fidelity) : Prop :=
  domain v ∧ positiveLaw (foldedSpectrum split v) ∧
    ∀ (otherSplit : Split) (other : Fidelity),
      domain other → positiveLaw (foldedSpectrum otherSplit other) →
        likelihoodLog data (foldedSpectrum otherSplit other) ≤ likelihoodLog data (foldedSpectrum split v)

def hasPendantProducts (v : Fidelity) (u w : ℝ) : Prop :=
  v.pendant 0 * v.pendant 1 = u ∧ v.pendant 2 * v.pendant 3 = w

end

end CfnFullSupportChallenge
