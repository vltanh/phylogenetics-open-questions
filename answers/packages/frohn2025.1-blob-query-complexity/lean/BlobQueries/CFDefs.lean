module

public import BlobQueries.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace BlobQueries

open scoped BigOperators

/-- Decode the unique equal pair of concordance factors. Its remaining coordinate
names the quartet split, regardless of whether that coordinate is largest. -/
def decodeEqualities (eq01 eq02 eq12 : Bool) : Answer :=
  if !eq01 && !eq02 && eq12 then .first
  else if !eq01 && eq02 && !eq12 then .second
  else if eq01 && !eq02 && !eq12 then .third
  else .unresolved

/-- The three unrooted quartet concordance factors, in split order. -/
abbrev ConcordanceFactors := Fin 3 → ℝ

def exactCF (p : ConcordanceFactors) : Answer :=
  decodeEqualities (decide (p 0 = p 1)) (decide (p 0 = p 2))
    (decide (p 1 = p 2))

/-- A conservative threshold decoder: precisely one close pair identifies the
remaining split; ambiguous and fully separated patterns are unresolved. -/
def thresholdCF (threshold : ℝ) (p : ConcordanceFactors) : Answer :=
  decodeEqualities (decide (|p 0 - p 1| ≤ threshold))
    (decide (|p 0 - p 2| ≤ threshold))
    (decide (|p 1 - p 2| ≤ threshold))

/-- Every nonzero pairwise gap is separated from zero by `margin`. -/
def CFSeparated (margin : ℝ) (p : ConcordanceFactors) : Prop :=
  ∀ i j, p i ≠ p j → margin ≤ |p i - p j|

/-- Event mass for a finite sample space. Normalized nonnegative weights give
probabilities; the union bounds need only nonnegativity. -/
def eventMass {Ω : Type} [Fintype Ω] (weight : Ω → ℝ) (event : Ω → Bool) : ℝ :=
  ∑ ω, if event ω then weight ω else 0

/-- Empirical quartet concordance factors from bounded per-locus observations. -/
def empiricalCF {κ Ω : Type} {M : ℕ}
    (X : κ → Fin 3 → Fin M → Ω → ℝ) (sample : Ω) (query : κ) : ConcordanceFactors :=
  fun coordinate => (∑ locus, X query coordinate locus sample) / (M : ℝ)

end BlobQueries
