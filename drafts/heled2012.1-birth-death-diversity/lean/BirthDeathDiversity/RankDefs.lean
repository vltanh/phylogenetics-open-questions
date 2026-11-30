module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open scoped BigOperators

/-- Ordered choices of two distinct lineages at a backward merger. -/
def mergerChoices (k : ℕ) : Finset (Fin k × Fin k) :=
  (Finset.univ : Finset (Fin k)).offDiag

/-- The two orientations of a merger of a fixed tagged pair. -/
def taggedMergerChoices {k : ℕ} (a b : Fin k) : Finset (Fin k × Fin k) :=
  {(a, b), (b, a)}

/-- The uniform finite-event mass of a tagged-pair merger. -/
def uniformTaggedHazard {k : ℕ} (a b : Fin k) : ℝ :=
  (taggedMergerChoices a b).card / (mergerChoices k).card

/-- Conditional merger probability for two distinct tagged lineages. -/
def pairHazard (k : ℕ) : ℝ :=
  2 / ((k : ℝ) * ((k : ℝ) - 1))

/-- Survival through the mergers with more than `k` extant lineages. -/
def pairSurvival (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc (k + 1) n, (1 - pairHazard j)

/-- First-merger mass at the transition from `k` to `k - 1` lineages. -/
def pairRankMass (n k : ℕ) : ℝ :=
  pairSurvival n k * pairHazard k

/-- Closed form of the published pair-MRCA rank distribution.
The root is `k = 2`; the youngest merger is `k = n`. -/
def pairRankWeight (n k : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1) /
    (((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))

end BirthDeathDiversity
