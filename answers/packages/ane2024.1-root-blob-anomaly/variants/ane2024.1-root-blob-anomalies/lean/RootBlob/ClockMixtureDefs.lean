module

public import RootBlob.CoalescentClockDefs
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

noncomputable section

namespace RootBlob.Coalescent

/-- A common upper bound `N` supplies this many ordered-pair clock slots. -/
def clockCapacity (N : Nat) : Nat := N * (N - 1)

/-- The exact event frequency among all length-`k` clock histories.
For a probability interpretation use `N ≥ 2` and at most `N` initial lineages. -/
def clockProbability {α : Type} (N k : Nat) (event : List (Tree α) → Bool)
    (forest : List (Tree α)) : ℝ :=
  ((clockOutcomes N k forest).countP event : ℝ) / (clockCapacity N : ℝ) ^ k

/-- Poisson weights with mean `N(N-1)t/2`. The factor `1/2` gives each
unordered lineage pair the conventional Kingman rate one. -/
def poissonClockWeight (N : Nat) (t : ℝ) (k : Nat) : ℝ :=
  Real.exp (-((clockCapacity N : ℝ) * t / 2)) *
    ((clockCapacity N : ℝ) * t / 2) ^ k / (k.factorial : ℝ)

/-- An explicit continuous-time event law, obtained by Poisson mixing the
finite padded-clock laws with one fixed capacity `N`. Its definition does not
identify the laws obtained from different capacities. -/
def poissonClockProbability {α : Type} (N : Nat) (t : ℝ)
    (event : List (Tree α) → Bool) (forest : List (Tree α)) : ℝ :=
  ∑' k, poissonClockWeight N t k * clockProbability N k event forest

end RootBlob.Coalescent
