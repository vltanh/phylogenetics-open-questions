module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset BigOperators

namespace PDCoverage

variable {Mark Edge : Type*} [DecidableEq Mark]

def average (population : Finset Mark) (depth : ℕ) (f : Finset Mark → ℚ) : ℚ :=
  (∑ sample ∈ population.powersetCard depth, f sample) / (population.card.choose depth : ℚ)

def avoids (sample banned : Finset Mark) : ℚ := if Disjoint sample banned then 1 else 0

def hits (sample : Finset Mark) (required : List (Finset Mark)) : ℚ :=
  if required.all (fun group => !decide (Disjoint sample group)) then 1 else 0

def avoidProbability (population : Finset Mark) (depth : ℕ) (banned : Finset Mark) : ℚ :=
  ((population \ banned).card.choose depth : ℚ) / (population.card.choose depth : ℚ)

/-- Inclusion-exclusion on the indexed requirements, retaining repeated sets. -/
def signedAvoid (population : Finset Mark) (depth : ℕ) (banned : Finset Mark) :
    List (Finset Mark) → ℚ
  | [] => avoidProbability population depth banned
  | group :: rest =>
      signedAvoid population depth banned rest -
      signedAvoid population depth (banned ∪ group) rest

def hitProbability (population : Finset Mark) (depth : ℕ) (required : List (Finset Mark)) : ℚ :=
  signedAvoid population depth ∅ required

def pd (edges : Finset Edge) (length : Edge → ℚ) (required : Edge → List (Finset Mark))
    (sample : Finset Mark) : ℚ :=
  ∑ edge ∈ edges, length edge * hits sample (required edge)

def rootedRequired (distal : Finset Mark) : List (Finset Mark) := [distal]

def unrootedRequired (population distal : Finset Mark) : List (Finset Mark) :=
  [distal, population \ distal]

def sameCategory {Category : Type*} [DecidableEq Category] (population : Finset Mark)
    (category : Mark → Category) (held : Mark) : Finset Mark :=
  population.filter (fun mark => category mark = category held)

def heldOutCoverage {Category : Type*} [DecidableEq Category] (population : Finset Mark)
    (category : Mark → Category) (depth : ℕ) : ℚ :=
  1 - (∑ held ∈ population, average (population.erase held) depth
    (fun sample => avoids sample (sameCategory population category held))) / (population.card : ℚ)

def mix (t x y : ℚ) : ℚ := (1 - t) * x + t * y

def coverageWeight (low high target : ℚ) : ℚ := (target - low) / (high - low)

end PDCoverage
