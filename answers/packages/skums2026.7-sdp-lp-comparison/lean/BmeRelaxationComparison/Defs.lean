import Mathlib

open scoped BigOperators

namespace BmeRelaxationComparison

def splitScore [Fintype V] [DecidableEq V] (W : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, W i j

def quartetLP (total least : ℝ) : ℝ := (total + least) / 4

def quartetSDP (total least : ℝ) : ℝ := (3 * total + 7 * least) / 16

def fold (x : ℝ) : ℝ := if 2*x < 1 then 2*x else 2*x - 1

def quadratic (x : ℝ) : ℝ := x * (1-x)

end BmeRelaxationComparison
