import Mathlib

namespace WeightedEdits

def invert (word : List ℤ) : List ℤ := word.reverse.map Neg.neg

def ceilThird (b : ℕ) : ℕ := (b + 2) / 3

def independentCost (r t i : ℚ) (nr nt ni : ℕ) : ℚ :=
  r * nr + t * nt + i * ni

end WeightedEdits
