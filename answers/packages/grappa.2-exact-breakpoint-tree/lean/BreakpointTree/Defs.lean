module

public import Mathlib

@[expose] public section

namespace BreakpointTree

variable {A : Type*} [DecidableEq A]

def loss (first second : Finset A) : ℕ := (first \ second).card

def messageCost {H : Type*} (adj : H → Finset A) (f : H → ℤ)
    (count : ℤ) (parent : Finset A) (child : H) : ℤ :=
  f child + count - ((adj child ∩ parent).card : ℤ)

end BreakpointTree
