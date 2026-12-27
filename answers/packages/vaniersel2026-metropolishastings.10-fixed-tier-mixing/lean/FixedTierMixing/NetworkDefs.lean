module

public import FixedTierMixing.ActionDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

def maxArcs (n r : ℕ) := 2*n + 3*r - 1

def choices (n r : ℕ) := 4 * maxArcs n r ^ 2

noncomputable def networkFactor (n r : ℕ) (ratio p : ℝ) : ℝ :=
  1 + ratio * (maxArcs n r : ℝ)^2 / p * (4 + 2 * (incidenceCap r : ℝ))^(4*r+2) *
    (1 + 6 * (n+2*r : ℕ) * (2^r : ℕ) * ballBound (choices n r) 1)

end FixedTierMixing
