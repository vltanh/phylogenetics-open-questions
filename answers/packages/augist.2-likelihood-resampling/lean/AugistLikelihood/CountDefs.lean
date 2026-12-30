module

public import AugistLikelihood.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators

namespace AugistLikelihood

/-- Pair collision rate in coalescent units. -/
def pairs (i : ℕ) := i.choose 2

abbrev Terms := List (ℕ × ℚ)

/-- Multiply by the first waiting density and integrate each monomial. -/
def prolong (r : ℕ) : Terms → Terms
  | [] => []
  | (d,c) :: tail =>
    let k := c * r / (r - (d : ℚ))
    (d,k) :: (r,-k) :: prolong r tail

/-- The polynomial for leaving with `j` of `i` lineages. -/
def countTerms : ℕ → ℕ → Terms
  | 0, j => if j = 0 then [(0, 1)] else []
  | i+1, j =>
    if j = i+1 then [(pairs (i+1), 1)]
    else if 0 < j ∧ j ≤ i then prolong (pairs (i+1)) (countTerms i j)
    else []

def evalTerms (x : ℝ) : Terms → ℝ
  | [] => 0
  | (d,c) :: tail => c * x ^ d + evalTerms x tail

def countMass (x : ℝ) (i j : ℕ) := evalTerms x (countTerms i j)

def RationalValue (x : ℝ) : Prop := ∃ q : ℚ, x = q

end AugistLikelihood
