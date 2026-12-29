module

public import NetworkNodalBounds.Model

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

def slack (m r : ℕ) := 8*m - 3*(5*(r-1)-m)

def refinedValue (n : ℕ) : ℕ :=
  let m := n-1
  (n * (m * (300*(n-2)+60*m) + 128*m^2) -
    2 * ∑ r ∈ range n, (slack m r)^2)/300

end NetworkNodalBoundsChallenge
