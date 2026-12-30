module

public import SplitTest.BlockDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

/-- A lower bound on the required sample size for unknown block location. -/
def demand (m : ℕ) (t α β : ℝ) :=
  9 * max (Real.log (1 + m * (1-α-β)^2 / (α*(1-α))))
    (Real.log (1 + (1-α-β)^2 / (β*(1-β))) / 2) / (104 * t^2)

end SplitTest
