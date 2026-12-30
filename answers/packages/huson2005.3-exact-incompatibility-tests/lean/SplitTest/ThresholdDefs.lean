module

public import SplitTest.SiteDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

/-- Pairwise confidence radius for a tail multiplier and a target error. -/
def radius (n : ℕ) (C α : ℝ) := Real.sqrt (2 * Real.log (C / α) / n)

def budget (t : ℕ) (δ α β : ℝ) :=
  162 * max (Real.log (2 * (t:ℝ)^2 / α)) (Real.log (12 / β)) / δ^2

end SplitTest
