module

public import BinaryPLR.Weights
public import BinaryPLR.WitnessDefs
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace BinaryPLR

/-- The original PLR dissimilarity. -/
def plr (α : ℝ) (σ : Nat → Path) (a b : Tree) : ℝ := weighted α (1 - α) σ a b

end BinaryPLR
