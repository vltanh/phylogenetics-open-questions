module
public import FragmentRefinement.Defs

@[expose] public noncomputable section

namespace FragmentRefinement

def jcMismatch (d : ℝ) : ℝ := 3/4 * (1 - Real.exp (-4*d/3))

/-- Jukes–Cantor inversion with clipping to the mismatch range for distances in [0,D]. -/
def jcDistance (D p : ℝ) : ℝ :=
  -(3/4) * Real.log (1 - 4/3 * max 0 (min (jcMismatch D) p))

end FragmentRefinement
