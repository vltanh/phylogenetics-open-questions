module

public import NormalizedMDC.Main
public import NormalizedMDC.Correction

@[expose] public section

namespace NormalizedMDC

/-- The repaired loss normalizes by both gene diameter and uniform candidate mean. -/
theorem two_sided_normalization (g s : Fin 15) :
    correctedLoss (quartet g) s =
      48 * (dc (quartet g) (quartet s) : ℝ) /
        ((diameter g : ℝ) * candidateMean s) := by
  rw [diameter_formula, candidate_mean_formula]
  cases hg : balanced (quartet g) <;> cases hs : balanced (quartet s) <;>
    norm_num [correctedLoss, geneWeight, hg, hs] <;> ring

end NormalizedMDC
