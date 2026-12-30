module

public import CalibratedGap.ScoreDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators

namespace CalibratedGap

def scoreRank {Ω : Type} {M : ℕ} (T : Ω → ℝ) (w : Fin (M+1) → Ω) (i : Fin (M+1)) : ℝ :=
  (∑ j, if T (w i) ≤ T (w j) then 1 else 0) / (M+1:ℝ)

def rankedP {Ω : Type} {M : ℕ} (T : Ω → ℝ) (w : Ω) (rep : Fin M → Ω) : ℝ :=
  (1 + ∑ i, if T w ≤ T (rep i) then 1 else 0) / (M+1:ℝ)

end CalibratedGap
