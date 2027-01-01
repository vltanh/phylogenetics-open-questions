module

public import ContinuousLikelihood.Model

@[expose] public noncomputable section

namespace ContinuousLikelihood

def tally {Ω : Type} [DecidableEq Ω] {k : ℕ} (x : Fin k → Ω) (y : Ω) : ℝ :=
  ∑ i, if x i = y then (1 : ℝ) else 0

def residual {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (q : Law Ω) (x : Fin k → Ω) : ℝ :=
  ∑ y, (tally x y - k * q y) ^ 2 / q y

end ContinuousLikelihood
