module

public import PathAttachment.StatementAtomLadder

@[expose] public section

noncomputable section

namespace PathAttachment

def networkProfile {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (v : Fin N) (t : ℕ → ℝ) (z : Fin N → ℝ) : ℕ → ℝ :=
  fun j => (dagRoute P v).distance z (t j)

end PathAttachment
