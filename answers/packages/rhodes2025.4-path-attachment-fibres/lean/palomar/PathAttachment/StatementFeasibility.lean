module

public import PathAttachment.StatementDecoder

@[expose] public section

noncomputable section

namespace PathAttachment

def NoIsolated (p : ℕ → ℝ) : Prop :=
  ∀ j, 0 < p j → (0 < j ∧ 0 < p (j - 1)) ∨ 0 < p (j + 1)

def positiveEdges (n : ℕ) (p : ℕ → ℝ) : Finset ℕ :=
  (Finset.range n).filter (fun i => 0 < p i ∧ 0 < p (i + 1))

end PathAttachment
