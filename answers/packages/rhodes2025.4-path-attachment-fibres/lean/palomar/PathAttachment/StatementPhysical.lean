module

public import PathAttachment.StatementNetworkCount

@[expose] public section

noncomputable section

namespace PathAttachment

def physicalAtom (t : ℕ → ℝ) (e : ℕ) (w z : ℝ) : Atom where
  edge := e
  left := w * (t (e + 1) - z) / (t (e + 1) - t e)
  right := w * (z - t e) / (t (e + 1) - t e)

end PathAttachment
