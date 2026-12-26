module
public import Decoding.Model

@[expose] public noncomputable section

namespace Decoding

def pulseTime (s : ℕ) : ℝ :=
  1 + 2 * ∑ j ∈ Finset.Ico 1 (4*s), (20*(s : ℝ)-5*j)/(20*s-j)

end Decoding
