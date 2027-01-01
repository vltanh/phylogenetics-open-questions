module

public import CriticalCensus.Stride

@[expose] public noncomputable section

namespace CriticalCensus

theorem energy_identity {d : ℕ} (B W : Channel d) (r : ℕ) (v : Vec d) :
    energy B W r v = form (gramian B W r) v := by
  sorry

theorem control_energy {d : ℕ} (hd : 0 < d) (B W : Channel d) {H : ℕ}
    (hH : 0 < H) (hs : spectralBound B) (ho : observed B W H) :
    ∃ K : ℝ, 0 < K ∧ leverage B W H K := by
  sorry

end CriticalCensus
