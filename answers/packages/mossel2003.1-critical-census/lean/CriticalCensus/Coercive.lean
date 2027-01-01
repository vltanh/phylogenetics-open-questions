module

public import CriticalCensus.Energy

@[expose] public noncomputable section

namespace CriticalCensus

theorem observation_bound {d H : ℕ} {B W : Channel d} (hd : 0 < d)
    (hw : ∀ v, 0 ≤ form W v) (hp : ∀ v, energy B W H v = 0 → v = 0) :
    observed B W H := by
  sorry

end CriticalCensus
