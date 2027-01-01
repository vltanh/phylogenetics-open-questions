module

public import CriticalCensus.Lattice

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem product_law {d b : ℕ} {M : Channel (d+1)} (hM : Stochastic M) (H : ℕ) :
    independent (forest b M) b H := by
  sorry

theorem support_law {d b L : ℕ} {M : Channel (d+1)} (hb : 2 ≤ b) (hM : Stochastic M)
    (hpow : ∀ i j, 0 < (M^L) i j) : commonSpan (forest b M) (2*L) := by
  sorry

end CriticalCensus
