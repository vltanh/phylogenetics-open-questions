module

public import CriticalCensus.Columns
public import CriticalCensus.Stride
public import CriticalCensus.Stationary

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem positive_power {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hπ : Stationary M π) (hbound : Below b M) : Primitive M := by
  sorry

end CriticalCensus
