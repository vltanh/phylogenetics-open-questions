module

public import CriticalCensus.Energy

@[expose] public noncomputable section

namespace CriticalCensus

theorem dual_cauchy {d H : ℕ} (B W : Channel d)
    (hs : W.transpose = W) (ho : observed B W H)
    {n : ℕ} (hn : H ≤ n) (w m : Vec d) :
    0 ≤ form (gramian B W n)⁻¹ m ∧
    (dotProduct w m)^2 ≤ energy B W n w * form (gramian B W n)⁻¹ m := by
  sorry

end CriticalCensus
