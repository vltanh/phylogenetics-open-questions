module

public import CriticalCensus.Duality

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem density_support {d : ℕ} {V : Channel d} (hV : V.PosDef) (x a z : Vec d) :
    density V (z-x) * (1 + dotProduct a (V⁻¹.mulVec (z-x)) - form V⁻¹ a / 2) ≤
      density V (z-(x+a)) := by
  sorry

theorem leverage_shift {d r H : ℕ} {B W : Channel d} {K : ℝ} (hk : 0 < K)
    (hl : leverage B W H K) (hs : W.transpose = W) (ho : observed B W H)
    (hr : H ≤ r) (w : Vec d) :
    form (gramian B W r)⁻¹ ((B^r).transpose.mulVec w) ≤
      ((d:ℝ)^2 * K / ((r:ℝ)+1)) * ‖w‖^2 := by
  sorry

end CriticalCensus
