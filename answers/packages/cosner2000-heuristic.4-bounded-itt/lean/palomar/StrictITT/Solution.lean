import StrictITT

namespace StrictITTChallenge
open StrictITT

theorem bounded_score_reduction (circular : Bool) (w : Costs) (layout : Layout)
    (hLayout : layout.Valid) (k : ℕ) (cost : ℚ) :
    (∃ m ≤ k, Path circular w (source layout) (target layout) m cost) ↔
      ∃ a : List ℕ, a.length = layout.strips.length ∧ a.sum ≤ 3 * k ∧
        ∃ m ≤ k, Path circular w (source (reduce layout a)) (target (reduce layout a)) m cost := by
  sorry

theorem reduced_order_length (layout : Layout) (a : List ℕ) (k : ℕ)
    (hSize : a.length = layout.strips.length) (hCuts : a.sum ≤ 3 * k)
    (hStrips : layout.strips.length ≤ 3 * k + 1) :
    (source (reduce layout a)).length ≤ 12 * k + 2 := by
  sorry

theorem circular_buffer_bound (w : Costs) (layout : Layout) (hLayout : layout.Valid)
    (hNotSame : ¬ sameOrder true (source layout) (target layout))
    (hReversal : 0 < w.reversal) (hTransposition : 0 < w.transposition)
    (hInverted : 0 < w.inverted) (hWide : ∃ strip ∈ layout.strips, 2 ≤ strip.length) :
    ∃ m cost, Path true w (source layout) (target layout) m cost ∧
      cost ≤ (layout.strips.length : ℚ) * (2 * w.reversal + 3 * w.transposition) := by
  sorry

end StrictITTChallenge
