module

public import EditRadius.Segments

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem seg_spec (W : Word) (r i : ℕ) :
    seg W r i = finalSeg W r ∨ i < edge W r (seg W r i+1) := by
  sorry

theorem seg_le (W : Word) (r i : ℕ) : seg W r i ≤ finalSeg W r := by
  sorry

theorem seg_mono (W : Word) (r : ℕ) : Monotone (seg W r) := by
  sorry

theorem seg_first (W : Word) (r i : ℕ) : edge W r (seg W r i) ≤ i := by
  sorry

theorem seg_last {W : Word} {r i : ℕ} (h : i ≤ W.length) :
    i ≤ edge W r (seg W r i+1) := by
  sorry

theorem seg_bound {W : Word} {r i k : ℕ} (h : seg W r i < k)
    (hk : k ≤ finalSeg W r) : i < edge W r k := by
  sorry

theorem edge_dist {W : Word} {r i j : ℕ} (hi : i ≤ j) (hj : j ≤ finalSeg W r) :
    edge W r i + (j-i) * B r ≤ edge W r j := by
  sorry

theorem seg_at {W : Word} {r i k : ℕ} (hl : edge W r k ≤ i)
    (hr : i < edge W r (k+1)) (hk : k ≤ finalSeg W r) : seg W r i = k := by
  sorry

end EditRadius
