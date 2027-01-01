module

public import EditRadius.Slices

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem edge_le (W : Word) (r k : ℕ) : edge W r k ≤ W.length := by
  sorry

theorem edge_mono (W : Word) (r : ℕ) : Monotone (edge W r) := by
  sorry

theorem edge_last (W : Word) (r : ℕ) : edge W r (finalSeg W r + 1) = W.length := by
  sorry

theorem edge_step {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    edge W r k + B r ≤ edge W r (k+1) := by
  sorry

theorem edge_final_pos {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    edge W r (k+1) < edge W r (k+2) := by
  sorry

theorem edge_pair {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    ∀ p, 0 < p → p ≤ D r →
      ¬windowPeriod (glyph W) (edge W r k) (edge W r (k+2)-edge W r k) p := by
  sorry

theorem cycle_spec {W : Word} {r k : ℕ} (h : edge W r k + B r < edge W r (k+1)) :
    cycleLen W r k ∈ shortPeriods W r (edge W r k) (edge W r (k+1)) := by
  sorry

end EditRadius
