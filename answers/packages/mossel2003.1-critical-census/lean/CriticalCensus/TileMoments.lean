module

public import CriticalCensus.TileIntegral

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem tile_balanced {d : ℕ} (L : Frame d) {s : ℝ} (hs : 0 < s) (x : Vec d) :
    balanced (tile L s x) x ∧ Measurable (tile L s x) := by
  sorry

theorem tile_moment {d : ℕ} (L : Frame d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → ∀ x : Vec d,
      Integrable (fun z => ‖z-x‖^k * tile L s x z) ∧
      (∫ z, ‖z-x‖^k * tile L s x z) ≤ C / s^k := by
  sorry

end CriticalCensus
