module

public import CriticalCensus.Tiles

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem tile_integrable {d : ℕ} (L : Frame d) {s : ℝ} (hs : 0 < s)
    (x : Vec d) {f : Vec d → ℝ} (hf : Continuous f) :
    Integrable (fun z => f z * tile L s x z) := by
  sorry

theorem tile_integral {d : ℕ} (L : Frame d) {s : ℝ} (hs : 0 < s)
    (x : Vec d) (f : Vec d → ℝ) :
    (∫ z, f z * tile L s x z) =
      (∫ u in shape L, f (s⁻¹ • u + x)) / volume.real (shape L) := by
  sorry

end CriticalCensus
