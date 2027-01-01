module

public import CriticalCensus.RecoverCells
public import CriticalCensus.CenterBlock

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem test_blend {d b h j : ℕ} {F : Family d} {xs : Level (d+1)}
    {P : Block d} (hP : describes P F h xs) (hb : 2 ≤ b) (L : Frame d) (π : Vec (d+1))
    {f : Vec d → ℝ} (hf : Continuous f) :
    let p := blend F (spread L b π) j h xs
    Integrable (fun z => f z * p z) ∧
    (∫ z, f z * p z) = P.avg (fun y =>
      ∫ z, f z * tile L (scale b (j+h)) (centered b π (j+h) y) z) := by
  sorry

theorem blend_probability {d b h j : ℕ} {F : Family d} {xs : Level (d+1)}
    {P : Block d} (hP : describes P F h xs) (hb : 2 ≤ b) (L : Frame d) (π : Vec (d+1)) :
    let p := blend F (spread L b π) j h xs
    (∀ z, 0 ≤ p z) ∧ Integrable p ∧ (∫ z, p z) = 1 := by
  sorry

end CriticalCensus
