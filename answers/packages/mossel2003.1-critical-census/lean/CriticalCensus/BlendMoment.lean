module

public import CriticalCensus.FourthBound
public import CriticalCensus.TestIntegration
public import CriticalCensus.Normalize

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem uniform_fourth {d b H h : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} (hb : 2 ≤ b) (hp : independent F b H)
    (hm : momentsMatch F b H π A V) (hh : H ≤ h) (hh' : h ≤ 2*H) (L : Frame d) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, ∀ xs : Level (d+1), xs.length = b^j →
    let x := (A h).mulVec (centered b π j xs)
    let p := blend F (spread L b π) j h xs
    Integrable (fun z => ‖z-x‖^4 * p z) ∧ (∫ z, ‖z-x‖^4 * p z) ≤ C := by
  sorry

end CriticalCensus
