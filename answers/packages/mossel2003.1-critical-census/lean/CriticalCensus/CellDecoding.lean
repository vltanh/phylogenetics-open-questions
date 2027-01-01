module

public import CriticalCensus.Tiles

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem grid_separation {d b H : ℕ} {F : Family d} {L : Frame d}
    (hb : 2 ≤ b) (hp : independent F b H) (hg : gridded F H L)
    (π : Vec (d+1)) (n : ℕ) (hn : H ≤ n)
    (i j : Fin (d+1)) (x y : Level (d+1)) (hx : occurs F n i x) (hy : occurs F n j y)
    (z : Vec d) (hz : 0 < spread L b π n (counts x) z)
    (hz' : 0 < spread L b π n (counts y) z) : counts x = counts y := by
  sorry

end CriticalCensus
