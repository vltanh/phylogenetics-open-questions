module

public import CriticalCensus.CenterBlock

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem normalized_difference {d b H h j : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {xs : Level (d+1)} {P : Block d}
    (hm : momentsMatch F b H π A V) (hh : H ≤ h) (hh' : h ≤ 2*H)
    (hx : xs.length = b^j) (hP : describes P F h xs) (y : Level (d+1)) :
    centered b π (j+h) y - (A h).mulVec (centered b π j xs) =
      (scale b j)⁻¹ • fluctuation (scale b h) P y := by
  sorry

end CriticalCensus
