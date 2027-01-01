module

public import CriticalCensus.ReadCell

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def blockWave {d : ℕ} (L : Frame d) (a s : ℝ) (Q : Fin (d+1) → Block d)
    (xs : Level (d+1)) (y t : Vec d) : ℂ :=
  (xs.map (fun i => phi L a (Q i) (s⁻¹ • t))).prod * wave (-dotProduct t (L y))

theorem mode_product {d b H h j : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {xs : Level (d+1)} {P : Block d}
    {Q : Fin (d+1) → Block d} (hp : independent F b H) (hm : momentsMatch F b H π A V)
    (hh : H ≤ h) (hh' : h ≤ 2*H) (hx : xs.length = b^j)
    (hP : describes P F h xs) (hQ : ∀ i, describes (Q i) F h [i])
    (L : Frame d) (u t : Vec d) :
    blockWave L (scale b h) (scale b j) Q xs
      (site b π (j+h) u - (A h).mulVec (centered b π j xs)) t =
      P.cavg (fun y => mode L (scale b (j+h)) u (realPoint (projected y)) t) := by
  sorry

end CriticalCensus
