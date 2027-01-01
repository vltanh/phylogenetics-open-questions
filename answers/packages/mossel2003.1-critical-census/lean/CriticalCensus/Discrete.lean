module

public import CriticalCensus.ReadMode
public import CriticalCensus.ExtractionSum

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem inverse_discrete {d b H h j : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {xs : Level (d+1)}
    {Q : Fin (d+1) → Block d} (hb : 2 ≤ b) (hp : independent F b H)
    (hm : momentsMatch F b H π A V) (hh : H ≤ h) (hh' : h ≤ 2*H)
    (hx : xs.length = b^j) (hQ : ∀ i, describes (Q i) F h [i])
    {L : Frame d} (hg : gridded F H L) (z : Vec d) :
    ∃ y : Vec d, scale b (j+h) • (z-y) ∈ shape L ∧
      let w := blockWave L (scale b h) (scale b j) Q xs
        (y - (A h).mulVec (centered b π j xs))
      let D := window d (scale b (j+h))
      Integrable (D.indicator w) ∧ (∫ t, D.indicator w t) =
        ((volume.real (shape L) * blend F (spread L b π) j h xs z : ℝ) : ℂ) := by
  sorry

end CriticalCensus
