module

public import CriticalCensus.Extraction
public import CriticalCensus.Normalize

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def site {d : ℕ} (b : ℕ) (π : Vec (d+1)) (n : ℕ) (u : Vec d) : Vec d :=
  (scale b n)⁻¹ • (u - offset b π n)

theorem nearby {d : ℕ} (L : Frame d) {b : ℕ} (hb : 2 ≤ b) (π : Vec (d+1))
    (n : ℕ) (z : Vec d) :
    ∃ u, onGrid L u ∧ scale b n • (z - site b π n u) ∈ shape L := by
  sorry

theorem cell_probability {d b h j : ℕ} {F : Family d} {P : Block d}
    {xs : Level (d+1)} (hb : 2 ≤ b) (hP : describes P F h xs)
    {L : Frame d} {π : Vec (d+1)} {z u : Vec d}
    (hg : ∀ y ∈ P.support, onGrid L (realPoint (projected y)))
    (hu : onGrid L u) (hz : scale b (j+h) • (z - site b π (j+h) u) ∈ shape L) :
    volume.real (shape L) * blend F (spread L b π) j h xs z =
      scale b (j+h) ^ d * coefficient P u := by
  sorry

end CriticalCensus
