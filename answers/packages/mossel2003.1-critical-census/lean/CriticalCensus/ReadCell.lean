module

public import CriticalCensus.Extraction
public import CriticalCensus.Normalize

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def site {d : ℕ} (b : ℕ) (π : Vec (d+1)) (n : ℕ) (u : Vec d) : Vec d :=
  (scale b n)⁻¹ • (u - offset b π n)

private theorem site_displacement {d b : ℕ} (hb : 2 ≤ b) (π : Vec (d+1)) (n : ℕ)
    (z u : Vec d) :
    scale b n • (z - site b π n u) = scale b n • z + offset b π n - u := by
  rw [site, smul_sub, smul_inv_smul₀ (scale_pos hb n).ne', sub_sub_eq_add_sub]

theorem nearby {d : ℕ} (L : Frame d) {b : ℕ} (hb : 2 ≤ b) (π : Vec (d+1))
    (n : ℕ) (z : Vec d) :
    ∃ u, onGrid L u ∧ scale b n • (z - site b π n u) ∈ shape L := by
  obtain ⟨u, hu, hz⟩ := rounding L (scale b n • z + offset b π n)
  exact ⟨u, hu, by rwa [site_displacement hb]⟩

theorem cell_probability {d b h j : ℕ} {F : Family d} {P : Block d}
    {xs : Level (d+1)} (hb : 2 ≤ b) (hP : describes P F h xs)
    {L : Frame d} {π : Vec (d+1)} {z u : Vec d}
    (hg : ∀ y ∈ P.support, onGrid L (realPoint (projected y)))
    (hu : onGrid L u) (hz : scale b (j+h) • (z - site b π (j+h) u) ∈ shape L) :
    volume.real (shape L) * blend F (spread L b π) j h xs z =
      scale b (j+h) ^ d * coefficient P u := by
  rw [site_displacement hb] at hz
  rw [blend, hP, coefficient, ← P.avg_mul, ← P.avg_mul]
  refine P.avg_congr fun y hy => ?_
  have hcell : scale b (j+h) • (z - centered b π (j+h) y) ∈ shape L ↔
      realPoint (projected y) = u := by
    rw [smul_sub, ← add_sub_add_right_eq_sub _ _ (offset b π (j+h)), restore_projection hb]
    exact ⟨fun h => unique_cell (hg y hy) hu h hz, fun e => by rwa [e]⟩
  change volume.real (shape L) * tile L (scale b (j+h)) (centered b π (j+h) y) z = _
  rw [tile, ← mul_assoc, mul_div_cancel₀ _ (cell_geometry L).2.2.1.ne']
  simp only [Set.indicator, hcell]

end CriticalCensus
