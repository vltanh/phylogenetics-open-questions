module

public import CriticalCensus.TileMoments
public import CriticalCensus.CellDecoding

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem spread_cells {d b H : ℕ} {F : Family d} {L : Frame d}
    (hb : 2 ≤ b) (hp : independent F b H) (hg : gridded F H L) (π : Vec (d+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ D ≥ C, CellBounds F b H π (1 / b) D (spread L b π) := by
  obtain ⟨C,hC,h⟩ := tile_moment L 2
  refine ⟨C,hC,?_⟩
  intro D hD n hn
  refine ⟨?_,grid_separation hb hp hg π n hn⟩
  intro c
  let x := centroid b π n c
  have hs := scale_pos hb n
  obtain ⟨h₁,h₂⟩ := tile_balanced L hs x
  obtain ⟨h₃,h₄⟩ := h _ hs x
  refine ⟨h₁,h₂,h₃,h₄.trans ?_⟩
  rw [scale,← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _),
    one_div,inv_pow,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hD (by positivity)

end CriticalCensus
