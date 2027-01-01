module

public import CriticalCensus.CellGeometry
public import CriticalCensus.Rounding

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def scale (b n : ℕ) := (Real.sqrt b)^n

def offset {d : ℕ} (b : ℕ) (π : Vec (d+1)) (n : ℕ) : Vec d :=
  fun i => (b : ℝ)^n * π i.castSucc

def onGrid {d : ℕ} (L : Frame d) (x : Vec d) : Prop :=
  ∃ k : Fin d → ℤ, L x = realPoint k

def gridded {d : ℕ} (F : Family d) (H : ℕ) (L : Frame d) : Prop :=
  ∀ n ≥ H, ∀ i y, occurs F n i y → onGrid L (realPoint (projected y))

def tile {d : ℕ} (L : Frame d) (s : ℝ) (x z : Vec d) : ℝ :=
  (s^d / volume.real (shape L)) * (shape L).indicator (fun _ => (1:ℝ)) (s • (z-x))

def spread {d : ℕ} (L : Frame d) (b : ℕ) (π : Vec (d+1)) : Noise d :=
  fun n c => tile L (scale b n) (centroid b π n c)

theorem scale_pos {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : 0 < scale b n := by
  have : 0 < b := by omega
  unfold scale
  positivity

theorem restore_projection {d b : ℕ} (hb : 2 ≤ b) (π : Vec (d+1)) (n : ℕ)
    (y : Level (d+1)) :
    scale b n • centered b π n y + offset b π n = realPoint (projected y) := by
  have hs := scale_pos hb n
  ext i
  unfold scale at hs
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, centered, scale, offset, realPoint,
    projected, Int.cast_natCast]
  rw [mul_div_cancel₀ _ hs.ne',sub_add_cancel]

end CriticalCensus
