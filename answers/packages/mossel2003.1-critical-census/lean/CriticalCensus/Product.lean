module

public import CriticalCensus.CenterBlock

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem add_fluctuations {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) {xs ys : Level (d+1)} {P Q R : Block d}
    (hP : describes P F h (xs++ys)) (hQ : describes Q F h xs) (hR : describes R F h ys)
    (s : ℝ) (x y : Level (d+1)) :
    fluctuation s P (x++y) = fluctuation s Q x + fluctuation s R y := by
  sorry

theorem product_phi {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) (L : Frame d) (s : ℝ) (t : Vec d)
    {Q : Fin (d+1) → Block d} (hQ : ∀ i, describes (Q i) F h [i])
    {xs : Level (d+1)} {P : Block d} (hP : describes P F h xs) :
    phi L s P t = (xs.map (fun i => phi L s (Q i) t)).prod := by
  sorry

theorem support_grid {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) {L : Frame d} (hg : gridded F H L)
    {xs : Level (d+1)} {P : Block d} (hP : describes P F h xs) :
    ∀ y ∈ P.support, onGrid L (realPoint (projected y)) := by
  sorry

end CriticalCensus
