module

public import CriticalCensus.Product

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def coordMoment {d : ℕ} (P : Block d) (s : ℝ) (i : Fin d) (k : ℕ) :=
  P.avg (fun y => (fluctuation s P y i)^k)

theorem fourth_expansion {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) {xs ys : Level (d+1)} {P Q R : Block d}
    (hP : describes P F h (xs++ys)) (hQ : describes Q F h xs) (hR : describes R F h ys)
    (s : ℝ) (i : Fin d) :
    coordMoment P s i 2 = coordMoment Q s i 2 + coordMoment R s i 2 ∧
    coordMoment P s i 4 = coordMoment Q s i 4 +
      6 * coordMoment Q s i 2 * coordMoment R s i 2 + coordMoment R s i 4 := by
  sorry

end CriticalCensus
