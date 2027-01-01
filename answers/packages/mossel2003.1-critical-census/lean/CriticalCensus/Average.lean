module

public import CriticalCensus.Atomic

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem FinLaw.complex_eq {α : Type} (P : FinLaw α) (f : α → ℂ) :
    P.cavg f = (P.avg (fun x => (f x).re) : ℂ) + P.avg (fun x => (f x).im) * Complex.I := by
  sorry

theorem product_avg {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) {xs ys : Level (d+1)} {P Q R : FinLaw (Level (d+1))}
    (hP : describes P F h (xs++ys)) (hQ : describes Q F h xs) (hR : describes R F h ys)
    (f : Level (d+1) → ℝ) :
    P.avg f = Q.avg (fun x => R.avg (fun y => f (x++y))) := by
  sorry

theorem product_cavg {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) {xs ys : Level (d+1)} {P Q R : FinLaw (Level (d+1))}
    (hP : describes P F h (xs++ys)) (hQ : describes Q F h xs) (hR : describes R F h ys)
    (f : Level (d+1) → ℂ) :
    P.cavg f = Q.cavg (fun x => R.cavg (fun y => f (x++y))) := by
  sorry

end CriticalCensus
