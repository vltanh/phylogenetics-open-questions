module

public import CriticalCensus.Atomic

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem FinLaw.complex_eq {α : Type} (P : FinLaw α) (f : α → ℂ) :
    P.cavg f = (P.avg (fun x => (f x).re) : ℂ) + P.avg (fun x => (f x).im) * Complex.I := by
  apply Complex.ext
  · simp [FinLaw.cavg, FinLaw.avg, Complex.re_sum]
  · simp [FinLaw.cavg, FinLaw.avg, Complex.im_sum]

theorem product_avg {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) {xs ys : Level (d+1)} {P Q R : FinLaw (Level (d+1))}
    (hP : describes P F h (xs++ys)) (hQ : describes Q F h xs) (hR : describes R F h ys)
    (f : Level (d+1) → ℝ) :
    P.avg f = Q.avg (fun x => R.avg (fun y => f (x++y))) := by
  rw [← hP, (hp h hh).2.1, hQ]
  exact congrArg Q.avg (funext fun x => hR _)

theorem product_cavg {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) {xs ys : Level (d+1)} {P Q R : FinLaw (Level (d+1))}
    (hP : describes P F h (xs++ys)) (hQ : describes Q F h xs) (hR : describes R F h ys)
    (f : Level (d+1) → ℂ) :
    P.cavg f = Q.cavg (fun x => R.cavg (fun y => f (x++y))) := by
  rw [FinLaw.complex_eq P, FinLaw.complex_eq Q, product_avg hp hh hP hQ hR,
    product_avg hp hh hP hQ hR]
  simp only [FinLaw.complex_eq R, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_add, add_zero, mul_one, mul_zero, zero_sub, neg_zero]

end CriticalCensus
