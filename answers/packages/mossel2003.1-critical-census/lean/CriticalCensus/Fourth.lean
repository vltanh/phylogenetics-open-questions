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
  have hzero (T : Block d) : T.avg (fun y => fluctuation s T y i) = 0 := by
    simp only [fluctuation, Pi.sub_apply, T.avg_sub, T.avg_const, blockCenter, sub_self]
  have hmul (f : Level (d+1) → ℝ) (r : ℝ) : Q.avg (fun x => f x * r) = Q.avg f * r := by
    simp only [FinLaw.avg, Finset.sum_mul, mul_assoc]
  have hpow (u v : ℝ) : (u+v)^4 = u^4 + 4*u^3*v + 6*u^2*v^2 + 4*u*v^3 + v^4 := by ring
  unfold coordMoment
  constructor
  · rw [product_avg hp hh hP hQ hR]
    simp only [add_fluctuations hp hh hP hQ hR, Pi.add_apply, add_sq, R.avg_add, R.avg_const,
      R.avg_mul, hzero, mul_zero, add_zero, Q.avg_add, Q.avg_const]
  · rw [product_avg hp hh hP hQ hR]
    simp only [add_fluctuations hp hh hP hQ hR, Pi.add_apply, hpow, R.avg_add, R.avg_const,
      R.avg_mul, hzero, mul_zero, add_zero]
    simp only [Q.avg_add, Q.avg_const, hmul, Q.avg_mul, hzero, mul_zero, zero_mul, add_zero]

end CriticalCensus
