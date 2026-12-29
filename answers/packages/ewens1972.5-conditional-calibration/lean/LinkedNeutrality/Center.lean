module
public import LinkedNeutrality.Tilt
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

theorem inward (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (n i j : ℕ)
    (ij : i ≤ j) (limit : 2*j ≤ n) : tilt p q n j ≤ tilt p q n i := by
  let h := j - i
  let k := n - j - i
  have eq : tilt p q n i - tilt p q n j =
      p^i * q^i * ((p^h - q^h) * (p^k - q^k)) := by
    unfold tilt
    rw [show n-i = i+h+k by unfold h k; omega,
        show n-j = i+k by unfold k; omega, show j = i+h by unfold h; omega]
    simp only [pow_add]
    ring
  apply sub_nonneg.mp
  rw [eq]
  apply mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg hq _))
  rcases le_total p q with pq | qp
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hp pq h))
      (sub_nonpos.mpr (pow_le_pow_left₀ hp pq k))
  · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hq qp h))
      (sub_nonneg.mpr (pow_le_pow_left₀ hq qp k))

theorem center (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ)
    (j : X → ℕ) (bound : ∀ x, 2*j x ≤ n)
    (c f : X → ℝ) (nn : ∀ x, 0 ≤ c x)
    (mono : ∀ x y, j x ≤ j y → f x ≤ f y) :
    mean (fun x => c x * tilt p q n (j x)) f * total c ≤
      mean c f * total (fun x => c x * tilt p q n (j x)) := by
  let u := fun x => tilt p q n (j x)
  have pair (x y : X) : 0 ≤ (u x - u y) * (f y - f x) := by
    rcases le_total (j x) (j y) with h | h
    · exact mul_nonneg (sub_nonneg.mpr (inward p q hp hq n _ _ h (bound y)))
        (sub_nonneg.mpr (mono x y h))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (inward p q hp hq n _ _ h (bound x))) (sub_nonpos.mpr (mono y x h))
  let v := fun x => c x * u x
  suffices h : mean v f * total c + total c * mean v f ≤
      mean c f * total v + total v * mean c f by
    change mean v f * total c ≤ mean c f * total v
    linarith only [h]
  unfold mean total
  simp only [sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  unfold v
  linarith only [mul_nonneg (mul_nonneg (nn x) (nn y)) (pair x y)]

end LinkedNeutrality
