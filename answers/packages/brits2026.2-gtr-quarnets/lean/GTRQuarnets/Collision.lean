module

public import GTRQuarnets.Theta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

namespace F81

variable {X : Type} [Fintype X] {pi : X → ℝ}

/-- The switched trinets have matching pair and triple attenuation products. -/
theorem cancellation (pi f g h : X → ℝ) (x : X) :
    step pi (1 / 7) f x * step pi (7 / 10) g x * step pi (7 / 10) h x +
    step pi 1 f x * step pi (1 / 10) g x * step pi (1 / 10) h x -
    (step pi (4 / 25) f x * step pi 1 g x * step pi (1 / 4) h x +
    step pi (4 / 25) f x * step pi (1 / 4) g x * step pi 1 h x) =
    (144 / 175 * avg pi g * avg pi h) * (f x - avg pi f) +
    (-(9 / 20) * avg pi f * avg pi h) * (g x - avg pi g) +
    (-(9 / 20) * avg pi f * avg pi g) * (h x - avg pi h) := by
  unfold step
  ring

theorem center_zero (mass : ∑ x, pi x = 1) (f : X → ℝ) (c : ℝ) :
    ∑ x, pi x * (c * (f x - avg pi f)) = 0 := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]
  conv_lhs => enter [1,2,x]; rw [mul_left_comm]
  rw [← Finset.mul_sum, ← Finset.sum_mul, mass]
  ring

theorem switched_equality (mass : ∑ x, pi x = 1) (f g h : X → ℝ) :
    star pi f g h (1 / 7) (7 / 10) (7 / 10) + star pi f g h 1 (1 / 10) (1 / 10) =
      star pi f g h (4 / 25) 1 (1 / 4) + star pi f g h (4 / 25) (1 / 4) 1 := by
  apply sub_eq_zero.mp
  unfold star avg
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [← mul_add, ← mul_sub, cancellation]
  simp only [mul_add, Finset.sum_add_distrib, center_zero mass, add_zero]

end F81

open F81

/-- Equality for every choice of conditional likelihood messages at the three ports. -/
theorem f81_collision {X : Type} [Fintype X] {pi : X → ℝ} (mass : ∑ x, pi x = 1)
    (f g h : X → ℝ) :
    theta pi f g h (1 / 7) (7 / 10) = triangle pi f g h (1 / 4) (4 / 25) := by
  rw [theta_stars mass, triangle_stars mass]
  have ht : (1 : ℝ) / 7 * (7 / 10) = 1 / 10 := by norm_num
  rw [ht, switched_equality mass]

theorem f81_patterns {X : Type} [Fintype X] [DecidableEq X]
    {pi : X → ℝ} (mass : ∑ x, pi x = 1) (s t u : ℝ) (a b c : X) :
    theta pi (fun x => F81.kernel pi s x a) (fun x => F81.kernel pi t x b)
      (fun x => F81.kernel pi u x c) (1 / 7) (7 / 10) =
    triangle pi (fun x => F81.kernel pi s x a) (fun x => F81.kernel pi t x b)
      (fun x => F81.kernel pi u x c) (1 / 4) (4 / 25) :=
  f81_collision mass _ _ _

end GTRQuarnets
