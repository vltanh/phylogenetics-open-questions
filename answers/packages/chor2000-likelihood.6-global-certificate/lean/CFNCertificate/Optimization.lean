module

public import CFNCertificate.Core

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CFNCertificate

variable {d : Nat}

theorem curvature_from_centre_and_drift (C H : Fin d → Fin d → ℝ) (v : EdgeVector d)
    (drift μ : ℝ) (centre : quadratic C v ≤ -(drift + μ) * squaredNorm v)
    (changeBound : |quadratic (fun i j => H i j - C i j) v| ≤ drift * squaredNorm v) :
    quadratic H v ≤ -μ * squaredNorm v := by
  have heq : quadratic (fun i j => H i j - C i j) v = quadratic H v - quadratic C v := by
    simp only [quadratic, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [heq] at changeBound
  have h := (abs_le.mp changeBound).2
  linarith

theorem value_gap_from_quadratic_bound (f : EdgeVector d → ℝ) (x u g : EdgeVector d)
    (μ : ℝ) (curvature : 0 < μ)
    (bound : f u - f x ≤
      (∑ i, g i * (u i - x i)) - (μ / 2) * squaredNorm (u - x)) :
    f u - f x ≤ squaredNorm g / (2 * μ) := by
  have h (i : Fin d) : g i * (u i - x i) - (μ / 2) * (u i - x i)^2 ≤
      (g i)^2 / (2 * μ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * μ)).mpr
    nlinarith [sq_nonneg (μ * (u i - x i) - g i)]
  calc
    _ ≤ _ := bound
    _ = ∑ i, (g i * (u i - x i) - (μ / 2) * (u i - x i)^2) := by
      simp only [squaredNorm, Finset.sum_sub_distrib, Finset.mul_sum, Pi.sub_apply]
    _ ≤ ∑ i, (g i)^2 / (2 * μ) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [squaredNorm, Finset.sum_div]

theorem rounded_contraction_bound (distance : Nat → ℝ) (a err initial : ℝ)
    (ha : 0 ≤ a) (ha₁ : a < 1)
    (start : distance 0 ≤ initial)
    (step : ∀ k, distance (k + 1) ≤ a * distance k + err) (k : Nat) :
    distance k ≤ initial * a^k + err * (1 - a^k) / (1 - a) := by
  induction k with
  | zero =>
    simpa using start
  | succ k ih =>
    calc
      distance (k + 1) ≤ a * distance k + err := step k
      _ ≤ a * (initial * a^k + err * (1 - a^k) / (1 - a)) + err := by gcongr
      _ = initial * a^(k+1) + err * (1 - a^(k+1)) / (1 - a) := by
        rw [pow_succ]
        field_simp [sub_ne_zero.mpr ha₁.ne']
        ring

theorem projection_nonexpansive_coordinate (t x y : EdgeVector d) (R : ℝ) (i : Fin d) :
    |project t R x i - project t R y i| ≤ |x i - y i| := by
  unfold project
  calc
    _ ≤ |min (t i + R) (x i) - min (t i + R) (y i)| := by
      simpa only [max_comm (t i - R)] using
        abs_max_sub_max_le_abs (min (t i + R) (x i)) (min (t i + R) (y i)) (t i - R)
    _ ≤ _ := by
      simpa only [min_comm (t i + R), sub_self, abs_zero, max_eq_left (abs_nonneg (x i - y i))] using
        abs_min_sub_min_le_max (x i) (t i + R) (y i) (t i + R)

end CFNCertificate
