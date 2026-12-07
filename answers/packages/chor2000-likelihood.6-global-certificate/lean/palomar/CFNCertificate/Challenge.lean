module

public import CFNCertificate.Core

public section

namespace CFNCertificate

open scoped BigOperators

variable {n d : Nat}

theorem entropyLoss_le_chiSquared (r q : Pattern n → ℝ)
    (data : DataLaw r) (positive : ∀ x ∈ folded n, 0 < q x) :
    entropyLoss r q ≤ chiSquared r q := by
  sorry

theorem competitor_distance_of_pinsker (r q p : Pattern n → ℝ)
    (data : DataLaw r) (positive : ∀ x ∈ folded n, 0 < q x) (competitive : Competitive r q p)
    (pinskerP : diffNorm r p ^ 2 ≤ 2 * entropyLoss r p)
    (pinskerQ : diffNorm r q ^ 2 ≤ 2 * entropyLoss r q)
    (s : ℝ) (slack : 0 < s ∧ 8 * chiSquared r q < s ^ 2) : diffNorm p q < s := by
  sorry

theorem correlation_le_distance (p q : Pattern n → ℝ) (i j : Fin n) :
    |correlation p i j - correlation q i j| ≤ diffNorm p q := by
  sorry

theorem correlation_abs_le_one (p : Pattern n → ℝ) (data : DataLaw p) (i j : Fin n) :
    |correlation p i j| ≤ 1 := by
  sorry

theorem quartet_margin_retained (p q : Pattern n → ℝ) (hp : DataLaw p) (hq : DataLaw q)
    (a b c z : Fin n) (s : ℝ) (close : diffNorm p q < s)
    (margin : correlation q a c * correlation q b z + 4 * s <
      correlation q a b * correlation q c z) :
    correlation p a c * correlation p b z < correlation p a b * correlation p c z := by
  sorry

theorem positive_correlation_retained (p q : Pattern n → ℝ) (i j : Fin n) (s G : ℝ)
    (close : diffNorm p q < s) (reference : G ≤ correlation q i j) (slack : s < G / 2) :
    G / 2 < correlation p i j := by
  sorry

theorem log_path_distance_error (x y G s : ℝ) (hG : 0 < G)
    (hx : G / 2 ≤ x) (hy : G / 2 ≤ y) (close : |x - y| < s) :
    |(-Real.log x) - (-Real.log y)| < 2 * s / G := by
  sorry

theorem competitor_distance {n : Nat} (r q p : Pattern n → ℝ)
    (data : DataLaw r) (reference : DataLaw q) (model : DataLaw p)
    (positive : ∀ x ∈ folded n, 0 < q x) (competitive : Competitive r q p)
    (s : ℝ) (slack : 0 < s ∧ 8 * chiSquared r q < s ^ 2) :
    diffNorm p q < s := by
  sorry

theorem curvature_from_centre_and_drift (C H : Fin d → Fin d → ℝ) (v : EdgeVector d)
    (drift μ : ℝ) (centre : quadratic C v ≤ -(drift + μ) * squaredNorm v)
    (changeBound : |quadratic (fun i j => H i j - C i j) v| ≤ drift * squaredNorm v) :
    quadratic H v ≤ -μ * squaredNorm v := by
  sorry

theorem value_gap_from_quadratic_bound (f : EdgeVector d → ℝ) (x u g : EdgeVector d)
    (μ : ℝ) (curvature : 0 < μ)
    (bound : f u - f x ≤
      (∑ i, g i * (u i - x i)) - (μ / 2) * squaredNorm (u - x)) :
    f u - f x ≤ squaredNorm g / (2 * μ) := by
  sorry

theorem rounded_contraction_bound (distance : Nat → ℝ) (a err initial : ℝ)
    (ha : 0 ≤ a) (ha₁ : a < 1)
    (start : distance 0 ≤ initial)
    (step : ∀ k, distance (k + 1) ≤ a * distance k + err) (k : Nat) :
    distance k ≤ initial * a^k + err * (1 - a^k) / (1 - a) := by
  sorry

theorem projection_nonexpansive_coordinate (t x y : EdgeVector d) (R : ℝ) (i : Fin d) :
    |project t R x i - project t R y i| ≤ |x i - y i| := by
  sorry

end CFNCertificate
