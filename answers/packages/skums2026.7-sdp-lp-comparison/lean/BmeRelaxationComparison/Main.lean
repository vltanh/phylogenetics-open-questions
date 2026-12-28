import BmeRelaxationComparison.Defs

open scoped BigOperators

namespace BmeRelaxationComparison

variable {V : Type*} {I : Type*}

theorem quartet_mccormick_floor (w z₁ z₂ z₃ z₄ : ℝ)
    (hKraft : z₁ + z₂ + z₃ + z₄ = 1)
    (hfirst : 2 * ((z₁ + z₂) / 8 - 1 / 64) ≤ w)
    (hsecond : 2 * ((z₃ + z₄) / 8 - 1 / 64) ≤ w) :
    3 / 32 ≤ w := by
  sorry

/-- Simplex minimization puts all mass beyond the floor on a cheapest coordinate. -/
theorem quartet_simplex_value (cost w : Fin 3 → ℝ) (floor least : ℝ)
    (hweight : ∑ i, w i = 1 / 2)
    (hfloor : ∀ i, floor ≤ w i) (hmin : ∀ i, least ≤ cost i) :
    2 * floor * (∑ i, cost i) + (1 - 6 * floor) * least ≤
      2 * ∑ i, w i * cost i := by
  sorry

theorem quartet_gap_bound (total least : ℝ) (hleast : 0 ≤ least) :
    3 * quartetLP total least ≤ 4 * quartetSDP total least := by
  sorry

theorem balanced_cut_lower [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (S : Finset V) (row : ℝ)
    (hnonnegative : ∀ i j, 0 ≤ W i j)
    (hcap : ∀ i j, W i j ≤ 1)
    (hrow : ∀ i, (∑ j, W i j) = row) :
    (S.card : ℝ) * max 0 (row - (S.card : ℝ)) ≤ splitScore W S := by
  sorry

theorem two_block_determinant (p q a c : ℝ) (hrow : p + q*c = a) :
    p * (a - p*c) - p*q*c^2 = p*a*(1-c) := by
  sorry

/-- Extremal allocations fill bins, with at most one partially filled bin. -/
theorem concentrated_allocation [Fintype I] (size : I → ℕ) (a p : ℕ)
    (ha : 0 < a) (hcap : ∀ i, size i ≤ a) (hsum : ∑ i, size i = p) :
    (∑ i, size i ^ 2) ≤ (p / a) * a ^ 2 + (p % a) ^ 2 := by
  sorry

theorem rooted_split_discount (n p : ℝ) (hn : 0 < n) :
    (2 / n^2) * (p * (n / 2 - p) - p * (n - p)) = -(p / n) := by
  sorry

theorem doubling_quadratic_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 / 3) * quadratic x + (1 / 3) * quadratic (fold x) ≤ 2 / 9 := by
  sorry

end BmeRelaxationComparison
