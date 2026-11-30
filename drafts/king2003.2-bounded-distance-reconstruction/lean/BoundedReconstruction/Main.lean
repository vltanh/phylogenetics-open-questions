import BoundedReconstruction.Gluing

namespace BoundedReconstruction

/-- All thresholds needed by the reconstruction, with explicit epsilon. -/
theorem threshold_bounds {ε τ g : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hg : 0 ≤ g) (hgap : (2 + ε) * g ≤ τ) :
    0 < radius ε τ ∧ radius ε τ < τ ∧
    2 * (g + 2 * radius ε τ) ≤ τ ∧
    g + 3 * radius ε τ ≤ τ ∧ 2 * radius ε τ ≤ τ := by
  have hden : 0 < 4 * (2 + ε) := by positivity
  have hr : 0 < radius ε τ := div_pos (mul_pos hε hτ) hden
  have hD : 0 < 2 + ε := by linarith
  have heq : 4 * (2 + ε) * radius ε τ = ε * τ := by
    dsimp [radius]
    field_simp [ne_of_gt hD]
    <;> ring
  have hmain : 2 * (g + 2 * radius ε τ) ≤ τ := by
    by_contra! hbad
    have hmul := mul_lt_mul_of_pos_left hbad hD
    nlinarith
  refine ⟨hr, ?_, hmain, ?_, ?_⟩ <;> nlinarith

/-- The two source theorems apply: center edge-depth is at most g+2r,
and both the projection witness and complete bucket matrices are visible. -/
theorem reconstruction_thresholds {ε τ g gC : ℝ} (hε : 0 < ε)
    (hτ : 0 < τ) (hg : 0 ≤ g) (hgap : (2 + ε) * g ≤ τ)
    (hC : gC ≤ g + 2 * radius ε τ) :
    2 * gC ≤ τ ∧ g + 3 * radius ε τ ≤ τ ∧ 2 * radius ε τ ≤ τ := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := threshold_bounds hε hτ hg hgap
  exact ⟨by linarith, h₂, h₃⟩

/-- Convert a standard separated-center tour estimate into a safe count
bound.  The extra unit permits adding a second center after a singleton net. -/
theorem center_count_bound {m W r : ℝ} (hr : 0 < r)
    (hpack : (m - 2) * r ≤ 2 * W) : m ≤ 2 + 2 * W / r := by
  have hpack' : m - 2 ≤ 2 * W / r := (le_div_iff₀ hr).2 hpack
  linarith

/-- Exact arithmetic behind O(nm+n log n).  L stands for log n, and the
five terms are cover, center reconstruction, projection, sorting and buckets.
Published subroutine constants are absorbed by the usual big-O convention. -/
theorem resource_arithmetic {n m W r L : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hmn : m ≤ n) (hcount : m ≤ 2 + 2 * W / r) :
    2 * n * m + m * m + 2 * n * L ≤
      6 * n + 6 * n * W / r + 2 * n * L := by
  have hsquare := mul_le_mul_of_nonneg_right hmn hm
  have hscaled := mul_le_mul_of_nonneg_left hcount hn
  calc
    2 * n * m + m * m + 2 * n * L ≤ 3 * (n * m) + 2 * n * L := by
      linarith only [hsquare]
    _ ≤ 3 * (n * (2 + 2 * W / r)) + 2 * n * L := by
      linarith only [hscaled]
    _ = 6 * n + 6 * n * W / r + 2 * n * L := by ring

theorem explicit_resource_bound {ε τ n W L : ℝ} (hε : 0 < ε)
    (hτ : 0 < τ) :
    6 * n + 6 * n * W / radius ε τ + 2 * n * L =
      6 * n + 24 * (2 + ε) * n * W / (ε * τ) + 2 * n * L := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hden : 2 + ε ≠ 0 := by linarith
  dsimp [radius]
  field_simp [hε0, hτ0, hden]
  <;> ring

end BoundedReconstruction
