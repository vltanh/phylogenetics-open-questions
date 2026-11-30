import WeightedCluster.Bounds

namespace WeightedCluster

theorem obstruction_of_gap (k : ℕ) (ρ : ℝ) (hρ : 1 < ρ)
    (hk : 2 < (k : ℝ) * (ρ - 1)) : Obstruction ρ k := by
  refine ⟨2 * k + 2, 0, shortcut_walk k, ?_⟩
  intro a b p
  have hl := preserving_lower k ρ (by linarith) a b p
  have hs : cost ρ (2 * k + 2) 0 = 2 * (k : ℝ) + 2 := by
    simp [cost]
  rw [hs]
  nlinarith

private theorem exists_nat_mul_gt (ε B : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ B < (k : ℝ) * ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (B / ε))
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hn : 1 ≤ k := by exact_mod_cast hkpos
  have hdiv : B / ε < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  exact ⟨k, hn, (div_lt_iff₀ hε).mp hdiv⟩

/-- For every rank weight above one, no shared-cluster-constrained shortest-path
algorithm can be correct on all ranked trees. -/
theorem high_weight_cluster_failure (ρ : ℝ) (hρ : 1 < ρ) :
    ∃ k : ℕ, 1 ≤ k ∧ Obstruction ρ k := by
  obtain ⟨k, hk, hgap⟩ := exists_nat_mul_gt (ρ - 1) 2 (by linarith)
  exact ⟨k, hk, obstruction_of_gap k ρ hρ hgap⟩

theorem additive_gap (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (k : ℝ) * (ρ - 1) - 2 ≤ cost ρ a b - cost ρ (2 * k + 2) 0 := by
  have hl := preserving_lower k ρ hρ a b p
  have hs : cost ρ (2 * k + 2) 0 = 2 * (k : ℝ) + 2 := by simp [cost]
  rw [hs]
  nlinarith

theorem arbitrarily_large_gap (ρ M : ℝ) (hρ : 1 < ρ) :
    ∃ k : ℕ, 1 ≤ k ∧
      Walk Unrestricted (source k) (target k) (2 * k + 2) 0 ∧
      ∀ a b, Walk (Contains cherry) (source k) (target k) a b →
        M < cost ρ a b - cost ρ (2 * k + 2) 0 := by
  obtain ⟨k, hk, hgap⟩ := exists_nat_mul_gt (ρ - 1) (M + 2) (by linarith)
  refine ⟨k, hk, shortcut_walk k, ?_⟩
  intro a b p
  have hh := additive_gap k ρ (by linarith) a b p
  linarith

/-- An exact finite-k multiplicative bound; its right side tends to (rho+1)/2.
The denominator is the cost of the explicit unrestricted shortcut, not an
assumed formula for the unrestricted distance. -/
theorem ratio_bound (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (ρ + 1) / 2 - (ρ + 1) / (2 * (k : ℝ) + 2) ≤
      cost ρ a b / (2 * (k : ℝ) + 2) := by
  have hl := preserving_lower k ρ hρ a b p
  have hd : 0 < 2 * (k : ℝ) + 2 := by positivity
  apply (le_div_iff₀ hd).2
  have he : ((ρ + 1) / 2 - (ρ + 1) / (2 * (k : ℝ) + 2)) *
      (2 * (k : ℝ) + 2) = (k : ℝ) * (ρ + 1) := by
    field_simp [ne_of_gt hd]
    <;> ring
  rw [he]
  exact hl

end WeightedCluster
