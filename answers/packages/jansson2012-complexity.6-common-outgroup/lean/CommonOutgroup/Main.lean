import CommonOutgroup.Consensus

namespace CommonOutgroup

/-- The same linear-size sparse inputs also defeat every fixed total-score factor. -/
theorem sparse_total_unbounded (k : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ inputSize (sparseGraph s) = 2 * (s - 1) ∧
      k * score (canonical (V := TwoBlocks s)) <
        score (buildHierarchy (sparseGraph s)) := by
  refine ⟨2 * k + 3, by omega, sparse_input_size (by omega), ?_⟩
  rw [two_block_optimum_score, (sparse_build_score (s := 2 * k + 3) (by omega)).2.2]
  have h₁ : 2 * k + 3 - 1 = 2 * k + 2 := by omega
  have h₂ : 2 * (2 * k + 3) - 1 = 4 * k + 5 := by omega
  have heq : denseTotal (2 * k + 3) = k * optimumTotal (2 * k + 3) +
      (14 * k * k + 37 * k + 24) := by
    unfold denseTotal optimumTotal
    rw [h₁, h₂]
    ring
  have hpos : 0 < 14 * k * k + 37 * k + 24 := by positivity
  omega

end CommonOutgroup
