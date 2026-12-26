import BHVConfidence.Concentration

set_option autoImplicit false
namespace BHVConfidence

/-- Unbounded contamination: any fixed finite radius is defeated by a
large enough rare outlier, even inside a single Euclidean BHV ray. -/
theorem unbounded_contamination (p R : ℝ) (hp : 0 < p) :
    ∃ L : ℝ, 0 < L ∧ R < p*L := by
  let L : ℝ := (|R|+1)/p
  have hL : 0 < L := by
    dsimp [L]
    exact div_pos (by positivity) hp
  refine ⟨L, hL, ?_⟩
  have h : p*L = |R|+1 := by
    dsimp [L]
    field_simp [ne_of_gt hp]
    ring
  rw [h]
  linarith [le_abs_self R]

/-- A rare-outlier law yields exact all-zero sample probability.
The probability interpretation of independent draws is mathematical
background; this target records the finite product calculation. -/
theorem zero_sample_probability (p : ℝ) (n : ℕ) :
    (∏ _i ∈ Finset.range n, (1-p)) = (1-p)^n := by
  simp

end BHVConfidence
