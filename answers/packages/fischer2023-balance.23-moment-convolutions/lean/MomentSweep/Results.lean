module
public import MomentSweep.Defs
public section

namespace MomentSweep

theorem plane_count (N : ℕ) : total PlaneAt 0 N = cat N := by
  sorry

theorem transfer (r N : ℕ) : raw r N = (total PlaneAt r N : ℚ) / cat N := by
  sorry

theorem moment_formula (r N : ℕ) (hr : 0 < r) :
    total PlaneAt r N = resolve (source r) N := by
  sorry

theorem mean_formula (N : ℕ) : raw 1 N = (firstTotal N : ℚ) / cat N := by
  sorry

theorem second_formula (N : ℕ) : raw 2 N = (secondTotal N : ℚ) / cat N := by
  sorry

theorem variance_formula (N : ℕ) : raw 2 N - (raw 1 N)^2 =
    (secondTotal N : ℚ) / cat N - ((firstTotal N : ℚ) / cat N)^2 := by
  rw [mean_formula, second_formula]

theorem corrected (r N : ℕ) : correctedRaw r N = (scale N)^r * raw r N := by
  sorry

theorem corrected_variance (N : ℕ) : correctedRaw 2 N - (correctedRaw 1 N)^2 =
    (scale N)^2 * (raw 2 N - (raw 1 N)^2) := by
  rw [corrected, corrected]
  ring

theorem triangular (p h k : ℕ) (U V : ℕ → ℕ) (hk : k < 2^h) :
    blocks (fun i => (U i : ℤ)) (fun i => (V i : ℤ)) p h 0 k = (weighted p U V k : ℤ) := by
  sorry

/-- Every depth has at most one length-2^h multiplication budget. -/
theorem layer_bound (M : ℕ → ℕ) (h : ℕ)
    (hM : ∀ a b : ℕ, 0 < a → 0 < b → a * M b ≤ M (a*b)) :
    layerCost M h ≤ h * M (2^h) := by
  sorry

end MomentSweep
