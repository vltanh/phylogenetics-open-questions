module
public import GalledTreeChild.Defs
public noncomputable section

namespace GalledTreeChild
open Filter

theorem coefficient_count (n k : ℕ) (hn : 0 < n) :
    (cell n k : ℚ) = formula n k := by
  sorry

theorem sharp_bound (n : ℕ) (hn : 0 < n) :
    0 < cell n (n-1) ∧ ∀ k, n ≤ k → cell n k = 0 := by
  sorry

theorem fixed_equivalent (k : ℕ) :
    Tendsto (fun n => (cell n k : ℝ) / fixedMain n k) atTop (nhds 1) := by
  sorry

theorem total_equivalent :
    Tendsto (fun n => (total n : ℝ) / allMain n) atTop (nhds 1) := by
  sorry

end GalledTreeChild
