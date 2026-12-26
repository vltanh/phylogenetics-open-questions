module
public import GalledTreeChild.Results
public noncomputable section

namespace GalledTreeChildChallenge
open GalledTreeChild Filter

theorem coefficient_count (n k : ℕ) (hn : 0 < n) :
    (cell n k : ℚ) = formula n k := by
  exact GalledTreeChild.coefficient_count n k hn

theorem sharp_bound (n : ℕ) (hn : 0 < n) :
    0 < cell n (n-1) ∧ ∀ k, n ≤ k → cell n k = 0 := by
  exact GalledTreeChild.sharp_bound n hn

theorem fixed_equivalent (k : ℕ) :
    Tendsto (fun n => (cell n k : ℝ) / fixedMain n k) atTop (nhds 1) := by
  exact GalledTreeChild.fixed_equivalent k

theorem total_equivalent :
    Tendsto (fun n => (total n : ℝ) / allMain n) atTop (nhds 1) := by
  exact GalledTreeChild.total_equivalent

end GalledTreeChildChallenge
