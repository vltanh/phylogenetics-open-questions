module

public import LikelihoodMST.Defs

@[expose] public noncomputable section

namespace LikelihoodMST

theorem clipped_minimum (r k d : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (hd : d ≤ k)
    (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ cutoff r) (hdp : d ≠ 0 → 0 < p) :
    weight r k d ≤ pairCost r k d p := by
  sorry

theorem key_order (r k d l : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (hd : d ≤ k) (hl : l ≤ k) :
    weight r k d ≤ weight r k l ↔ key r k d ≤ key r k l := by
  sorry

theorem singleton_limit (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    Filter.Tendsto (fun k : ℕ =>
      ((m : ℝ)-1) * weight r k 2 / (m * weight r k 1)) Filter.atTop
      (nhds (factor m)) := by
  sorry

end LikelihoodMST
