module

public import HeightDepth.Model

public section

set_option warningAsError false

open scoped BigOperators Matrix

namespace HeightDepthDraft
open HeightDepth

theorem b_one_height_coordinates (t : Shape) :
    bOne t = ∑ m ∈ Finset.range (leaves t), ∑ h ∈ Finset.Icc 1 (leaves t),
      (heightCount m h t : ℚ) / h := by
  sorry

theorem b_two_depth_coordinates (t : Shape) :
    bTwo t = ∑ d ∈ Finset.range (leaves t),
      ((d : ℚ) * depthCount t d) / 2^d := by
  sorry

theorem depth_variance_quadratic (t : Shape) :
    depthVariance t =
      depthQuadratic (fun d => (d : ℚ)^2 / leaves t)
        (fun d e => -((d : ℚ) * e) / (leaves t : ℚ)^2) t := by
  sorry

theorem affine_depth_variance_obstruction (n : ℕ) (hn : 6 ≤ n) (w : ℕ → ℝ) (c : ℝ) :
    ∃ t : Shape, leaves t = n ∧ (depthVariance t : ℝ) ≠ depthAffine w c t := by
  sorry

theorem affine_depth_height_obstruction (n : ℕ) (hn : 6 ≤ n) (w : ℕ → ℝ) (c : ℝ) :
    ∃ t : Shape, leaves t = n ∧ (height t : ℝ) ≠ depthAffine w c t := by
  sorry

theorem same_depth_profile_distinct_b_one :
    ∃ a b : Shape, leaves a = 6 ∧ leaves b = 6 ∧ (∀ d, depthCount a d = depthCount b d) ∧
      bOne a - bOne b = (1/2 : ℚ) := by
  sorry

theorem same_height_profile_distinct_depth_statistics :
    ∃ a b : Shape, leaves a = 11 ∧ leaves b = 11 ∧
      (∀ m h, heightCount m h a = heightCount m h b) ∧
      bTwo a - bTwo b = (1/16 : ℚ) ∧ depthVariance a - depthVariance b = (22/121 : ℚ) := by
  sorry

theorem height_conditioned_root_split {d : ℕ} (v : Shape → Fin d → ℚ)
    (n h : ℕ) (hn : 2 ≤ n) (alpha : Fin d → ℕ) :
    truncatedHeightMoment (rootChildSum v) n (h+1) alpha =
      childPairMean v n h alpha := by
  sorry

end HeightDepthDraft
