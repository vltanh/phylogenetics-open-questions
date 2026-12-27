module

public import WidthProfiles.Defs

public noncomputable section

namespace WidthProfilesChallenge

open WidthProfiles

theorem next_level (h : ℕ) (t : Tree) : level false (h+1) t = 2*level true h t := by
  sorry

theorem Tree.leaves_pos (t : Tree) : 0 < t.leaves := by
  sorry

theorem level_zero_beyond (t : Tree) (h : ℕ) (ht : t.leaves ≤ h+1) :
    level true h t = 0 := by
  sorry

theorem internal_level_bound (h : ℕ) (t : Tree) : 2 * level true h t ≤ t.leaves := by
  sorry

theorem internal_width_bound (t : Tree) : width true t ≤ t.leaves / 2 := by
  sorry

theorem internal_width_pos (t : Tree) (ht : 2 ≤ t.leaves) : 0 < width true t := by
  sorry

theorem all_width (t : Tree) (ht : 2 ≤ t.leaves) : width false t = 2*width true t := by
  sorry

theorem leaves_of_mem_shapes {n : ℕ} {t : Tree} (ht : t ∈ shapes n) : t.leaves = n := by
  sorry

theorem cdf_mass_mono (m : Model) (n c d : ℕ) (hcd : c ≤ d) :
    cdfMass m n c ≤ cdfMass m n d := by
  sorry

theorem cdf_mass_step (m : Model) (n c : ℕ) :
    (cdfMass m n (c+1) : ℚ) - (cdfMass m n c : ℚ) =
      ∑ t ∈ (shapes n).filter (fun t => width true t = c+1), (weight m t : ℚ) := by
  sorry

theorem cdf_mass_at_width_cap (m : Model) (n : ℕ) :
    cdfMass m n (n/2) = ∑ t ∈ shapes n, weight m t := by
  sorry

theorem moment_from_cdf (m : Model) (n d : ℕ) (hn : 2 ≤ n) :
    moment m n d =
      (∑ j ∈ Finset.range (n/2), ((2*(j+1) : ℕ) : ℚ)^d *
        ((cdfMass m n (j+1) : ℚ) - (cdfMass m n j : ℚ))) / (total m n : ℚ) := by
  sorry

theorem exact_moments_of_frontier (m : Model) (n d : ℕ) (hn : 2 ≤ n)
    (h : ∀ c, frontier m n c = cdfMass m n c) :
    moment m n d = exactMoment m n d := by
  sorry

theorem exact_variance_of_frontier (m : Model) (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ c, frontier m n c = cdfMass m n c) :
    variance m n = exactMoment m n 2 - (exactMoment m n 1)^2 := by
  sorry

theorem singleton (m : Model) : moment m 1 1 = 1 ∧ variance m 1 = 0 := by
  sorry

theorem four_leaves :
    moment .uniform 4 1 = 12/5 ∧ variance .uniform 4 = 16/25 ∧
    moment .yule 4 1 = 8/3 ∧ variance .yule 4 = 8/9 := by
  sorry

theorem four_leaf_frontier (m : Model) (c : ℕ) (hc : c ≤ 2) :
    frontier m 4 c = cdfMass m 4 c := by
  sorry

theorem four_leaf_slots (c : ℕ) (hc : c ≤ 2) :
    slots c 4 1 3 = cdfMass .uniform 4 c := by
  sorry

theorem skeleton_limit (t : ℕ → Tree) (ht : ∀ m, (t m).leaves = m+1)
    (h : Filter.Tendsto (fun m : ℕ => (width true (t m) : ℝ) *
      Real.sqrt (4 * Real.pi * Real.log m) / m) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun m : ℕ => (width false (t m) : ℝ) *
      Real.sqrt (Real.pi * Real.log m) / m) Filter.atTop (nhds 1) := by
  sorry

end WidthProfilesChallenge
