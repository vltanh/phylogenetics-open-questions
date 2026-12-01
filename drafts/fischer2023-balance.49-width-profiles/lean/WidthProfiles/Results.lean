module
public import WidthProfiles.Defs
public noncomputable section

namespace WidthProfiles

theorem next_level (h : ℕ) (t : Tree) : level false (h+1) t = 2*level true h t := by
  have atRoot (u : Tree) : level false 0 u = 1 := by cases u <;> rfl
  induction h generalizing t with
  | zero => cases t <;> simp [level, atRoot]
  | succ h ih => cases t <;> simp [level, ih, Nat.mul_add]

theorem all_width (t : Tree) (ht : 2 ≤ t.leaves) : width false t = 2*width true t := by
  sorry

theorem normalization (m : Model) (n : ℕ) (hn : 1 ≤ n) :
    (∑ t ∈ shapes n, weight m t) = total m n := by
  sorry

theorem frontier_correct (m : Model) (n cap : ℕ) (hn : 1 ≤ n) :
    cdfMass m n cap = frontier m n cap := by
  sorry

theorem slots_correct (n cap : ℕ) (hn : 1 ≤ n) :
    cdfMass .uniform n cap = slots cap n 1 (n-1) := by
  sorry

theorem exact_moments (m : Model) (n d : ℕ) (hn : 2 ≤ n) :
    moment m n d = exactMoment m n d := by
  sorry

theorem exact_variance (m : Model) (n : ℕ) (hn : 2 ≤ n) :
    variance m n = exactMoment m n 2 - (exactMoment m n 1)^2 := by
  simp only [variance, exact_moments m n 2 hn, exact_moments m n 1 hn]

theorem singleton (m : Model) : moment m 1 1 = 1 ∧ variance m 1 = 0 := by
  sorry

theorem four_leaves :
    moment .uniform 4 1 = 12/5 ∧ variance .uniform 4 = 16/25 ∧
    moment .yule 4 1 = 8/3 ∧ variance .yule 4 = 8/9 := by
  sorry

theorem uniform_limits :
    Filter.Tendsto (fun m : ℕ => (moment .uniform (m+1) 1 : ℝ) / Real.sqrt m)
      Filter.atTop (nhds (Real.sqrt Real.pi)) ∧
    Filter.Tendsto (fun m : ℕ => (variance .uniform (m+1) : ℝ) / m)
      Filter.atTop (nhds (Real.pi^2 / 3 - Real.pi)) := by
  sorry

theorem skeleton_limit (t : ℕ → Tree) (ht : ∀ m, (t m).leaves = m+1)
    (h : Filter.Tendsto (fun m : ℕ => (width true (t m) : ℝ) *
      Real.sqrt (4 * Real.pi * Real.log m) / m) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun m : ℕ => (width false (t m) : ℝ) *
      Real.sqrt (Real.pi * Real.log m) / m) Filter.atTop (nhds 1) := by
  sorry

end WidthProfiles
