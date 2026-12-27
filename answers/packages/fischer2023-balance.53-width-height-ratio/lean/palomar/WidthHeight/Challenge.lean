module

public import WidthHeight.Defs

public noncomputable section

namespace WidthHeightChallenge

open WidthHeight
open scoped BigOperators

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  sorry

theorem Tree.height_lt_size (t : Tree) : t.height < t.size := by
  sorry

theorem Tree.size_le_height_power (t : Tree) : t.size ≤ 2^t.height := by
  sorry

theorem Tree.height_pos (t : Tree) (ht : 2 ≤ t.size) : 0 < t.height := by
  sorry

theorem Tree.level_le_size (t : Tree) (d : ℕ) : t.level d ≤ t.size := by
  sorry

theorem Tree.width_le_size (t : Tree) : t.width ≤ t.size := by
  sorry

theorem Tree.width_ge_two (t : Tree) (ht : 2 ≤ t.size) : 2 ≤ t.width := by
  sorry

theorem Tree.level_even (t : Tree) (d : ℕ) : ∃ k, t.level (d+1) = 2*k := by
  sorry

theorem Tree.width_supported (t : Tree) (ht : 2 ≤ t.size) :
    ∃ c ∈ Finset.Icc 1 (t.size/2), t.width = 2*c := by
  sorry

theorem Tree.sum_levels (t : Tree) (h : ℕ) (hh : t.height ≤ h) :
    (∑ d ∈ Finset.range (h+1), t.level d) = 2*t.size-1 := by
  sorry

theorem Tree.vertices_le_levels_times_width (t : Tree) :
    2*t.size-1 ≤ (t.height+1)*t.width := by
  sorry

theorem deterministic_bound (t : Tree) (ht : 2 ≤ t.size) :
    t.ratio ≤ 2*(t.width : ℝ)^2 / (2*(t.size : ℝ)-1) := by
  sorry

theorem ratio_deviation (W H w d : ℝ) (hH : 0 < H) (hd : d ≠ 0) :
    |W/H - w/d| ≤ (|W-w| + |w/d| * |H-d|) / H := by
  sorry

theorem size_of_mem_allTrees {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) : t.size = n := by
  sorry

theorem cap_hist_step (M : Model) (n c h : ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c) :
    (capHist M n c h : ℝ) - (capHist M n (c-1) h : ℝ) =
      ∑ t ∈ allTrees n, (if t.width = 2*c ∧ t.height = h then (t.weight M : ℝ) else 0) := by
  sorry

theorem raw_eq_average (M : Model) (n p : ℕ) (hn : 2 ≤ n) :
    raw M n p = average M n (fun t => t.ratio^p) := by
  sorry

theorem moment_formula (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    mean M n = raw M n 1 ∧ varR M n = raw M n 2 - (raw M n 1)^2 := by
  sorry

theorem four_leaf_caps (M : Model) (c h : ℕ) (hc : c ≤ 2) (hh : h ≤ 3) :
    capHist M 4 c h = if h = 3 ∧ 1 ≤ c then 4 else
      if h = 2 ∧ 2 ≤ c then (if M = .uniform then 1 else 2) else 0 := by
  sorry

theorem four_leaf_totals : total .uniform 4 = 5 ∧ total .yule 4 = 6 := by
  sorry

theorem four_leaves :
    mean .uniform 4 = 14/15 ∧ varR .uniform 4 = 64/225 ∧
    mean .yule 4 = 10/9 ∧ varR .yule 4 = 32/81 := by
  sorry

theorem uniform_transfer_four (c h : ℕ) (hc : c ≤ 2) (hh : h ≤ 3) :
    slots c h 1 3 = capHist .uniform 4 c h := by
  sorry

theorem split_transfer_four (M : Model) (c h : ℕ) (hc : c ≤ 2) (hh : h ≤ 3) :
    frontier M c 14 true [4] [] h = capHist M 4 c h := by
  sorry

end WidthHeightChallenge
