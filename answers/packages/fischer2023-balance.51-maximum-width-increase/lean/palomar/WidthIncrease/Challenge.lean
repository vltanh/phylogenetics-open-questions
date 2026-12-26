module

public import WidthIncrease.Defs

public noncomputable section
namespace WidthIncreaseChallenge
open WidthIncrease
open scoped BigOperators

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  sorry

theorem Tree.height_pos (t : Tree) (ht : 2 ≤ t.size) : 0 < t.height := by
  sorry

theorem Tree.level_le_size (t : Tree) (d : ℕ) : t.level d ≤ t.size := by
  sorry

theorem Tree.width_le_size (t : Tree) : t.width ≤ t.size := by
  sorry

theorem Tree.level_even (t : Tree) (d : ℕ) : ∃ k, t.level (d+1) = 2*k := by
  sorry

theorem Tree.level_succ_le (t : Tree) (d : ℕ) : t.level (d+1) ≤ 2*t.level d := by
  sorry

theorem signed_gain (t : Tree) (ht : 2 ≤ t.size) :
    (∃ j < t.height, (t.gain : ℤ) = (t.level (j+1) : ℤ) - t.level j) ∧
    (∀ j < t.height, (t.level (j+1) : ℤ) - t.level j ≤ t.gain) := by
  sorry

theorem support (t : Tree) (ht : 2 ≤ t.size) :
    1 ≤ t.gain ∧ t.gain ≤ t.size/2 ∧ (t.gain = 1 ∨ 2 ∣ t.gain) := by
  sorry

theorem width_le_height_gain (t : Tree) :
    t.width - 1 ≤ t.height * t.gain := by
  sorry

theorem Tree.signs_length (t : Tree) (d : ℕ) : (t.signs d).length = t.level d := by
  sorry

theorem Tree.signs_sum (t : Tree) (d : ℕ) :
    (t.signs d).sum = (t.level (d+1) : ℤ) - t.level d := by
  sorry

theorem Tree.signs_is_block (t : Tree) (d : ℕ) (hd : d ≤ t.height) :
    ∃ i, i + t.level d ≤ (bfsWord t).length ∧
      ((bfsWord t).drop i).take (t.level d) = t.signs d := by
  sorry

theorem tree_bounds (t : Tree) (ht : 2 ≤ t.size) :
    t.width - 1 ≤ t.height * t.gain ∧
    (t.gain : ℝ) ≤ blockScale (bfsWord t) * Real.sqrt t.width := by
  sorry

theorem size_of_mem_allTrees {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) : t.size = n := by
  sorry

theorem Tree.mem_allTrees (t : Tree) : t ∈ allTrees t.size := by
  sorry

theorem cap_step (M : Model) (n c : ℕ) (hc : 1 ≤ c) :
    (capCount M n c : ℝ) - (capCount M n (c-1) : ℝ) =
      ∑ t ∈ allTrees n, (if t.gain = c then (t.weight M : ℝ) else 0) := by
  sorry

theorem raw_eq_average (M : Model) (n p : ℕ) (hn : 2 ≤ n) :
    raw M n p = average M n (fun t => (t.gain : ℝ)^p) := by
  sorry

theorem moments (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    mean M n = raw M n 1 ∧ variance M n = raw M n 2 - (raw M n 1)^2 := by
  sorry

theorem total_split (M : Model) (n : ℕ) :
    total M (n+2) =
      ∑ i : Fin (n+1), branchWeight M (n+2) (i.val+1) *
        total M (i.val+1) * total M (n+1-i.val) := by
  sorry

theorem model_counts (n : ℕ) (hn : 2 ≤ n) :
    total .yule n = (n-1).factorial ∧ total .uniform n * n = (2*n-2).choose (n-1) := by
  sorry

theorem four_leaf_caps (M : Model) (c : ℕ) (hc : c ≤ 2) :
    capCount M 4 c = if c = 0 then 0 else if c = 1 then 4 else
      if M = .uniform then 5 else 6 := by
  sorry

theorem four_leaves :
    mean .uniform 4 = 6/5 ∧ variance .uniform 4 = 4/25 ∧
    mean .yule 4 = 4/3 ∧ variance .yule 4 = 2/9 := by
  sorry

theorem uniform_transfer_four (c : ℕ) (hc : c ≤ 2) :
    slots c 4 1 3 = capCount .uniform 4 c := by
  sorry

theorem frontier_fails_over_cap (M : Model) (c fuel : ℕ) (pending emitted : List ℕ)
    (original : ℕ) (h : 2 * original + c < 2 * emitted.length) :
    frontier M c fuel false pending emitted original = 0 := by
  sorry

end WidthIncreaseChallenge
