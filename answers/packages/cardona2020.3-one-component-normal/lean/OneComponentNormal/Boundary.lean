module

public import OneComponentNormal.Table

@[expose] public noncomputable section

namespace OneComponentNormal.Core

open Finset

/-- `lem:chains` A one-leaf core orders its singles and has no pair. -/
theorem single_leaf (s d : ℕ) :
    scalarCount 1 s d = if d = 0 then s.factorial else 0 := by
  have hp : scalarCount 1 0 d = if d = 0 then 1 else 0 := by
    rw [root_sum]
    simp [forkTotal]
  rw [single_factor, hp]
  by_cases hd : d = 0
  · subst d; simp [Nat.one_ascFactorial]
  · simp [hd]

/-- `lem:chains` A pending-label factor extends the extremal count. -/
theorem two_with_singles (s d : ℕ) :
    scalarCount 2 s d = s.factorial * d.factorial ^ 2 * (2 * d + s + 2).choose s := by
  have h : scalarCount 2 0 d = d.factorial ^ 2 := by
    have hd := count_two_leaves (range 2) (range d) (by simp)
    rw [count_eq_scalarCount _ _ _ (disjoint_empty_left _)] at hd
    simpa using hd
  rw [single_factor, h, show 2 * 2 + 2 * d - 1 = (2 * d + 2) + 1 by omega,
    Nat.ascFactorial_eq_factorial_mul_choose, show 2 * d + 2 + s = 2 * d + s + 2 by omega]
  ring

theorem singleton_left (k : ℕ) :
    forkCell 3 1 k 0 0 =
      ∑ j ∈ range (k + 1), k.choose j * ((k - j).factorial * scalarCount 2 (k - j) j) := by
  unfold forkCell
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp [single_leaf]
  · intro l _ hn
    simp [single_leaf, hn]

theorem singleton_right (k : ℕ) :
    forkCell 3 2 k 0 0 =
      ∑ j ∈ range (k + 1), k.choose j * ((k - j).factorial * scalarCount 2 (k - j) j) := by
  unfold forkCell
  refine sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl ?_
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp [single_leaf, mul_comm]
  · intro r _ hn
    simp [single_leaf, hn]

/-- `thm:adjacent` A single sum counts the three-ordinary-leaf profiles. -/
theorem three_ordinary (k : ℕ) :
    scalarCount 3 0 k =
      3 * ∑ j ∈ range (k + 1), k.choose j *
        ((k - j).factorial * ((k - j).factorial * j.factorial ^ 2 *
          (2 * j + (k - j) + 2).choose (k - j))) := by
  rw [root_sum]
  simp only [forkTotal, sum_range_one, Nat.choose_zero_right, one_mul,
    sum_Ico_succ_top (show 1 ≤ 2 by decide), sum_Ico_succ_top (show 1 ≤ 1 by decide),
    Ico_self, sum_empty, zero_add, Nat.sub_zero, singleton_left, singleton_right, two_with_singles]
  norm_num
  ring

/-- `thm:adjacent` The adjacent reticulation row follows by choosing the ordinary triple. -/
theorem graph_near_extreme (X : Finset ℕ) (h : 3 ≤ X.card) :
    Network.graphCount X (X.card - 3) =
      X.card.choose 3 * (3 * ∑ j ∈ range (X.card - 3 + 1),
        (X.card - 3).choose j * ((X.card - 3 - j).factorial *
          ((X.card - 3 - j).factorial * j.factorial ^ 2 *
            (2 * j + (X.card - 3 - j) + 2).choose (X.card - 3 - j)))) := by
  rw [Network.graph_count, networkCount_eq_choose_mul, Nat.choose_symm h,
    Nat.sub_sub_self h, three_ordinary]

end OneComponentNormal.Core
