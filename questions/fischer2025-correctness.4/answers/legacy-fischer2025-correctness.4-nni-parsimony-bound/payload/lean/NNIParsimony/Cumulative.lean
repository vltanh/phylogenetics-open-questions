import NNIParsimony.Main
import NNIParsimony.Support

set_option autoImplicit false

namespace NNIParsimony
open Polynomial

/-- Summing the actual score differences through score `j+1` telescopes. -/
theorem nni_cumulative_gap (a b c d : BTree) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k) =
      2 * (forestPoly (pathSizes a b c d)).coeff j := by
  induction j with
  | zero =>
    simp [Finset.sum_range_succ, nni_gap_zero, nni_gap_one, forest_coeff_zero]
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, Finset.sum_range_succ,
      ih, nni_gap_coefficient]
    dsimp [coeffGap]
    ring

/-- Exact positivity criterion for the alignment of all scores at most `j+1`. -/
theorem nni_cumulative_support (a b c d : BTree) (j : ℕ) :
    0 < (∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k) ↔
      j ≤ ((pathSizes a b c d).map (fun n => (n + 1) / 2)).sum := by
  rw [nni_cumulative_gap]
  constructor
  · intro h
    apply (forest_support (pathSizes a b c d) j).mp
    linarith
  · intro h
    have hp := (forest_support (pathSizes a b c d) j).mpr h
    linarith

/-- The generating topology is always a weak NNI optimum for cumulative data. -/
theorem nni_cumulative_nonnegative (a b c d : BTree) (j : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k := by
  rw [nni_cumulative_gap]
  exact mul_nonneg (by norm_num) (forest_coeff_nonnegative (pathSizes a b c d) j)

theorem path_support_in_leaf_sizes (a b c d : BTree) :
    ((pathSizes a b c d).map (fun n => (n + 1) / 2)).sum =
      (a.leaves - 1) / 2 + (b.leaves - 1) / 2 +
        (c.leaves - 1) / 2 + (d.leaves - 1) / 2 := by
  have ha := leaves_positive a
  have hb := leaves_positive b
  have hc := leaves_positive c
  have hd := leaves_positive d
  simp only [pathSizes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- A criterion stated directly in the four incident subtree sizes. -/
theorem nni_cumulative_criterion (a b c d : BTree) (j : ℕ) :
    0 < (∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k) ↔
      j ≤ (a.leaves - 1) / 2 + (b.leaves - 1) / 2 +
        (c.leaves - 1) / 2 + (d.leaves - 1) / 2 := by
  rw [nni_cumulative_support, path_support_in_leaf_sizes]

/-- Failure of the strict criterion is exactly a tie, never an improvement. -/
theorem nni_cumulative_tie_iff (a b c d : BTree) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k) = 0 ↔
      (a.leaves - 1) / 2 + (b.leaves - 1) / 2 +
        (c.leaves - 1) / 2 + (d.leaves - 1) / 2 < j := by
  have hn := nni_cumulative_nonnegative a b c d j
  have hs := nni_cumulative_criterion a b c d j
  constructor
  · intro hz
    have hnot : ¬ j ≤ (a.leaves - 1) / 2 + (b.leaves - 1) / 2 +
        (c.leaves - 1) / 2 + (d.leaves - 1) / 2 := by
      intro hj
      have hp := hs.mpr hj
      omega
    omega
  · intro hj
    have hnot : ¬ 0 < ∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k := by
      intro hp
      have hle := hs.mp hp
      omega
    omega

/-- Every incident subtree contributes at most two leaves beyond twice its support. -/
theorem leaf_size_support_bound (a b c d : BTree) :
    a.leaves + b.leaves + c.leaves + d.leaves ≤
      2 * ((pathSizes a b c d).map (fun n => (n + 1) / 2)).sum + 8 := by
  simp only [pathSizes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- The sharp uniform cutoff for cumulative alignments, for every `k ≥ 2`.
The implication also holds for `k=1`, whose unrestricted statement is separate. -/
theorem nni_cumulative_positive (a b c d : BTree) (k : ℕ) (hk : 1 ≤ k)
    (hn : 2 * k + 5 ≤ a.leaves + b.leaves + c.leaves + d.leaves) :
    0 < ∑ j ∈ Finset.range (k + 1), (nniGap a b c d).coeff j := by
  have hb := leaf_size_support_bound a b c d
  have hk' : k + 1 = (k - 1) + 2 := by omega
  rw [hk']
  apply (nni_cumulative_support a b c d (k - 1)).mpr
  omega

/-- Constants and all score-one characters strictly prefer the old NNI topology. -/
theorem nni_cumulative_one (a b c d : BTree) :
    (∑ k ∈ Finset.range 2, (nniGap a b c d).coeff k) = 2 := by
  simpa [forest_coeff_zero] using nni_cumulative_gap a b c d 0

theorem cumulative_sharp_family_size (j : ℕ) :
    cherry.leaves + cherry.leaves + cherry.leaves +
      (caterpillar (2 * j + 1)).leaves = 2 * (j + 2) + 4 := by
  simp [cherry, BTree.leaves, caterpillar_leaves]
  omega

/-- At `n=2k+4`, a distinct NNI neighbour ties the cumulative alignment. -/
theorem cumulative_sharp_family_tie (j : ℕ) :
    (∑ k ∈ Finset.range (j + 3),
      (nniGap cherry cherry cherry (caterpillar (2 * j + 1))).coeff k) = 0 := by
  rw [show j + 3 = (j + 1) + 2 by omega, nni_cumulative_gap]
  have h : forestPoly (pathSizes cherry cherry cherry (caterpillar (2 * j + 1))) =
      pathPoly (2 * j) := by
    simp [pathSizes, cherry, BTree.leaves, caterpillar_leaves, forestPoly, pathPoly]
  rw [h, path_coeff]
  have ht : 2 * j + 1 - (j + 1) = j := by omega
  simp only [pathCoeff, ht]
  rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
  simp

end NNIParsimony
