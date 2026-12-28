import WatermanCandidates.Main

open scoped BigOperators

namespace WatermanCandidates

private def squareMinimumSum (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, min (i + 1) (j + 1)

private theorem twice_successor_sum (n : ℕ) :
    2 * (∑ j ∈ Finset.range n, (j + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      nlinarith

private theorem squareMinimumSum_succ (n : ℕ) :
    squareMinimumSum (n + 1) = squareMinimumSum n + (n + 1) ^ 2 := by
  have hrow : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range (n + 1), min (i + 1) (j + 1)) =
        (∑ j ∈ Finset.range n, min (i + 1) (j + 1)) + (i + 1) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    rw [Finset.sum_range_succ, Nat.min_eq_left (by omega)]
  have hlast : (∑ j ∈ Finset.range (n + 1), min (n + 1) (j + 1)) =
      (∑ j ∈ Finset.range n, (j + 1)) + (n + 1) := by
    rw [Finset.sum_range_succ]
    have he : (∑ j ∈ Finset.range n, min (n + 1) (j + 1)) =
        ∑ j ∈ Finset.range n, (j + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      exact Nat.min_eq_right (by omega)
    rw [he]
    simp
  have hs : squareMinimumSum (n + 1) = squareMinimumSum n +
      2 * (∑ j ∈ Finset.range n, (j + 1)) + (n + 1) := by
    unfold squareMinimumSum
    rw [Finset.sum_range_succ, hlast]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
    omega
  rw [hs]
  nlinarith [twice_successor_sum n]

private theorem squareMinimumSum_formula (n : ℕ) :
    6 * squareMinimumSum n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [squareMinimumSum]
  | succ n ih =>
      rw [squareMinimumSum_succ]
      nlinarith

private theorem sum_shift (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f (i + 1)) + f 0 =
      (∑ i ∈ Finset.range n, f i) + f n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      omega

private theorem rawScanCount_shift {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (n : ℕ) :
    rawScanCount w n + n = squareMinimumSum n + ∑ j ∈ Finset.range n, (j + 1) := by
  have hzero : (∑ j ∈ Finset.range n, min (0 + 1) (j + 1)) = n := by
    have h : ∀ j : ℕ, min (0 + 1) (j + 1) = 1 := by
      intro j
      exact Nat.min_eq_left (by omega)
    simp [h]
  have hlast : (∑ j ∈ Finset.range n, min (n + 1) (j + 1)) =
      ∑ j ∈ Finset.range n, (j + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    exact Nat.min_eq_right (by omega)
  have h := sum_shift (fun i => ∑ j ∈ Finset.range n, min (i + 1) (j + 1)) n
  rw [hzero, hlast] at h
  simpa only [rawScanCount, squareMinimumSum, candidate_count hstrict] using h

/-- Paper Theorem 5: exact scans of all historical candidates, with rows/columns 1,...,n. -/
theorem raw_scan_formula {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (n : ℕ) :
    3 * rawScanCount w n + n = n ^ 3 + 3 * n ^ 2 := by
  have hshift := rawScanCount_shift hstrict n
  have hsquare := squareMinimumSum_formula n
  have hsum := twice_successor_sum n
  nlinarith

theorem raw_scan_upper_bound {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (n : ℕ) :
    rawScanCount w n ≤ n ^ 3 := by
  unfold rawScanCount
  simp only [candidate_count hstrict]
  calc
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, min (i + 1 + 1) (j + 1)) ≤
        ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, n := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      exact le_trans (Nat.min_le_right _ _) (by omega)
    _ = n ^ 3 := by simp; ring

theorem raw_scan_cubic_bounds {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (n : ℕ) (hn : 1 ≤ n) :
    n ^ 3 ≤ 3 * rawScanCount w n ∧ rawScanCount w n ≤ n ^ 3 := by
  constructor
  · have hf := raw_scan_formula hstrict n
    have hn2 : n ≤ n * n := by nlinarith
    nlinarith
  · exact raw_scan_upper_bound hstrict n

end WatermanCandidates
