import DeweyLocalSDP.Defs

open scoped BigOperators
open DeweyLocalSDP

namespace DeweyLocalSDPChallenge

variable {n m : ℕ}

theorem pool_membership (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (path : List (Point n m)) :
    path ∈ pool p v k ↔ path ≠ [] ∧ Legal path ∧
      (∃ u ∈ p.starts, path.head? = some u) ∧ path.getLast? = some v ∧
      min path.length p.minimum = k := by
  sorry

theorem partition_count (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) :
    count p v k = bases p v k +
      ∑ z ∈ predecessorStates p v k, count p z.1 z.2 := by
  sorry

theorem partition_sum (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) :
    total p v k = p.pair v * ((bases p v k : ℝ) +
      ∑ z ∈ predecessorStates p v k, p.gap z.1 v * total p z.1 z.2) := by
  sorry

theorem best_branch_ge_mean (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) (h : 0 < count p v k) :
    (∃ b, BestBranch p v k b) ∧
      ∀ b, BestBranch p v k b → mean p v k ≤ branchMean p v b := by
  sorry

theorem trace_reaches_mean (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) (h : 0 < count p v k) :
    (∃ path, Trace p v k path) ∧
      ∀ path, Trace p v k path → path ∈ pool p v k ∧ mean p v k ≤ weight p path := by
  sorry

theorem local_threshold (p : LocalProblem n m) (threshold : Option ℝ) :
    (¬ ∃ v, Accepted p threshold v) ∨
      ∃ v path, Accepted p threshold v ∧ BestEndpoint p v ∧
        Trace p v p.minimum path ∧ path ∈ pool p v p.minimum ∧
        mean p v p.minimum ≤ weight p path := by
  sorry

theorem direct_arithmetic_bound (ell : ℕ) (he : 0 < ell)
    (hn : 0 < n) (hm : 0 < m) :
    ell * n * m * (2 * (n + m) + 1) + n * m + 2 * min n m * (n + m)
      ≤ 7 * ell * n * m * (n + m) := by
  sorry

theorem predecessor_convolution (p : LocalProblem n m) (x y : ℕ → ℝ)
    (h : LengthKernels p x y) (v : Point n m) (j : ℕ) :
    (∑ u ∈ (Finset.univ : Finset (Point n m)).filter (fun u =>
        u.1.val < v.1.val ∧ u.2.val < v.2.val ∧
        (v.1.val = u.1.val + 1 ∨ v.2.val = u.2.val + 1)),
        p.gap u v * total p u j) =
      (if v.1.val = 0 ∨ v.2.val = 0 then 0 else
        atCell (total p) (v.1.val - 1) (v.2.val - 1) j +
        shiftedSum x (fun i => atCell (total p) i (v.2.val - 1) j) v.1.val +
        shiftedSum y (fun i => atCell (total p) (v.1.val - 1) i j) v.2.val) := by
  sorry

theorem row_split_convolution (kernel input : ℕ → ℝ) (length fuel row : ℕ)
    (hrow : row < length) (hfuel : length ≤ 2 ^ fuel)
    (h0 : kernel 0 = 0) (h1 : kernel 1 = 0) :
    ((splits fuel 0 length).map (blockContribution kernel input row)).sum =
      shiftedSum kernel input row := by
  sorry

theorem split_work_bound (mulCost : ℕ → ℕ) (hmono : Monotone mulCost)
    (fuel : ℕ) (hn : 0 < n) (hfuel : n ≤ 2 ^ fuel) :
    ((splits fuel 0 n).map (fun (a, _, c) => mulCost (c - a))).sum ≤
      ∑ r ∈ Finset.range (fuel + 1), 2 ^ r * mulCost ((n + 2 ^ r - 1) / 2 ^ r) := by
  sorry

end DeweyLocalSDPChallenge
