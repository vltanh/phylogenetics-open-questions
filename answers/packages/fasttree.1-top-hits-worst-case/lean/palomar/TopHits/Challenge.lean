module

public import TopHits.Defs

public section

namespace TopHits

open scoped BigOperators

variable {n : ℕ}

theorem scan_bounds (neighbors : Fin n → Finset (Fin n)) (order : List (Fin n))
    (complete : Complete order) (m : ℕ)
    (degree : ∀ i, (neighbors i).card ≤ m) (noSelf : ∀ i, i ∉ neighbors i) :
    let result := scan neighbors order
    result.1.card = n ∧ n ≤ (m + 1) * result.2.length ∧ result.2.length ≤ n ∧
      countedEvaluations neighbors order m = leafEvaluations n m result.2.length := by
  sorry

theorem distance_band (d : Distance n) (ranking : Ranking n)
    (m : ℕ) (alpha lo hi : ℝ) (nonnegative : 0 ≤ alpha) (ordered : alpha * hi < lo)
    (hiNonnegative : 0 ≤ hi) (diagonal : ∀ i, d i i = 0)
    (range : ∀ i j, i ≠ j → lo ≤ d i j ∧ d i j ≤ hi) :
    ∀ i, eligible d ranking m alpha i = ∅ := by
  sorry

theorem no_transfer_scans (neighbors : Fin n → Finset (Fin n)) (order : List (Fin n))
    (complete : Complete order) (empty : ∀ i, neighbors i = ∅) (m : ℕ) :
    (scan neighbors order).2.length = n ∧ countedEvaluations neighbors order m = n * n := by
  sorry

theorem transfer_omits (ranking : Ranking n) (m : ℕ) (seed recipient : Fin n)
    (disjoint : ∀ j ∈ trueHits ranking m recipient, j ∉ transferPrefix ranking m seed) :
    ∀ j ∈ transferred ranking m seed recipient, j ∉ trueHits ranking m recipient := by
  sorry

theorem walsh_equivalent_distances (k : ℕ) (i j : Fin (2 ^ k)) (unequal : i ≠ j) :
    mismatch (Walsh k) i j * 2 = 2 ^ k := by
  sorry

theorem walsh_all_scan (k m : ℕ) (alpha : ℝ) (positive : 0 < alpha) (small : alpha < 1)
    (ranking : Ranking (2 ^ k)) (order : List (Fin (2 ^ k))) (complete : Complete order) :
    let neighbors := eligible (raw (Walsh k)) ranking m alpha
    (scan neighbors order).2.length = 2 ^ k ∧
      countedEvaluations neighbors order m * 2 ^ k = (2 ^ k) ^ 3 := by
  sorry

end TopHits
