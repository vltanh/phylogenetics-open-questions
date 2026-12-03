import TopHits.Challenge

namespace TopHitsSolution

open TopHits

theorem ordered_cover {n : ℕ} (neighbors : Fin n → Finset (Fin n))
    (order : List (Fin n)) (complete : Complete order) :
    let seeds := (scan neighbors order).2
    ∀ (chosen : List (Fin n)), chosen.Sublist order →
      ((∀ i, i ∉ chosen → ∃ s ∈ chosen, order.idxOf s < order.idxOf i ∧ i ∈ neighbors s) ∧
      (∀ i ∈ chosen, ∀ j ∈ chosen, order.idxOf i < order.idxOf j → j ∉ neighbors i)) ↔
        chosen = seeds := by
  sorry

theorem scan_bounds {n : ℕ} (neighbors : Fin n → Finset (Fin n))
    (order : List (Fin n)) (complete : Complete order)
    (m : ℕ) (degree : ∀ i, (neighbors i).card ≤ m) (noSelf : ∀ i, i ∉ neighbors i) :
    let result := scan neighbors order
    result.1.card = n ∧
    n ≤ (m + 1) * result.2.length ∧ result.2.length ≤ n ∧
    countedEvaluations neighbors order m = leafEvaluations n m result.2.length := by
  sorry

theorem balanced_groups (m : ℕ) (hm : 4 ≤ m) :
    ∃ X : Alignment (m * (m + 1)) (m * (m + 1) + 4 * m),
      (∀ i j, i ≠ j → mismatch X i j =
        if i.val / (m + 1) = j.val / (m + 1) then 2 else 10) ∧
      ∀ ranking order, Ranked (raw X) ranking → Complete order →
        (scan (eligible (raw X) ranking m (3 / 4)) order).2.length = m := by
  sorry

theorem distance_band {n : ℕ} (d : Distance n) (ranking : Ranking n)
    (m : ℕ) (alpha lo hi : ℝ) (nonnegative : 0 ≤ alpha) (ordered : alpha * hi < lo)
    (hiNonnegative : 0 ≤ hi) (diagonal : ∀ i, d i i = 0)
    (range : ∀ i j, i ≠ j → lo ≤ d i j ∧ d i j ≤ hi) :
    ∀ i, eligible d ranking m alpha i = ∅ := by
  sorry

theorem walsh_all_scan (k m : ℕ) (hk : 4 ≤ k) (hm : 4 ≤ m) (enabled : 2 * m < 2 ^ k)
    (alpha : ℝ) (positive : 0 < alpha) (small : alpha < 1) :
    (∀ i j, i ≠ j → mismatch (Walsh k) i j * 2 = 2 ^ k) ∧
    ∀ ranking order, Ranked (raw (Walsh k)) ranking → Complete order →
      let scanned := (scan (eligible (raw (Walsh k)) ranking m alpha) order).2.length
      scanned = 2 ^ k ∧ leafEvaluations (2 ^ k) m scanned * 2 ^ k = (2 ^ k) ^ 3 := by
  sorry

theorem short_all_scan (n m width : ℕ) (hm : 4 ≤ m) (enabled : 2 * m < n)
    (alpha : ℝ) (positive : 0 < alpha) (small : alpha < 1)
    (long : Real.log n ≤ ((1 - alpha) / 8) ^ 2 * width) :
    ∃ X : Alignment n width,
      (∀ i j, i ≠ j → (1 / 2 : ℝ) - (1 - alpha) / 8 ≤ raw X i j ∧
        raw X i j ≤ 1 / 2 + (1 - alpha) / 8) ∧
      ∀ ranking order, Ranked (raw X) ranking → Complete order →
        (scan (eligible (raw X) ranking m alpha) order).2.length = n := by
  sorry

theorem zero_recall (m : ℕ) (hm : 4 ≤ m) :
    ∃ X : Alignment (missTaxa m) (missWidth m),
      (∀ i j, mismatch X i j = missDistance m i j) ∧
      ∀ ranking order, Ranked (raw X) ranking → SeedOrder (raw X) order →
        let a := missSeed m hm
        let b := missRecipient m hm
        (scan (eligible (raw X) ranking m (3 / 4)) order).2.head? = some a ∧
        b ∈ eligible (raw X) ranking m (3 / 4) a ∧
        (∀ j, j ∈ trueHits ranking m b ↔ inC m j) ∧
        (transferred ranking m a b).length = m ∧
        (∀ j ∈ transferred ranking m a b, j ∉ trueHits ranking m b) := by
  sorry

end TopHitsSolution
