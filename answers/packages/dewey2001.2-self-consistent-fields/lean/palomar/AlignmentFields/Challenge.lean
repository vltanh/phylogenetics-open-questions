import AlignmentFields.Defs

open scoped BigOperators
open AlignmentFields

namespace AlignmentFieldsChallenge

/-- Section 1, the lift is a right inverse to the center projections. -/
theorem canonicalLift {r m : ℕ} {n : Fin r → ℕ} (p : RowTuple m n) :
    lift m (fun i => (p i).val) ∈ multiplePaths m n ∧
    ∀ i, centerTuple (lift m (fun j => (p j).val)) i = (p i).val := by
  sorry

/-- Theorem 1, the gain is the row KL divergence. -/
theorem coordinateGain {r m : ℕ} {n : Fin r → ℕ}
    (w : Scores r) (q q' : RowLaws m n) (i : Fin r)
    (hothers : rowChanged q q' i)
    (hupdate : q'.prob i = normalize (logUnnormalized w q) i) :
    objective w q' - objective w q =
      ∑ p, q.prob i p * (Real.log (q.prob i p) - Real.log (q'.prob i p)) := by
  sorry

/-- Theorem 1, the average-log row update Lipschitz bound. -/
theorem logFieldLipschitz {r m : ℕ} {n : Fin r → ℕ}
    (w : Scores r) (q q' next next' : RowLaws m n) (i : Fin r)
    (d : Fin r → Fin r → Fin m → ℝ) (hd : oscillatorBounds (n := n) w d)
    (hnext : next.prob i = normalize (logUnnormalized w q) i)
    (hnext' : next'.prob i = normalize (logUnnormalized w q') i) :
    totalVariation next next' i ≤
      (∑ j ∈ Finset.univ.erase i, (∑ s, d i j s) * totalVariation q q' j) / 2 := by
  sorry

/-- Theorem 1, the weak-interaction condition gives a unique field. -/
theorem logFixedPoint {r m : ℕ} {n : Fin r → ℕ}
    (w : Scores r) (d : Fin r → Fin r → Fin m → ℝ)
    (hd : oscillatorBounds (n := n) w d) (hsmall : ∀ i, interactionBudget d i / 2 < 1) :
    ∃! q : RowLaws m n, q.prob = normalize (logUnnormalized w q) := by
  sorry

/-- Theorem 2, the arithmetic update contracts under the stated small-range bound. -/
theorem arithmeticFieldLipschitz {r m : ℕ} {n : Fin r → ℕ} (hr : 0 < r)
    (w : Scores r) (q q' next next' : RowLaws m n) (i : Fin r)
    (l U : Fin m → ℝ) (hl : ∀ s, 0 < l s ∧ l s ≤ 1 ∧ 1 ≤ U s)
    (hc : ∀ s x, l s ≤ w.matched i.succ 0 x.val s.val ∧
      w.matched i.succ 0 x.val s.val ≤ U s)
    (hw : ∀ s j x y, i ≠ j →
      l s ≤ Real.exp (interaction (n := n) w i j (some x) y) ∧
      Real.exp (interaction (n := n) w i j (some x) y) ≤ U s)
    (hnext : next.prob i = normalize (arithUnnormalized w q) i)
    (hnext' : next'.prob i = normalize (arithUnnormalized w q') i)
    (delta : ℝ) (hdelta : ∀ j, totalVariation q q' j ≤ delta) :
    totalVariation next next' i ≤ ((r - 1 : ℕ) : ℝ) / (2 * r) *
      (∑ s, (U s - l s) / l s) * delta := by
  sorry

/-- Theorem 2, the literal arithmetic field also has a unique fixed point. -/
theorem arithmeticFixedPoint {r m : ℕ} {n : Fin r → ℕ} (hr : 0 < r)
    (w : Scores r) (l U : Fin r → Fin m → ℝ)
    (hl : ∀ i s, 0 < l i s ∧ l i s ≤ 1 ∧ 1 ≤ U i s)
    (hc : ∀ i s x, l i s ≤ w.matched i.succ 0 x.val s.val ∧
      w.matched i.succ 0 x.val s.val ≤ U i s)
    (hw : ∀ i s j x y, i ≠ j →
      l i s ≤ Real.exp (interaction (n := n) w i j (some x) y) ∧
      Real.exp (interaction (n := n) w i j (some x) y) ≤ U i s)
    (hsmall : ∀ i, ((r - 1 : ℕ) : ℝ) / (2 * r) *
      (∑ s, (U i s - l i s) / l i s) < 1) :
    ∃! q : RowLaws m n, q.prob = normalize (arithUnnormalized w q) := by
  sorry

/-- Theorem 3, the partition enclosure with possibly staggered stored fields. -/
theorem partitionEnclosure {r m : ℕ} {n : Fin r → ℕ} (hr : 0 < r)
    (w : Scores r) (q : RowLaws m n) (d : Fin r → Fin r → Fin m → ℝ)
    (hd : oscillatorBounds (n := n) w d)
    (fields : (i : Fin r) → RowPath m n i → ℝ)
    (hs : ∀ i p p', |fields i p - fields i p'| ≤ interactionBudget d i)
    (hq : q.prob = normalize (fun i p => centerWeight w p * Real.exp (fields i p)))
    (low high extra : Fin r → Fin r → ℝ)
    (hgap : ∀ i j orient a b length, i < j → 0 < length →
      a + (if orient then length else 0) ≤ n i →
      b + (if orient then 0 else length) ≤ n j →
      low i j ≤ 0 ∧ 0 ≤ high i j ∧
      low i j ≤ Real.log (w.gapRun i.succ j.succ orient a b length) ∧
      Real.log (w.gapRun i.succ j.succ orient a b length) ≤ high i j)
    (hmatch : ∀ i j a b, i < j → a < n i → b < n j → 0 ≤ extra i j ∧
      Real.log (w.matched i.succ j.succ a b) ≤ extra i j) :
    let lower := pairConstant n (· + ·) low
    let upper := pairConstant n (· + ·) high
    let maximumExtra := pairConstant n min extra
    objective w q + lower ≤ Real.log (fullPartition (m := m) (n := n) w) ∧
      Real.log (fullPartition (m := m) (n := n) w) ≤ objective w q +
        (∑ i, (interactionBudget d i) ^ 2) / 2 + upper + maximumExtra +
        (∑ i, (n i : ℝ)) * Real.log (2 * r) := by
  sorry

end AlignmentFieldsChallenge
