import TailTier.Defs

namespace TailTier

/-- Lemma 1. The \(d\) parallel-pair eliminations use at most one
    additional transfer for a pair next to the planted root. -/
theorem repair_bound (pairs eliminations overhead : ℕ) (he : eliminations ≤ pairs)
    (ho : overhead ≤ 1) :
    eliminations + overhead ≤ repairBound pairs := by
  sorry

/-- Theorem 2. Compose two repairs and the simple rooted transfer path. -/
theorem projected_upper_bound (taxa retics repairA repairB simple : ℕ)
    (ha : repairA ≤ repairBound retics) (hb : repairB ≤ repairBound retics)
    (hs : simple ≤ rootedTailBound taxa retics) :
    repairA + simple + repairB ≤ projectedUpperBound taxa retics := by
  sorry

/-- Section 3. Eight rooted arc edits and two projections with four each. -/
theorem projected_edit_budget (rooted projectionA projectionB : ℕ)
    (hr : rooted ≤ 8) (ha : projectionA ≤ 4) (hb : projectionB ≤ 4) :
    rooted + projectionA + projectionB ≤ 16 := by
  sorry

/-- Section 3. Telescoping the per-transfer defect bound. -/
theorem defect_distance_bound (defect : ℕ → ℤ) (length : ℕ) (delta : ℤ)
    (h : boundedChanges defect length delta) :
    |defect length - defect 0| ≤ (length : ℤ) * delta := by
  sorry

/-- Section 3. Counting rooted locations and ordered arc choices. -/
theorem projected_neighbor_bound (edges locations donors recipients : ℕ)
    (hl : locations ≤ edges) (hd : donors ≤ edges) (hr : recipients ≤ edges) :
    locations * donors * recipients ≤ edges^3 := by
  sorry

/-- Section 3. A bounded-degree transfer graph has at most exponentially
    many states within any specified radius. -/
theorem ball_growth_bound {G : Type*} [DecidableEq G]
    (neighbors : G → Finset G) (start : G) (degree radius : ℕ)
    (h : ∀ v, (neighbors v).card ≤ degree) :
    (ball neighbors start radius).card ≤ (degree + 1)^radius := by
  sorry

end TailTier
